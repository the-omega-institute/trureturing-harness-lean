//! Restore earlier attempts in order and checkpoint supervised compiler timeouts.
use crate::publication_bytes::{equal_bytes, report_digest};
use std::cmp::Ordering;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (
    stage@ == "common".spec_bytes() || stage@ == "0".spec_bytes()
    || stage@ == "1".spec_bytes() || stage@ == "2".spec_bytes()
    || stage@ == "3".spec_bytes()
)))]
fn valid_stage(stage: &[u8]) -> bool {
    equal_bytes(stage, "common".as_bytes())
        || equal_bytes(stage, "0".as_bytes())
        || equal_bytes(stage, "1".as_bytes())
        || equal_bytes(stage, "2".as_bytes())
        || equal_bytes(stage, "3".as_bytes())
}

type Position = (u64, u64);

enum Admission {
    Invalid,
    Skip,
    Restore,
}

// Missing or noncanonical counters decode to zero. Check every live matching
// name and digest before discarding entries from this or a later attempt.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result is Invalid) == (pos.0 == 0 || pos.1 == 0 || !crate::publication_bytes::digest(hex@)),
    (result is Skip) == (pos.0 > 0 && pos.1 > 0 && crate::publication_bytes::digest(hex@)
        && pos.0 >= current),
    (result is Restore) == (0 < pos.0 < current && pos.1 > 0 && crate::publication_bytes::digest(hex@)),
))]
fn admit(pos: Position, current: u64, hex: &[u8]) -> Admission {
    if pos.0 == 0 || pos.1 == 0 || !report_digest(hex) {
        Admission::Invalid
    } else if pos.0 >= current {
        Admission::Skip
    } else {
        Admission::Restore
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == Ordering::Less) == (a.0 < b.0 || (a.0 == b.0 && a.1 < b.1)),
    (result == Ordering::Equal) == (a == b),
    (result == Ordering::Greater) == (a.0 > b.0 || (a.0 == b.0 && a.1 > b.1)),
))]
fn compare(a: Position, b: Position) -> Ordering {
    if a.0 < b.0 || (a.0 == b.0 && a.1 < b.1) {
        Ordering::Less
    } else if a.0 == b.0 && a.1 == b.1 {
        Ordering::Equal
    } else {
        Ordering::Greater
    }
}

enum Outcome {
    Done,
    Save,
    Failed,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result is Done) == (code == Some(0i32)),
    (result is Save) == (code == Some(124i32)),
    (result is Failed) == (code != Some(0i32) && code != Some(124i32)),
))]
fn outcome(code: Option<i32>) -> Outcome {
    match code {
        Some(0i32) => Outcome::Done,
        Some(124i32) => Outcome::Save,
        _ => Outcome::Failed,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(seconds => ensures seconds == 900))]
fn initial_seconds() -> u32 {
    900
}

#[cfg_attr(verus_keep_ghost, verus_spec(next => ensures
    next.0 == manifest,
    next.1 <= 21600,
    manifest ==> next.1 == 900,
    !manifest && 2 * seconds <= 21600 ==> next.1 == 2 * seconds,
    !manifest && 2 * seconds > 21600 ==> next.1 == 21600,
))]
fn retry(seconds: u32, manifest: bool) -> (bool, u32) {
    if manifest {
        (true, initial_seconds())
    } else if seconds >= 10800 {
        (false, 21600)
    } else {
        (false, seconds * 2)
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::{
        Admission, Outcome, Position, admit, compare, initial_seconds, outcome, retry, valid_stage,
    };
    use crate::{layer::runtime::Adapter, observer_io::Scratch};
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::{
        env, fs,
        path::{Path, PathBuf},
        process::{Command, Stdio},
    };

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    const TOOL: &str = "http:trureturing-report-supervisor";
    const MANIFEST: &str = "manifest.json";
    const PAYLOAD: &str = "outputs.tar.gz";

    // The compiler supervisor owns the process group. Wait for its exit before
    // reading any outputs. Only queries capture stdout.
    trait Host {
        fn query(&mut self, cmd: &mut Command) -> Result<Vec<u8>>;
        fn status(&mut self, cmd: &mut Command) -> Result<Option<i32>>;
        fn progress(&mut self, action: &str, root: &Path, dir: &Path, seeds: &Value) -> Result<()>;
        fn download(&mut self, id: u64, dir: &Path, digest: &str) -> Result<()>;
        fn upload(
            &mut self,
            name: &str,
            dir: &Path,
            files: [&str; 2],
            retention: u8,
        ) -> Result<u64>;
    }

    impl Host for &Adapter {
        fn query(&mut self, cmd: &mut Command) -> Result<Vec<u8>> {
            let output = cmd.stderr(Stdio::inherit()).output()?;
            if !output.status.success() {
                return Err(
                    format!("{:?} failed with {}", cmd.get_program(), output.status).into(),
                );
            }
            Ok(output.stdout)
        }

        fn status(&mut self, cmd: &mut Command) -> Result<Option<i32>> {
            Ok(cmd.status()?.code())
        }

        fn progress(&mut self, action: &str, root: &Path, dir: &Path, seeds: &Value) -> Result<()> {
            crate::progress::runtime::apply(action, root, dir, seeds)
        }

        fn download(&mut self, id: u64, dir: &Path, digest: &str) -> Result<()> {
            Adapter::download(self, id, dir, digest)
        }

        fn upload(
            &mut self,
            name: &str,
            dir: &Path,
            files: [&str; 2],
            retention: u8,
        ) -> Result<u64> {
            Adapter::upload(self, name, dir, files, retention)
        }
    }

    struct Build {
        root: PathBuf,
        workspace: PathBuf,
        temp: PathBuf,
        profile: String,
        stage: String,
        repository: String,
        run_id: String,
        attempt: u64,
    }

    fn counter(text: &str) -> u64 {
        if matches!(text.as_bytes(), [b'1'..=b'9', ..]) {
            return text.parse().unwrap_or(0);
        }
        0
    }

    struct Artifact<'a> {
        position: Position,
        id: u64,
        digest: &'a str,
        bytes: Option<u64>,
    }

    fn previous<'a>(pages: &'a [Value], prefix: &str, current: u64) -> Result<Vec<Artifact<'a>>> {
        let mut prior = Vec::new();
        for page in pages {
            for row in page["artifacts"]
                .as_array()
                .ok_or("invalid artifact page")?
            {
                if row["expired"] == true {
                    continue;
                }
                let name = row["name"].as_str().ok_or("invalid artifact name")?;
                let Some(suffix) = name.strip_prefix(prefix) else {
                    continue;
                };
                let (attempt, round) = suffix.split_once('-').unwrap_or_default();
                let position = (counter(attempt), counter(round));
                let digest = row["digest"].as_str().unwrap_or_default();
                let hex = digest.strip_prefix("sha256:").unwrap_or_default();
                match admit(position, current, hex.as_bytes()) {
                    Admission::Invalid => return Err("invalid progress artifact".into()),
                    Admission::Skip => continue,
                    Admission::Restore => prior.push(Artifact {
                        position,
                        id: row["id"]
                            .as_u64()
                            .filter(|id| *id > 0)
                            .ok_or("invalid progress artifact id")?,
                        digest,
                        bytes: row["size_in_bytes"].as_u64(),
                    }),
                }
            }
        }
        prior.sort_by(|a, b| compare(a.position, b.position));
        Ok(prior)
    }

    fn seeds(host: &mut impl Host, stage: &str) -> Result<Value> {
        let checkout =
            String::from_utf8(host.query(Command::new("git").args(["rev-parse", "HEAD"]))?)?;
        // The empty target list is part of the published stage identity.
        let project = serde_json::to_vec(&json!([checkout.trim(), stage, []]))?;
        let project_seed = format!("{:x}", Sha256::digest(project));
        let pins = host.query(
            Command::new("git")
                .env("PROJECT_SEED", &project_seed)
                .args([
                    "ls-tree",
                    "HEAD",
                    "--",
                    "lean-toolchain",
                    "lake-manifest.json",
                ]),
        )?;
        Ok(json!({
            "PROJECT_SEED": project_seed,
            "DEPENDENCY_SEED": format!("{:x}", Sha256::digest(pins)),
        }))
    }

    fn command(program: &str, seeds: &Value) -> Command {
        let mut cmd = Command::new(program);
        for key in ["PROJECT_SEED", "DEPENDENCY_SEED"] {
            cmd.env(key, seeds[key].as_str().expect("seed strings"));
        }
        cmd
    }

    fn compiler(build: &Build, supervisor: &str, archive: &Path, seeds: &Value) -> Command {
        let meta = build.workspace.join("Meta");
        let selector = meta.join("compile-layer-build-selector");
        let mut cmd = command("bash", seeds);
        cmd.args([
            ".github/actions/lean-compile-layer/measure.sh",
            supervisor,
            "--host-root",
        ])
        .arg(&build.workspace)
        .arg("--role")
        .arg(format!("lean-layer-{}", build.stage))
        .args(["--", "env", "MISE_OVERRIDE_CONFIG_FILENAMES=mise.toml"])
        .arg(format!("MISE_CEILING_PATHS={}", meta.display()))
        .arg(format!("MISE_TRUSTED_CONFIG_PATHS={}", selector.display()))
        .args(["mise", "-C"])
        .arg(selector)
        .args([
            "exec",
            "http:trureturing-compiled-judge-runtime",
            "--",
            "trureturing-compiled-judge-runtime",
            "--host-root",
        ])
        .arg(&build.workspace)
        .args([
            "checkpoint-stage-build",
            "--stage",
            &build.stage,
            "--artifacts",
        ])
        .arg(archive);
        cmd
    }

    fn execute(mut host: impl Host, build: &Build) -> Result<()> {
        let stage = &build.stage;
        if !valid_stage(stage.as_bytes()) {
            return Err("unknown compiler stage".into());
        }
        if build.attempt == 0 {
            return Err("invalid run attempt".into());
        }
        let scratch = Scratch::create(
            &build
                .temp
                .join(format!("layer-progress-{}", uuid::Uuid::new_v4())),
        )?;
        let archive = build.temp.join("lean-compile");
        let seeds = seeds(&mut host, stage)?;
        fs::create_dir_all(&archive)?;
        let mise = || {
            let mut cmd = command("mise", &seeds);
            cmd.args(["-C", &build.profile]);
            cmd
        };
        if host.status(mise().args(["install", TOOL]))? != Some(0) {
            return Err("compiler supervisor installation failed".into());
        }
        let supervisor = String::from_utf8(host.query(mise().args([
            "which",
            "trureturing-report-supervisor",
            "--tool",
            TOOL,
        ]))?)?;
        let prefix = format!("lean-compile-progress-{}-{stage}-", build.run_id);
        let endpoint = format!(
            "repos/{}/actions/runs/{}/artifacts?per_page=100",
            build.repository, build.run_id
        );
        let pages: Vec<Value> =
            serde_json::from_slice(&host.query(command("gh", &seeds).args([
                "api",
                "--paginate",
                "--slurp",
                &endpoint,
            ]))?)?;
        for artifact in previous(&pages, &prefix, build.attempt)? {
            let id = artifact.id;
            let dir = scratch.0.join(format!("input-{id}"));
            host.download(id, &dir, artifact.digest)?;
            let bytes = artifact
                .bytes
                .map_or_else(|| "undefined".to_owned(), |n| n.to_string());
            println!("LEAN_LAYER_PROGRESS restoring={id} bytes={bytes} stage={stage}");
            host.progress("restore", &build.root, &dir, &seeds)?;
            fs::remove_dir_all(dir)?;
        }

        let mut cmd = compiler(build, supervisor.trim(), &archive, &seeds);
        let mut seconds = initial_seconds();
        let mut round = 1u64;
        loop {
            let dir = scratch.0.join(format!("round-{round}"));
            host.progress("mark", &build.root, &dir, &seeds)?;
            let code =
                host.status(cmd.env("STRATALINT_BUILD_TIMEOUT_SECONDS", seconds.to_string()))?;
            match outcome(code) {
                Outcome::Done => return Ok(()),
                Outcome::Failed => {
                    let status = code.map_or_else(|| "null".to_owned(), |n| n.to_string());
                    return Err(format!("layer compilation failed: {status}").into());
                }
                Outcome::Save => host.progress("save", &build.root, &dir, &seeds)?,
            }
            let manifest = dir.join(MANIFEST);
            let (upload, next) = retry(seconds, manifest.try_exists()?);
            if upload {
                let name = format!("{prefix}{}-{round}", build.attempt);
                let id = host.upload(&name, &dir, [MANIFEST, PAYLOAD], 7)?;
                let bytes = dir.join(PAYLOAD).metadata()?.len();
                let record: Value = serde_json::from_reader(fs::File::open(manifest)?)?;
                let groups = &record["groups"];
                println!(
                    "LEAN_LAYER_PROGRESS saved={id} bytes={bytes} stage={stage} groups={groups}"
                );
                fs::remove_dir_all(dir)?;
            }
            seconds = next;
            round = round.checked_add(1).ok_or("layer round overflow")?;
        }
    }

    pub(crate) fn run(adapter: &crate::layer::runtime::Adapter) -> Result<()> {
        let root = env::current_dir()?;
        let workspace = env::var_os("GITHUB_WORKSPACE")
            .filter(|v| !v.is_empty())
            .map(PathBuf::from)
            .unwrap_or_else(|| root.clone());
        let build = Build {
            root,
            workspace,
            temp: env::var("RUNNER_TEMP")?.into(),
            profile: env::var("INPUT_SUPERVISOR-PROFILE")?,
            stage: env::var("STAGE")?,
            repository: env::var("GITHUB_REPOSITORY")?,
            run_id: env::var("GITHUB_RUN_ID")?,
            attempt: counter(&env::var("GITHUB_RUN_ATTEMPT")?),
        };
        execute(adapter, &build)
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use std::collections::VecDeque;

        const PROJECT: &str = "496dffecd92bfcca2d8de4a05aff8a4cd4876bb903ce6b49e70acd8944d9913b";
        const PINS: &str = "629d8b43dd9d7d6ede2694706d9593a419928f7e93f7ab3bb8ad4c796b4a99d5";
        const PREFIX: &str = "lean-compile-progress-73-common-";

        fn artifact(suffix: &str, id: u64) -> Value {
            json!({"id":id, "name":format!("{PREFIX}{suffix}"), "expired":false,
                "digest":format!("sha256:{id:064x}"), "size_in_bytes":123})
        }

        fn fixture() -> (Scratch, Build) {
            let tmp =
                Scratch::create(&env::temp_dir().join(uuid::Uuid::new_v4().to_string())).unwrap();
            let build = Build {
                root: "checkout".into(),
                workspace: "/work tree".into(),
                temp: tmp.0.clone(),
                profile: "Meta/pinned supervisor".into(),
                stage: "common".into(),
                repository: "o/r".into(),
                run_id: "73".into(),
                attempt: 12,
            };
            (tmp, build)
        }

        #[derive(Default)]
        struct Mock {
            pages: Vec<Value>,
            codes: VecDeque<Option<i32>>,
            publish: Option<u64>,
            fail: &'static str,
            events: Vec<String>,
        }

        fn arguments(cmd: &Command) -> Vec<&str> {
            cmd.get_args().map(|arg| arg.to_str().unwrap()).collect()
        }

        fn variable<'a>(cmd: &'a Command, key: &str) -> &'a str {
            cmd.get_envs()
                .find(|(k, _)| *k == key)
                .unwrap()
                .1
                .unwrap()
                .to_str()
                .unwrap()
        }

        impl Host for &mut Mock {
            fn query(&mut self, cmd: &mut Command) -> Result<Vec<u8>> {
                let args = arguments(cmd);
                match cmd.get_program().to_str().unwrap() {
                    "git" if args == ["rev-parse", "HEAD"] => {
                        Ok(b"0123456789abcdef0123456789abcdef01234567\n".to_vec())
                    }
                    "git" => {
                        assert_eq!(variable(cmd, "PROJECT_SEED"), PROJECT);
                        assert_eq!(
                            args,
                            [
                                "ls-tree",
                                "HEAD",
                                "--",
                                "lean-toolchain",
                                "lake-manifest.json"
                            ]
                        );
                        Ok(concat!("100644 blob 0123456789abcdef0123456789abcdef01234567\tlake-manifest.json\n",
                            "100644 blob 4321098765432109876543210987654321098765\tlean-toolchain\n").as_bytes().to_vec())
                    }
                    "mise" => {
                        assert_eq!(
                            args,
                            [
                                "-C",
                                "Meta/pinned supervisor",
                                "which",
                                "trureturing-report-supervisor",
                                "--tool",
                                "http:trureturing-report-supervisor"
                            ]
                        );
                        Ok(b"/bin/test supervisor\n".to_vec())
                    }
                    "gh" => {
                        assert_eq!(
                            args,
                            [
                                "api",
                                "--paginate",
                                "--slurp",
                                "repos/o/r/actions/runs/73/artifacts?per_page=100"
                            ]
                        );
                        Ok(serde_json::to_vec(&self.pages)?)
                    }
                    other => panic!("unexpected query {other}"),
                }
            }

            fn status(&mut self, cmd: &mut Command) -> Result<Option<i32>> {
                let args = arguments(cmd);
                if cmd.get_program() == "mise" {
                    assert_eq!(
                        args,
                        [
                            "-C",
                            "Meta/pinned supervisor",
                            "install",
                            "http:trureturing-report-supervisor"
                        ]
                    );
                    return Ok(Some(if self.fail == "install" { 1 } else { 0 }));
                }
                assert_eq!(cmd.get_program(), "bash");
                let (archive, command) = args.split_last().unwrap();
                assert!(
                    Path::new(archive).ends_with("lean-compile") && Path::new(archive).is_dir()
                );
                assert_eq!(
                    command,
                    [
                        ".github/actions/lean-compile-layer/measure.sh",
                        "/bin/test supervisor",
                        "--host-root",
                        "/work tree",
                        "--role",
                        "lean-layer-common",
                        "--",
                        "env",
                        "MISE_OVERRIDE_CONFIG_FILENAMES=mise.toml",
                        "MISE_CEILING_PATHS=/work tree/Meta",
                        "MISE_TRUSTED_CONFIG_PATHS=/work tree/Meta/compile-layer-build-selector",
                        "mise",
                        "-C",
                        "/work tree/Meta/compile-layer-build-selector",
                        "exec",
                        "http:trureturing-compiled-judge-runtime",
                        "--",
                        "trureturing-compiled-judge-runtime",
                        "--host-root",
                        "/work tree",
                        "checkpoint-stage-build",
                        "--stage",
                        "common",
                        "--artifacts"
                    ]
                );
                assert_eq!(variable(cmd, "PROJECT_SEED"), PROJECT);
                assert_eq!(variable(cmd, "DEPENDENCY_SEED"), PINS);
                self.events
                    .push(variable(cmd, "STRATALINT_BUILD_TIMEOUT_SECONDS").to_owned());
                Ok(self
                    .codes
                    .pop_front()
                    .expect("unexpected compiler invocation"))
            }

            fn progress(
                &mut self,
                action: &str,
                root: &Path,
                dir: &Path,
                seeds: &Value,
            ) -> Result<()> {
                assert_eq!(root, Path::new("checkout"));
                assert_eq!(
                    *seeds,
                    json!({"PROJECT_SEED":PROJECT,"DEPENDENCY_SEED":PINS})
                );
                let leaf = dir.file_name().unwrap().to_str().unwrap();
                self.events.push(format!("{action} {leaf}"));
                if self.fail == action {
                    return Err("progress failed".into());
                }
                if action == "restore" {
                    assert!(dir.is_dir());
                } else if action == "save"
                    && self.publish.is_some_and(|r| leaf == format!("round-{r}"))
                {
                    fs::create_dir(dir)?;
                    fs::write(dir.join("manifest.json"), br#"{"groups":3}"#)?;
                    fs::write(dir.join("outputs.tar.gz"), b"payload")?;
                }
                Ok(())
            }

            fn download(&mut self, id: u64, dir: &Path, digest: &str) -> Result<()> {
                assert_eq!(digest, format!("sha256:{id:064x}"));
                assert!(dir.ends_with(format!("input-{id}")));
                self.events.push(format!("get {id}"));
                if self.fail == "download" {
                    return Err("progress artifact digest mismatch".into());
                }
                fs::create_dir(dir)?;
                Ok(())
            }

            fn upload(
                &mut self,
                name: &str,
                dir: &Path,
                files: [&str; 2],
                retention: u8,
            ) -> Result<u64> {
                assert_eq!(files, ["manifest.json", "outputs.tar.gz"]);
                assert_eq!(retention, 7);
                assert_eq!(fs::read(dir.join(files[1]))?, b"payload");
                self.events.push(format!("put {name}"));
                if self.fail == "upload" {
                    return Err("progress artifact was not confirmed".into());
                }
                Ok(123)
            }
        }

        #[test]
        fn restore_by_numeric_attempt_then_round_before_marking() {
            let (_tmp, build) = fixture();
            let mut host = Mock {
                pages: vec![
                    json!({"artifacts":[artifact("10-1",5), artifact("2-11",3), artifact("12-2",6),
                        {"name":"lean-compile-progress-73-1-bad"}, {"expired":true,"name":PREFIX}]}),
                    json!({"artifacts":[artifact("2-2",2), artifact("1-9",1), artifact("13-1",7),artifact("2-11",4)]}),
                ],
                codes: [Some(0)].into(),
                ..Mock::default()
            };
            execute(&mut host, &build).unwrap();
            assert_eq!(
                host.events,
                [
                    "get 1",
                    "restore input-1",
                    "get 2",
                    "restore input-2",
                    "get 3",
                    "restore input-3",
                    "get 4",
                    "restore input-4",
                    "get 5",
                    "restore input-5",
                    "mark round-1",
                    "900"
                ]
            );
        }

        #[test]
        fn validate_the_entire_listing_before_recovery() {
            for suffix in [
                "", "1", "-2", "+1-1", "0-1", "1-0", "01-1", "1-01", "1-1-1", "12-x", "1-1\n",
            ] {
                let page = json!({"artifacts":[artifact(suffix,1)]});
                assert!(previous(&[page], PREFIX, 12).is_err(), "{suffix}");
            }
            let (_tmp, build) = fixture();
            for digest in [
                String::new(),
                "a".repeat(64),
                format!("sha256:{}", "a".repeat(63)),
                format!("sha256:{}", "A".repeat(64)),
            ] {
                let mut bad = artifact("12-1", 2);
                bad["digest"] = json!(digest);
                let mut host = Mock {
                    pages: vec![json!({"artifacts":[artifact("1-1",1),bad]})],
                    ..Mock::default()
                };
                assert!(execute(&mut host, &build).is_err());
                assert!(host.events.is_empty());
            }
        }

        #[test]
        fn empty_timeouts_back_off_until_a_published_manifest_resets_the_interval() {
            let (tmp, build) = fixture();
            let mut host = Mock {
                codes: [Some(124); 7].into(),
                publish: Some(7),
                ..Mock::default()
            };
            host.codes.push_back(Some(0));
            execute(&mut host, &build).unwrap();
            assert_eq!(
                host.events,
                [
                    "mark round-1",
                    "900",
                    "save round-1",
                    "mark round-2",
                    "1800",
                    "save round-2",
                    "mark round-3",
                    "3600",
                    "save round-3",
                    "mark round-4",
                    "7200",
                    "save round-4",
                    "mark round-5",
                    "14400",
                    "save round-5",
                    "mark round-6",
                    "21600",
                    "save round-6",
                    "mark round-7",
                    "21600",
                    "save round-7",
                    "put lean-compile-progress-73-common-12-7",
                    "mark round-8",
                    "900",
                ]
            );
            assert_eq!(fs::read_dir(&tmp.0).unwrap().count(), 1);
            assert!(tmp.0.join("lean-compile").is_dir());
        }

        #[test]
        fn failures_never_start_another_round_or_restore_partial_progress() {
            let (_tmp, build) = fixture();
            for fail in ["install", "download", "restore", "mark", "save", "upload"] {
                let mut host = Mock {
                    fail,
                    pages: vec![json!({"artifacts":[artifact("1-1",1)]})],
                    codes: [Some(124)].into(),
                    publish: Some(1),
                    ..Mock::default()
                };
                assert!(execute(&mut host, &build).is_err(), "{fail}");
                let end = match fail {
                    "install" => None,
                    "download" => Some("get 1"),
                    "restore" => Some("restore input-1"),
                    "mark" => Some("mark round-1"),
                    "save" => Some("save round-1"),
                    _ => Some("put lean-compile-progress-73-common-12-1"),
                };
                assert_eq!(host.events.last().map(String::as_str), end);
            }
            for code in [None, Some(1), Some(125)] {
                let mut host = Mock {
                    codes: [code].into(),
                    ..Mock::default()
                };
                assert!(execute(&mut host, &build).is_err());
                assert_eq!(host.events, ["mark round-1", "900"]);
            }
        }

        #[test]
        fn stages_and_interval_boundaries() {
            for stage in ["common", "0", "1", "2", "3"] {
                assert!(valid_stage(stage.as_bytes()));
            }
            for stage in ["", "Common", "00", "4", "-1", "0\n"] {
                assert!(!valid_stage(stage.as_bytes()));
            }
            assert_eq!(retry(10799, false), (false, 21598));
            assert_eq!(retry(10800, false), (false, 21600));
            assert_eq!(retry(u32::MAX, false), (false, 21600));
            assert_eq!(retry(u32::MAX, true), (true, 900));
        }
    }
}
