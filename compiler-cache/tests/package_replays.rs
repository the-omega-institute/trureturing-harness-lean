//! Installed-package regressions. Verus records the external inputs while
//! Cargo runs the assertions against the assembled candidate.

#[cfg(not(verus_keep_ghost))]
#[allow(dead_code)]
#[path = "../../tools/compiled-judge-runtime/src/child_group.rs"]
mod child_group;

#[cfg(not(verus_keep_ghost))]
#[allow(dead_code)]
#[path = "../src/operation_budget.rs"]
mod operation_budget;

#[cfg(verus_keep_ghost)]
#[verifier::external]
fn publication_sources() -> [&'static [u8]; 6] {
    [
        include_bytes!("catalog/replay.rs"),
        include_bytes!("fixtures/layer_commands.rs"),
        include_bytes!("fixtures/layer_replay.rs"),
        include_bytes!("fixtures/package_commands.rs"),
        include_bytes!("fixtures/pin_commands.rs"),
        include_bytes!("fixtures/report_follow.rs"),
    ]
}

#[cfg(not(verus_keep_ghost))]
#[path = "catalog/replay.rs"]
mod catalog;

#[cfg(not(verus_keep_ghost))]
#[path = "fixtures/layer_replay.rs"]
mod layer_replay;

#[cfg_attr(verus_keep_ghost, verifier::external)]
fn snapshot_drivers() -> [(&'static str, &'static [u8]); 3] {
    [
        ("tests/admission.py", include_bytes!("admission.py")),
        ("write_snapshot.py", include_bytes!("../write_snapshot.py")),
        ("custom_v4.py", include_bytes!("../custom_v4.py")),
    ]
}

#[cfg_attr(verus_keep_ghost, verifier::external)]
fn sparse_drivers() -> [(&'static str, &'static [u8]); 2] {
    [
        ("sparse_package.py", include_bytes!("sparse_package.py")),
        (
            "fixtures/sparse_release_gh.py",
            include_bytes!("fixtures/sparse_release_gh.py"),
        ),
    ]
}

#[cfg_attr(verus_keep_ghost, verifier::external)]
fn catalog_record() -> &'static [u8] {
    include_bytes!("catalog/original.json")
}

#[cfg(not(verus_keep_ghost))]
mod installed {
    use super::*;
    use std::env;
    use std::ffi::OsString;
    use std::fs;
    use std::path::PathBuf;
    use std::process::Command;

    fn restrict_file_size(cmd: &mut Command, max: usize) {
        use std::os::unix::process::CommandExt;
        let limit = libc::rlimit {
            rlim_cur: max as libc::rlim_t,
            rlim_max: max as libc::rlim_t,
        };
        // SAFETY: the child uses only signal and setrlimit before exec.
        unsafe {
            cmd.pre_exec(move || {
                if libc::signal(libc::SIGXFSZ, libc::SIG_DFL) == libc::SIG_ERR
                    || libc::setrlimit(libc::RLIMIT_FSIZE, &limit) != 0
                {
                    return Err(std::io::Error::last_os_error());
                }
                Ok(())
            });
        }
    }

    struct Drivers(PathBuf);

    impl Drivers {
        fn stage(name: &str, files: &[(&str, &[u8])]) -> Self {
            let root =
                env::temp_dir().join(format!("compiler-package-{name}-{}", std::process::id()));
            fs::create_dir(&root).unwrap();
            let drivers = Self(root);
            for (relative, bytes) in files {
                let path = drivers.0.join(relative);
                fs::create_dir_all(path.parent().unwrap()).unwrap();
                fs::write(path, bytes).unwrap();
            }
            drivers
        }

        fn run(&self, script: &str, arguments: &[OsString]) {
            let status = Command::new("python3")
                .arg("-B")
                .arg(self.0.join(script))
                .args(arguments)
                .status()
                .unwrap();
            assert!(status.success(), "{script}: {status}");
        }

        fn pin_command(&self) -> Command {
            let commands = env::var_os("REPLAY_COMMANDS").expect("set REPLAY_COMMANDS");
            let bin = self.0.join("bin");
            let temp = self.0.join("runner temp");
            fs::create_dir(&bin).unwrap();
            fs::create_dir(&temp).unwrap();
            for name in ["git", "gh"] {
                std::os::unix::fs::symlink(&commands, bin.join(name)).unwrap();
            }
            let mut cmd = Command::new(publication());
            cmd.current_dir(&self.0)
                .env_clear()
                .env("PATH", bin)
                .env("RUNNER_TEMP", temp)
                .env("GITHUB_OUTPUT", self.0.join("output"))
                .env("GITHUB_WORKSPACE", &self.0)
                .env("GITHUB_REPOSITORY", "the-omega-institute/trureturing")
                .env("GITHUB_SERVER_URL", "https://github.com")
                .env("GH_TOKEN", "local-fixture");
            cmd
        }
    }

    impl Drop for Drivers {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn snapshot_publication_keeps_truth_latest() {
        Drivers::stage("publication", &snapshot_drivers()).run("tests/admission.py", &[]);
    }

    fn package() -> PathBuf {
        PathBuf::from(env::var_os("COMPILER_CACHE_PACKAGE").expect("set COMPILER_CACHE_PACKAGE"))
            .canonicalize()
            .unwrap()
    }

    fn publication() -> OsString {
        package()
            .join("bin/trureturing-compiler-publication")
            .into()
    }

    #[test]
    #[ignore = "requires the extracted compiler archive and pinned Lake"]
    fn sparse() {
        let source = env::var_os("COMPILER_CACHE_SOURCE").expect("set COMPILER_CACHE_SOURCE");
        Drivers::stage("sparse", &sparse_drivers())
            .run("sparse_package.py", &[package().into(), source]);
    }

    #[test]
    #[ignore = "requires the installed compiler and authenticated catalog inputs"]
    fn catalog() {
        let driver = Drivers::stage("catalog", &[]);
        super::catalog::replay(&driver.0, &PathBuf::from(publication()));
    }

    #[test]
    #[ignore = "requires the installed compiler and staged replay commands"]
    fn compiler_pin() {
        use std::time::{Duration, Instant};

        let [published, oldest, preferred, tip] = ["a", "b", "c", "d"].map(|s| s.repeat(40));
        let publish = "upload=true";
        let prior = "x=1\n";
        let done = "upload=false\nalready_published=true";
        let stale = "upload=false\nsuperseded=true";
        let queued = "upload=false\nsuperseded=true\nskipped_unpinned=true";
        for (case, attempt, workflow, pin) in [
            ("short-source", 1, &tip, None),
            ("short-output", 1, &tip, None),
            ("tip", 1, &tip, Some((tip.as_str(), publish))),
            ("truncated", 1, &tip, None),
            ("broken-release", 1, &tip, None),
            ("absent-release", 1, &tip, Some((&preferred, publish))),
            ("oldest", 1, &tip, Some((&oldest, publish))),
            ("preferred", 1, &tip, Some((&preferred, publish))),
            // Both runs lack an artifact. Only the queued run skipped pinning.
            ("queued", 2, &oldest, Some(("", queued))),
            ("lost", 2, &oldest, None),
            ("expired", 2, &oldest, None),
            ("failed-download", 2, &oldest, None),
            ("restored", 3, &oldest, Some((&oldest, "upload=false"))),
            ("published", 2, &published, Some((&published, done))),
            ("superseded", 2, &preferred, Some(("", stale))),
        ] {
            let resume = if case == "preferred" {
                preferred.as_str()
            } else {
                ""
            };
            let dir = Drivers::stage(case, &[("output", prior.as_bytes())]);
            let root = &dir.0;
            let temp = root.join("runner temp");
            let output = root.join("output");
            let mut cmd = dir.pin_command();
            cmd.arg("pin-compiler")
                .env("GITHUB_WORKFLOW_SHA", workflow)
                .env("GITHUB_RUN_ID", "97123")
                .env("GITHUB_RUN_ATTEMPT", attempt.to_string())
                .env("COMPILER_RESUME_SOURCE", resume)
                .env(
                    "PIN_CASE",
                    if matches!(case, "short-output" | "short-source") {
                        "tip"
                    } else {
                        case
                    },
                );
            if matches!(case, "short-output" | "short-source") {
                let cap = if case == "short-source" {
                    tip.len()
                } else {
                    prior.len() + format!("source={tip}\n").len()
                };
                restrict_file_size(&mut cmd, cap);
            }
            let until = Instant::now() + Duration::from_secs(15);
            let out = operation_budget::output_until(&mut cmd, until).unwrap();
            if let Ok(error) = fs::read_to_string(root.join("unexpected")) {
                panic!("{case}: {error}");
            }
            assert_eq!(
                out.status.code(),
                Some(if pin.is_some() { 0 } else { 1 }),
                "{case}: {out:?}"
            );
            if pin.is_none() {
                assert!(!out.stderr.is_empty(), "{case}: silent rejection");
            }
            if matches!(case, "queued" | "lost") {
                assert!(root.join("prior-job").is_file(), "{case}");
            }
            if matches!(case, "absent-release" | "broken-release") {
                assert!(root.join("observed-404").is_file());
            }
            if case == "truncated" {
                assert!(root.join("second-walk").is_file());
            }
            let fields = pin
                .map(|(source, flags)| format!("source={source}\n{flags}\n"))
                .unwrap_or_default();
            assert_eq!(
                fs::read_to_string(&output).unwrap(),
                format!("{prior}{fields}"),
                "{case}"
            );
            let file = temp.join("pin/source");
            match pin {
                None | Some(("", _)) => assert!(!file.try_exists().unwrap(), "{case}"),
                Some((source, _)) => assert_eq!(
                    fs::read_to_string(file).unwrap(),
                    format!("{source}\n"),
                    "{case}"
                ),
            }
            let downloaded = matches!(
                case,
                "failed-download" | "restored" | "published" | "superseded"
            );
            assert_eq!(root.join("download").exists(), downloaded, "{case}");
            if matches!(case, "short-output" | "short-source") {
                let mut retry = Command::new(cmd.get_program());
                retry
                    .args(cmd.get_args())
                    .current_dir(root)
                    .env_clear()
                    .envs(cmd.get_envs().map(|(k, v)| (k, v.unwrap())));
                let retried = operation_budget::output_until(&mut retry, until).unwrap();
                assert!(retried.status.success(), "{retried:?}");
                assert_eq!(
                    fs::read_to_string(temp.join("pin/source")).unwrap(),
                    format!("{tip}\n")
                );
                assert_eq!(
                    fs::read_to_string(&output).unwrap(),
                    format!("{prior}source={tip}\nupload=true\n")
                );
            }
            if case == "failed-download" {
                assert!(fs::read_dir(&temp).unwrap().next().is_none());
            }
        }
    }

    fn report_history() {
        use serde_json::{Value, json};
        use std::time::{Duration, Instant};
        let [a, b, c, d] = ["a", "b", "c", "d"].map(|s| s.repeat(40));
        let compared = json!({"merge_base_commit":{"sha":a},"ahead_by":3});
        let dir = Drivers::stage("report-history", &[("output", b"unchanged")]);
        let cmd = dir.pin_command();
        let walk = |case: &str,
                    ms: &str,
                    marker: Option<&str>,
                    input: &Value,
                    log: &str,
                    expected: Option<Value>| {
            let input_path = dir.0.join("comparison");
            fs::write(&input_path, input.to_string()).unwrap();
            fs::write(dir.0.join("reads"), "").unwrap();
            let start = Instant::now();
            let out = Command::new(cmd.get_program())
                .current_dir(&dir.0)
                .env_clear()
                .envs(cmd.get_envs().map(|(k, v)| (k, v.unwrap())))
                .env("PIN_CASE", case)
                .args(["report-history", &d, ms])
                .args(marker)
                .stdin(fs::File::open(input_path).unwrap())
                .output()
                .unwrap();
            if case == "history-timeout" {
                // Distinguish cancellation from waiting for the six-second fetch to finish.
                let elapsed = start.elapsed();
                assert!(elapsed < Duration::from_secs(5), "{case}: {elapsed:?}");
                assert!(
                    String::from_utf8_lossy(&out.stderr)
                        .contains("Release operation deadline exhausted"),
                    "{case}: {out:?}"
                );
            }
            assert!(!dir.0.join("unexpected").exists(), "{case}: {out:?}");
            assert_eq!(
                fs::read_to_string(dir.0.join("reads")).unwrap().trim(),
                log,
                "{case}"
            );
            assert!(
                fs::read_dir(dir.0.join("runner temp"))
                    .unwrap()
                    .next()
                    .is_none()
            );
            assert_eq!(fs::read(dir.0.join("output")).unwrap(), b"unchanged");
            if let Some(wanted) = expected {
                assert!(out.status.success(), "{case}: {out:?}");
                assert_eq!(
                    serde_json::from_slice::<Value>(&out.stdout).unwrap(),
                    wanted
                );
            } else {
                assert_eq!(out.status.code(), Some(1), "{case}: {out:?}");
                assert!(out.stdout.is_empty() && !out.stderr.is_empty());
            }
        };
        let all = "init fetch history";
        walk(
            "history-equal",
            "10000",
            Some(&d),
            &Value::Null,
            "",
            Some(json!([])),
        );
        walk(
            "history-all",
            "10000",
            None,
            &Value::Null,
            all,
            Some(json!([d, c, b, a])),
        );
        walk("history-bound", "0", Some(&a), &compared, "", None);
        for bad in [
            json!({"merge_base_commit":{"sha":b},"ahead_by":3}),
            json!({"merge_base_commit":{"sha":a},"ahead_by":true}),
            Value::Null,
        ] {
            walk("history-bound", "10000", Some(&a), &bad, "", None);
        }
        for case in ["history-side", "history-wrong-tip", "history-malformed"] {
            walk(case, "10000", Some(&a), &compared, all, None);
        }
        walk(
            "history-failed",
            "10000",
            Some(&a),
            &compared,
            "init fetch",
            None,
        );
        walk(
            "history-timeout",
            "1500",
            Some(&a),
            &compared,
            "init fetch",
            None,
        );
        walk(
            "history-bound",
            "10000",
            Some(&a),
            &compared,
            all,
            Some(json!([d, c, b])),
        );
    }

    fn recorded_compiler_pin() {
        use serde_json::{Value, json};
        let repo = "the-omega-institute/trureturing";
        let row = json!({"id":10,"run_attempt":2,"event":"schedule","head_branch":"dev",
            "path":".github/workflows/cache-release-publish.yml","repository":{"full_name":repo},
            "head_repository":{"full_name":repo},"status":"completed","conclusion":"failure"});
        let source = "a".repeat(40);
        let dir = Drivers::stage("recorded", &[("output", b"unchanged\n")]);
        let cmd = dir.pin_command();
        let command = || {
            let mut child = Command::new(cmd.get_program());
            child
                .current_dir(&dir.0)
                .env_clear()
                .envs(cmd.get_envs().map(|(k, v)| (k, v.unwrap())));
            child
        };
        for args in [
            &["verify-report-parent", source.as_str(), "10"][..],
            &["verify-report-parent", source.as_str(), "10", "2", "extra"],
        ] {
            let out = command().args(args).output().unwrap();
            assert_eq!(out.status.code(), Some(1));
            assert!(out.stdout.is_empty());
            assert_eq!(
                out.stderr,
                b"usage: trureturing-compiler-publication verify-report-parent SOURCE RUN ATTEMPT\n"
            );
            assert!(!dir.0.join("reads").exists());
            assert!(!dir.0.join("unexpected").exists());
            assert_eq!(fs::read(dir.0.join("output")).unwrap(), b"unchanged\n");
        }
        let check = |case: &str, expected: &str, input: &Value, events: &str, ok: bool| {
            fs::write(dir.0.join("reads"), "").unwrap();
            let path = dir.0.join("attempt");
            fs::write(&path, input.to_string()).unwrap();
            let out = command()
                .env("REPORT_FOLLOW_CASE", case)
                .args(["verify-report-parent", expected, "10", "2"])
                .stdin(fs::File::open(path).unwrap())
                .output()
                .unwrap();
            assert_eq!(
                out.status.code(),
                Some(if ok { 0 } else { 1 }),
                "{case}: {out:?}"
            );
            assert_eq!(out.stdout, if ok { "null\n" } else { "" }.as_bytes());
            assert_eq!(out.stderr.is_empty(), ok, "{case}: {out:?}");
            assert!(!dir.0.join("unexpected").exists());
            assert_eq!(
                fs::read_to_string(dir.0.join("reads")).unwrap().trim(),
                events,
                "{case}"
            );
            assert_eq!(fs::read(dir.0.join("output")).unwrap(), b"unchanged\n");
        };
        let full = "first second pin";
        check("recorded-valid", &source, &row, full, true);
        for (field, value) in [
            ("run_attempt", json!(3)),
            ("id", json!(11)),
            ("head_repository", json!({"full_name":"fork/host"})),
        ] {
            let mut wrong = row.clone();
            wrong[field] = value;
            check("recorded-valid", &source, &wrong, "", false);
        }
        for case in ["recorded-expired", "recorded-duplicate"] {
            check(case, &source, &row, "first second", false);
        }
        check("recorded-corrupt", &source, &row, full, false);
        check("recorded-valid", &"b".repeat(40), &row, full, false);
        check("recorded-valid", &source, &row, full, true);
    }

    #[test]
    #[ignore = "requires the installed compiler and staged replay commands"]
    fn report_pin() {
        use serde_json::{Value, json};
        use std::time::{Duration, Instant};

        report_history();
        recorded_compiler_pin();
        let reader = PathBuf::from(env::var_os("REPLAY_COMMANDS").unwrap())
            .canonicalize()
            .unwrap();
        let source = "a".repeat(40);
        let check = |case: &str,
                     phase: &str,
                     attempt: &str,
                     requested: &str,
                     selection: Option<(&str, Option<u64>)>,
                     extra: &[&str]| {
            let dir = Drivers::stage(
                &format!("report-pin-{case}"),
                &[("output", b"x=1\n"), ("reads", b"")],
            );
            let output = dir.0.join("output");
            let pin = dir.0.join("runner temp/pin/selection.json");
            let mut cmd = dir.pin_command();
            let owner_parent = case.strip_prefix("pending-parent-");
            if let Some(parent) = owner_parent {
                cmd.env("REPORT_PIN_OWNER_PARENT", parent);
            }
            cmd.args(["pin-report-phase", phase])
                .env("GITHUB_RUN_ID", "97123")
                .env("GITHUB_RUN_ATTEMPT", attempt)
                .env("REPORT_BACKFILL_SOURCE", requested)
                .env("TRURETURING_REPORT_PHASE", &reader)
                .env("TRURETURING_REPORT_SESSION", &reader)
                .env(
                    "PIN_CASE",
                    if case == "backfill-staged" {
                        "report-staged"
                    } else if matches!(case, "pending" | "stale") || owner_parent.is_some() {
                        "report-prefix"
                    } else {
                        "report-verified"
                    },
                );

            // Let the pin fit but reject its Actions fields. A retry must not
            // collide with debris from the failed publication.
            if case == "backfill" {
                let mut limited = Command::new(cmd.get_program());
                limited
                    .args(cmd.get_args())
                    .current_dir(&dir.0)
                    .env_clear()
                    .envs(cmd.get_envs().map(|(k, v)| (k, v.unwrap())))
                    .env("REPORT_PIN_CASE", "backfill-limited");
                let limit = json!({"source":source,"parent_run":null}).to_string().len() + 1;
                restrict_file_size(&mut limited, limit);
                let until = Instant::now() + Duration::from_secs(15);
                let out = operation_budget::output_until(&mut limited, until).unwrap();
                assert_eq!(out.status.code(), Some(1), "{out:?}");
                assert!(out.stdout.is_empty() && !out.stderr.is_empty());
                assert!(dir.0.join("compiler-index").is_file());
                assert!(pin.parent().unwrap().is_dir());
                assert!(!pin.try_exists().unwrap());
                assert_eq!(fs::read(&output).unwrap(), b"x=1\n");
                fs::remove_file(dir.0.join("compiler-index")).unwrap();
                fs::write(dir.0.join("reads"), "").unwrap();
            }
            let mut run = |scenario: &str, success: bool| {
                let fixture = if owner_parent.is_some() {
                    "pending"
                } else {
                    scenario
                };
                cmd.env("REPORT_PIN_CASE", fixture);
                let until = Instant::now() + Duration::from_secs(15);
                let out = operation_budget::output_until(&mut cmd, until).unwrap();
                if let Ok(error) = fs::read_to_string(dir.0.join("unexpected")) {
                    panic!("{scenario}: {error}");
                }
                assert_eq!(
                    out.status.code(),
                    Some(if success { 0 } else { 1 }),
                    "{scenario}: {out:?}"
                );
                assert!(out.stdout.is_empty(), "{scenario}: {out:?}");
                assert_eq!(out.stderr.is_empty(), success, "{scenario}: {out:?}");
                if owner_parent == Some("overflow") {
                    assert_eq!(out.stderr, b"invalid compiler parent in Report progress\n");
                }
                if !success {
                    assert_eq!(fs::read(&output).unwrap(), b"x=1\n", "{scenario}");
                    assert!(!pin.try_exists().unwrap(), "{scenario}: incomplete pin");
                }
            };
            if case == "restore" {
                // The failed download wrote plausible JSON. Retry in the same workspace.
                run("partial", false);
                assert!(dir.0.join("partial").is_file());
            }
            if case == "empty-pin" {
                run("array-pin", false);
                assert!(dir.0.join("array-pin").is_file());
            }
            run(case, selection.is_some());
            if matches!(case, "lost" | "retry") {
                assert!(dir.0.join("prior-job").is_file(), "{case}");
            }
            if matches!(case, "restore" | "backfill") {
                let reads = fs::read_to_string(dir.0.join("reads")).unwrap();
                assert!(reads.split_whitespace().any(|s| s == "index"), "{case}");
            }
            match case {
                "empty-current"
                | "empty-backlog"
                | "active"
                | "pending"
                | "stale"
                | "invalid-reply"
                | "retry"
                | "pending-parent-absent"
                | "pending-parent-null"
                | "pending-parent-overflow" => {
                    assert!(dir.0.join("reader-done").is_file(), "{case}");
                }
                "backfill" | "backfill-staged" => assert!(dir.0.join("compiler-index").is_file()),
                "restore" => assert!(dir.0.join("restore").is_file()),
                _ => (),
            }
            let Some((selected, parent)) = selection else {
                return;
            };
            let fresh = !matches!(case, "restore" | "empty-pin");
            assert_eq!(pin.try_exists().unwrap(), fresh, "{case}");
            if fresh {
                let data: Value = serde_json::from_slice(&fs::read(&pin).unwrap()).unwrap();
                assert_eq!(data.get("source"), Some(&json!(selected)), "{case}");
                assert_eq!(data.get("parent_run"), Some(&json!(parent)), "{case}");
            }
            let mut expected = vec![
                "x=1".to_owned(),
                format!("source={selected}"),
                format!("upload={fresh}"),
            ];
            expected.extend(extra.iter().map(|s| s.to_string()));
            let fields = fs::read_to_string(&output).unwrap();
            let mut actual: Vec<_> = fields.lines().collect();
            expected.sort_unstable();
            actual.sort_unstable();
            assert_eq!(actual, expected, "{case}");
        };
        let empty = Some(("", None));
        let saved = Some((source.as_str(), None));
        check("empty-current", "current", "1", "", empty, &[]);
        check("empty-pin", "current", "2", "", empty, &[]);
        check("retry", "current", "2", "", empty, &[]);
        check("empty-backlog", "backlog", "1", "", empty, &[]);
        check("extra-reply", "backlog", "1", "", None, &[]);
        check("stale", "backlog", "1", "", None, &[]);
        check(
            "pending",
            "backlog",
            "1",
            "",
            Some((&source, Some(10))),
            &["parent_run=10"],
        );
        for case in ["pending-parent-absent", "pending-parent-null"] {
            check(
                case,
                "backlog",
                "1",
                "",
                Some((&source, Some(10))),
                &["parent_run=10"],
            );
        }
        check("pending-parent-overflow", "backlog", "1", "", None, &[]);
        check("invalid-reply", "current", "1", "", None, &[]);
        check(
            "active",
            "current",
            "1",
            "",
            Some((&source, Some(10))),
            &["parent_run=10"],
        );
        check(
            "restore",
            "current",
            "2",
            "",
            saved,
            &["already_published=true"],
        );
        for case in ["lost", "expired", "duplicate"] {
            check(case, "current", "2", "", None, &[]);
        }
        check("wrong-phase", "current", "1", &source, None, &[]);
        for case in ["backfill-missing", "backfill-staged"] {
            check(case, "backlog", "1", &source, None, &[]);
        }
        check(
            "backfill",
            "backlog",
            "1",
            &source,
            saved,
            &["already_published=true", &format!("cache_source={source}")],
        );
    }

    #[test]
    #[ignore = "requires the installed compiler and staged replay commands"]
    fn layer_action() {
        layer_replay::run(
            std::path::Path::new(&publication()),
            std::path::Path::new(&env::var_os("REPLAY_COMMANDS").expect("set REPLAY_COMMANDS")),
        );
    }

    fn report_follow_get(
        cmd: &mut Command,
        root: &std::path::Path,
        cancel: bool,
    ) -> std::process::Output {
        use rustix::io::Errno;
        use rustix::process::{Pid, Signal, kill_process, test_kill_process};
        use std::io;
        use std::os::unix::process::ExitStatusExt;
        use std::time::{Duration, Instant};

        let ready = root.join("blocked-get.pid");
        let stdout = root.join("follow.stdout");
        let stderr = root.join("follow.stderr");
        // A leaked descendant must not keep the test waiting for pipe EOF.
        let mut child = cmd
            .stdout(fs::File::create(&stdout).unwrap())
            .stderr(fs::File::create(&stderr).unwrap())
            .spawn()
            .unwrap();
        let deadline = Instant::now() + Duration::from_secs(15);
        let waited = (|| -> io::Result<_> {
            let mut gh = None;
            while Instant::now() < deadline {
                if let Some(status) = child.try_wait()? {
                    return Ok((status, gh));
                }
                if cancel && gh.is_none() {
                    match fs::read_to_string(&ready) {
                        Ok(raw) => {
                            let pid = Pid::from_raw(raw.parse().map_err(io::Error::other)?)
                                .ok_or_else(|| io::Error::other("invalid mock gh PID"))?;
                            test_kill_process(pid)?;
                            // Signal only the publication process while its GET is blocked.
                            kill_process(Pid::from_child(&child), Signal::TERM)?;
                            gh = Some(pid);
                        }
                        Err(error) if error.kind() == io::ErrorKind::NotFound => {}
                        Err(error) => return Err(error),
                    }
                }
                std::thread::sleep(Duration::from_millis(10));
            }
            Err(io::Error::new(
                io::ErrorKind::TimedOut,
                "follow-compiler-plan did not exit",
            ))
        })();
        if waited.is_err() {
            let _ = child.kill();
            child.wait().unwrap();
        }
        let (status, gh) = waited.unwrap();
        if cancel {
            let gh = gh.expect("follow-compiler-plan exited before the blocked GET");
            assert_eq!(status.signal(), Some(Signal::TERM.as_raw()), "{status:?}");
            assert_eq!(
                test_kill_process(gh),
                Err(Errno::SRCH),
                "mock gh was not reaped"
            );
            fs::remove_file(ready).unwrap();
        }
        std::process::Output {
            status,
            stdout: fs::read(stdout).unwrap(),
            stderr: fs::read(stderr).unwrap(),
        }
    }

    #[test]
    #[ignore = "requires the installed compiler and staged replay commands"]
    fn report_follow() {
        use serde_json::{Value, json};
        use sha2::{Digest, Sha256};
        use std::io::Write;
        use std::time::{Duration, Instant};

        // The Report coordinator owns this file. A refresh returns data to
        // the caller and must never replace its saved plan as a side effect.
        let dir = Drivers::stage("follow", &[("output", b"x=1\n")]);
        let root = &dir.0;
        let mut command = dir.pin_command();
        let saved = root.join("runner temp/report-progress/module-plan.json");
        fs::create_dir(saved.parent().unwrap()).unwrap();
        fs::write(&saved, b"original\n").unwrap();
        let reader = fs::canonicalize(env::var_os("REPLAY_COMMANDS").unwrap()).unwrap();
        for key in [
            "TRURETURING_REPORT_PHASE",
            "TRURETURING_REPORT_SESSION",
            "TRURETURING_REPORT_PLAN",
        ] {
            command.env(key, &reader);
        }
        let source = "a".repeat(40);
        let prior = json!({"preferred_run":10, "session":{"run":10, "attempt":1,
            "artifact_id":71, "digest":format!("sha256:{}", "e".repeat(64))}});
        let first = json!({"preferred_run":null, "session":null});
        let run = |case: &str,
                   request: Option<&Value>,
                   expected: Option<Value>,
                   events: &[&str]| {
            fs::write(root.join("reads"), "").unwrap();
            let mut cmd = Command::new(command.get_program());
            cmd.current_dir(root)
                .env_clear()
                .envs(command.get_envs().map(|(k, v)| (k, v.unwrap())))
                .env("REPORT_FOLLOW_CASE", case)
                .env(
                    "PIN_CASE",
                    if case == "off-chain" {
                        "compiler-off-chain"
                    } else {
                        "compiler-ready"
                    },
                );
            let out = if let Some(input) = request {
                fs::write(root.join("input"), input.to_string()).unwrap();
                let digest = fs::read_to_string(root.join("digest")).unwrap();
                cmd.args(["follow-compiler-plan", &source])
                    .env("PLAN_DIGEST", digest)
                    .stdin(fs::File::open(root.join("input")).unwrap());
                if case == "split-reader" {
                    cmd.env("TRURETURING_REPORT_PLAN", root.join("bin/gh"));
                }
                match case {
                    "cancelled-get" => report_follow_get(&mut cmd, root, true),
                    "recovery" => report_follow_get(&mut cmd, root, false),
                    _ => cmd.output().unwrap(),
                }
            } else {
                // The coordinator must regain control even before publication.
                cmd.args(["compiler-published", &source]);
                operation_budget::output_until(&mut cmd, Instant::now() + Duration::from_secs(15))
                    .unwrap()
            };
            let reads = fs::read_to_string(root.join("reads")).unwrap();
            if let Ok(error) = fs::read_to_string(root.join("unexpected")) {
                panic!("{case}: {reads}: {error}");
            }
            if case != "cancelled-get" {
                assert!(out.status.code().is_some(), "{case}: {out:?}");
            }
            assert_eq!(
                out.status.success(),
                expected.is_some(),
                "{case}: {reads}: {out:?}"
            );
            if let Some(expected) = expected {
                assert_eq!(
                    serde_json::from_slice::<Value>(&out.stdout).unwrap(),
                    expected,
                    "{case}: {reads}"
                );
            } else if case == "cancelled-get" {
                assert!(out.stdout.is_empty(), "{case}: {out:?}");
            } else {
                assert!(
                    out.stdout.is_empty() && !out.stderr.is_empty(),
                    "{case}: {out:?}"
                );
                // These diagnostics drive the coordinator's outer retry.
                let error = String::from_utf8_lossy(&out.stderr);
                match case {
                    "quota" => assert!(error.contains("Too Many Requests (HTTP 429)"), "{error}"),
                    "secondary" => {
                        assert!(error.contains("secondary rate limit (HTTP 403)"), "{error}")
                    }
                    "denied" => {
                        assert!(
                            error.contains("Resource not accessible by integration"),
                            "{error}"
                        );
                        assert!(!error.contains("rate limit"), "{error}");
                    }
                    _ => {}
                }
            }
            assert_eq!(fs::read(&saved).unwrap(), b"original\n", "{case}");
            assert_eq!(fs::read(root.join("output")).unwrap(), b"x=1\n", "{case}");
            // Check the observable ordering across gh, Git and the reader.
            let mut trace = reads.split_whitespace();
            for event in events {
                assert!(
                    trace.any(|s| s == *event),
                    "{case}: expected {events:?} in {reads}"
                );
            }
            let count = |event: &str| reads.split_whitespace().filter(|s| *s == event).count();
            for event in [
                "job",
                "artifact",
                "download",
                "source",
                "latest-error",
                "refused",
                "blocked-get",
            ] {
                assert_eq!(
                    count(event),
                    events.iter().filter(|s| **s == event).count(),
                    "{case}: {event} in {reads}"
                );
            }
        };

        let plan = |source: &str| {
            json!({"schema":"lean-module-shards-v1","source":source,
            "version":format!("lean-modules-{source}"),"kind":"compiler",
            "compiler_dag":{"imports":{"D5.Ready":["D5.Base"]}},"targets":["D5.Ready"]})
        };
        let stage = |doc: Value| {
            let mut bytes = Vec::new();
            let mut zip = rawzip::ZipArchiveWriter::new(&mut bytes);
            for (name, data) in [
                ("compiler-producer/inputs", "bundle".to_owned()),
                ("module-plan.json", doc.to_string()),
            ] {
                let (mut entry, config) = zip
                    .new_file(name)
                    .compression_method(rawzip::CompressionMethod::STORE)
                    .start()
                    .unwrap();
                let mut writer = config.wrap(&mut entry);
                writer.write_all(data.as_bytes()).unwrap();
                let descriptor = writer.finish().unwrap().1;
                entry.finish(descriptor).unwrap();
            }
            zip.finish().unwrap();
            let digest = format!("sha256:{:x}", Sha256::digest(&bytes));
            fs::write(root.join("plan.zip"), bytes).unwrap();
            fs::write(root.join("digest"), &digest).unwrap();
            json!({"state":"replace","session":{"run":10,"attempt":2,"artifact_id":91,"digest":digest},"plan":doc})
        };
        let replacement = stage(plan(&source));
        for case in ["denied", "quota", "secondary"] {
            run(case, Some(&first), None, &["refused"]);
            run(case, None, None, &["refused"]);
        }
        let reuse = Some(json!({"state":"reuse"}));
        let wait = Some(json!({"state":"wait"}));
        run("active", Some(&prior), reuse.clone(), &["active"]);
        run("ended", Some(&prior), reuse, &["ended", "list"]);
        run(
            "locked",
            Some(&prior),
            wait.clone(),
            &["changed", "list", "pin", "writer"],
        );
        let mut mismatch = prior.clone();
        mismatch["preferred_run"] = json!(9);
        run("mismatch", Some(&mismatch), None, &[]);
        run("split-reader", Some(&first), None, &[]);
        for case in ["not-found", "failed-latest", "disconnect"] {
            run(case, Some(&first), None, &["writer", "latest-error"]);
        }
        run(
            "failed-history",
            Some(&prior),
            None,
            &["ended", "writer", "latest-error", "history-error"],
        );
        run(
            "expired-rollover",
            Some(&first),
            wait.clone(),
            &["writer", "job", "invalid-plan", "artifact", "changed"],
        );
        for case in ["expired", "duplicate"] {
            run(case, Some(&first), None, &["writer", "job", "artifact"]);
        }
        run(
            "off-chain",
            Some(&first),
            None,
            &["job", "artifact", "history"],
        );
        run(
            "repinned",
            Some(&first),
            None,
            &["job", "artifact", "history", "pin"],
        );
        let selected = [
            "pin", "writer", "job", "artifact", "active", "history", "pin", "job", "artifact",
        ];
        run("swapped", Some(&first), None, &selected);
        let fetched = [&selected[..], &["download"]].concat();
        run("interrupted", Some(&first), None, &fetched);
        fs::OpenOptions::new()
            .append(true)
            .open(root.join("plan.zip"))
            .unwrap()
            .write_all(b"changed")
            .unwrap();
        run("tampered", Some(&first), None, &fetched);
        let checked = [&fetched[..], &["source"]].concat();
        stage(plan(&"b".repeat(40)));
        run("foreign", Some(&first), None, &checked);
        stage(plan(&source));
        for (case, verdict) in [("late", "ended"), ("rollover", "changed")] {
            run(
                case,
                Some(&first),
                wait.clone(),
                &[&checked[..], &[verdict]].concat(),
            );
        }
        let accepted = [&checked[..], &["active"]].concat();
        run("reader-failed", Some(&first), None, &accepted);
        run("cancelled-get", Some(&first), None, &["blocked-get"]);
        run(
            "recovery",
            Some(&first),
            Some(replacement.clone()),
            &accepted,
        );
        // A rerun consumes an inherited plan selected from paged job history.
        run(
            "history",
            Some(&prior),
            Some(replacement),
            &[
                "changed",
                "pin",
                "writer",
                "latest-error",
                "job",
                "artifact",
                "active",
                "history",
                "pin",
                "latest-error",
                "job",
                "artifact",
                "download",
                "source",
                "active",
            ],
        );

        run("missing", None, Some(json!(false)), &["missing"]);
        run("staged", None, Some(json!(false)), &["refs", "staged"]);
        run("corrupt", None, None, &["refs", "release", "corrupt"]);
        run(
            "ready",
            None,
            Some(json!(true)),
            &["refs", "release", "index"],
        );
    }

    #[test]
    #[ignore = "requires the installed compiler and staged replay commands"]
    fn report_publication() {
        use std::time::{Duration, Instant};

        let check = |command: &str, cases: &[(&str, bool, &str)]| {
            // Retry in the same workspace with the original Actions output intact.
            let dir = Drivers::stage(command, &[("output", b"x=1\n")]);
            let mut cmd = dir.pin_command();
            cmd.arg(command).arg("a".repeat(40));
            let reads = dir.0.join("reads");
            for &(case, success, expected) in cases {
                fs::write(&reads, "").unwrap();
                cmd.env("PIN_CASE", case);
                let until = Instant::now() + Duration::from_secs(15);
                let out = operation_budget::output_until(&mut cmd, until).unwrap();
                if let Ok(error) = fs::read_to_string(dir.0.join("unexpected")) {
                    panic!("{case}: {error}");
                }
                assert_eq!(
                    fs::read_to_string(&reads).unwrap().trim(),
                    expected,
                    "{case}: {out:?}"
                );
                assert_eq!(
                    out.status.code(),
                    Some(if success { 0 } else { 1 }),
                    "{case}: {out:?}"
                );
                assert!(out.stdout.is_empty(), "{case}: {out:?}");
                assert_eq!(out.stderr.is_empty(), success, "{case}: {out:?}");
                let output = if success && command == "require-compiler-release" {
                    "x=1\nready=true\n"
                } else {
                    "x=1\n"
                };
                assert_eq!(
                    fs::read_to_string(dir.0.join("output")).unwrap(),
                    output,
                    "{case}"
                );
                assert!(
                    fs::read_dir(dir.0.join("runner temp"))
                        .unwrap()
                        .next()
                        .is_none(),
                    "{case}"
                );
            }
        };
        // The readers still have space for their log. Only the Actions
        // output file has less room than the complete ready field.
        let prior = vec![b'x'; 65536 - 4];
        let dir = Drivers::stage("short-ready", &[("output", &prior), ("reads", b"")]);
        let output = dir.0.join("output");
        let mut cmd = dir.pin_command();
        cmd.arg("require-compiler-release")
            .arg("a".repeat(40))
            .env("PIN_CASE", "compiler-ready");
        let mut limited = Command::new(cmd.get_program());
        limited
            .current_dir(&dir.0)
            .args(cmd.get_args())
            .env_clear()
            .envs(cmd.get_envs().map(|(k, v)| (k, v.unwrap())));
        restrict_file_size(&mut limited, 65536);
        let until = Instant::now() + Duration::from_secs(15);
        let failed = operation_budget::output_until(&mut limited, until).unwrap();
        assert_eq!(failed.status.code(), Some(1), "{failed:?}");
        assert_eq!(fs::read(&output).unwrap(), prior);
        assert_eq!(
            fs::read_to_string(dir.0.join("reads")).unwrap().trim(),
            "branch compare history refs release marker index"
        );
        let restored = operation_budget::output_until(&mut cmd, until).unwrap();
        assert!(restored.status.success(), "{restored:?}");
        assert_eq!(
            fs::read(output).unwrap(),
            [prior.as_slice(), b"ready=true\n"].concat()
        );

        let history = "branch compare history";
        let refs = format!("{history} refs");
        let release = format!("{refs} release");
        let marker = format!("{release} marker");
        let index = format!("{marker} index");
        check(
            "require-compiler-release",
            &[
                ("compiler-off-chain", false, history),
                ("compiler-legacy", false, &index),
                ("compiler-ready", true, &index),
            ],
        );
        check(
            "confirm-report",
            &[
                ("report-unprotected", false, "branch"),
                ("report-prefix", false, &refs),
                ("report-staged", false, &release),
                ("report-foreign-compiler", false, &index),
                ("report-conflict", false, &marker),
                ("report-unconfirmed", false, &marker),
                ("report-receipt", true, &index),
                ("report-marker", true, &index),
                ("report-verified", true, &index),
            ],
        );
    }
}
