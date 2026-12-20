//! Protected rolling Release selection. Keep Git and GitHub as observation
//! boundaries. Selection never opens the archive or installs the chosen seed.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> (!draft && matches && valid_id && (!named || (local && physical))),
))]
fn eligible(
    draft: bool,
    matches: bool,
    valid_id: bool,
    named: bool,
    local: bool,
    physical: bool,
) -> bool {
    !draft && matches && valid_id && (!named || (local && physical))
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use crate::publication_policy::{
        accept_verification_base, inspect_compatible_base, inspect_sparse_base,
    };
    use crate::sparse_identity::runtime as identity;
    use crate::sparse_inputs::runtime as inputs;
    use crate::sparse_manifest::runtime as manifest;
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::{
        collections::HashSet,
        env, fs,
        io::Write,
        os::unix::fs::DirBuilderExt,
        path::PathBuf,
        process::{Command, ExitCode, Output, Stdio},
        time::{Duration, Instant},
    };

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    const REPO: &str = "the-omega-institute/trureturing";
    const QUERY: &str = "query($owner: String!, $name: String!, $after: String) {
      repository(owner: $owner, name: $name) {
        releases(first: 100, after: $after, orderBy: {field: CREATED_AT, direction: DESC}) {
          nodes { tagName isDraft }
          pageInfo { hasNextPage endCursor }
        }
      }
    }";
    thread_local! {
        static DEADLINE: std::cell::Cell<Option<Instant>> = const { std::cell::Cell::new(None) };
    }

    #[cfg(test)]
    pub(crate) fn test_budget() {
        DEADLINE.set(Some(Instant::now() + Duration::from_secs(10)));
    }

    // Drain stdout while the child runs. The selector shares one deadline
    // across source checks, pagination, manifest reads and ancestry queries.
    pub(crate) fn output(command: &mut Command) -> Result<Output> {
        use rustix::process::{Pid, Signal, kill_process_group};
        use std::io::Read;
        use std::os::unix::process::CommandExt;
        let until = DEADLINE
            .get()
            .ok_or("uninitialized Release operation budget")?;
        if Instant::now() >= until {
            return Err("Release operation deadline exhausted".into());
        }
        let mut child = command
            .process_group(0)
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()?;
        fn drain(
            mut reader: impl Read + Send + 'static,
        ) -> std::thread::JoinHandle<std::io::Result<Vec<u8>>> {
            std::thread::spawn(move || {
                let mut bytes = Vec::new();
                reader.read_to_end(&mut bytes).map(|_| bytes)
            })
        }
        let stdout = drain(child.stdout.take().expect("piped stdout"));
        let stderr = drain(child.stderr.take().expect("piped stderr"));
        loop {
            // Retain the group leader until stdout closes. A helper can
            // inherit the pipe and outlive gh, even after gh has exited.
            let status = if stdout.is_finished() && stderr.is_finished() {
                child.try_wait()?
            } else {
                None
            };
            if let Some(status) = status {
                return Ok(Output {
                    status,
                    stdout: stdout
                        .join()
                        .map_err(|_| "Release stdout reader failed")??,
                    stderr: stderr
                        .join()
                        .map_err(|_| "Release stderr reader failed")??,
                });
            }
            if Instant::now() >= until {
                let _ = kill_process_group(Pid::from_child(&child), Signal::KILL);
                let _ = child.kill();
                child.wait()?;
                return Err("Release operation deadline exhausted".into());
            }
            std::thread::sleep(Duration::from_millis(1));
        }
    }

    #[derive(Debug)]
    struct GitHubFailure(&'static str, Output);

    impl std::fmt::Display for GitHubFailure {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            let detail = String::from_utf8_lossy(&self.1.stderr);
            write!(
                f,
                "{} ({}) stderr: {}",
                self.0,
                self.1.status,
                if detail.is_empty() {
                    "<empty>"
                } else {
                    detail.trim()
                }
            )
        }
    }
    impl std::error::Error for GitHubFailure {}

    fn checked(command: &mut Command) -> Result<Vec<u8>> {
        let result = output(command)?;
        if !result.status.success() {
            return Err(GitHubFailure("Release command failed", result).into());
        }
        Ok(result.stdout)
    }

    fn api(path: &str) -> Result<Value> {
        Ok(serde_json::from_slice(&checked(
            Command::new("gh").args(["api", path]),
        )?)?)
    }

    fn metadata(tag: &str) -> Result<Option<Value>> {
        let result =
            output(Command::new("gh").args(["api", &format!("repos/{REPO}/releases/tags/{tag}")]))?;
        if !result.status.success() {
            if serde_json::from_slice::<Value>(&result.stdout).is_ok_and(|v| v["status"] == "404") {
                return Ok(None);
            }
            return Err(GitHubFailure("Release lookup failed", result).into());
        }
        let record: Value = serde_json::from_slice(&result.stdout)
            .map_err(|e| format!("exact release {tag} returned malformed metadata: {e}"))?;
        let draft = record["draft"].as_bool().ok_or_else(|| {
            format!("exact release {tag} returned malformed metadata: expected boolean draft")
        })?;
        if record["tag_name"] != tag {
            return Err(
                format!("exact release {tag} returned malformed metadata: tag mismatch").into(),
            );
        }
        Ok((!draft).then_some(record))
    }

    struct Stage(PathBuf);
    impl Drop for Stage {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn download(tag: &str) -> Result<Vec<u8>> {
        let path = env::temp_dir().join(format!("lean-rolling-base-{}", uuid::Uuid::new_v4()));
        fs::DirBuilder::new().mode(0o700).create(&path)?;
        let stage = Stage(path);
        checked(
            Command::new("gh")
                .args(["release", "download", tag, "--repo", REPO, "--dir"])
                .arg(&stage.0)
                .args(["--pattern", "manifest.json"]),
        )?;
        Ok(fs::read(stage.0.join("manifest.json"))?)
    }

    struct Hit {
        tag: String,
        producer: String,
        digest: String,
        indexed: bool,
    }

    fn lookup(verification: bool, named: bool, strict: bool) -> Result<Option<Hit>> {
        let source = identity::source(verification, &mut api)?;
        let native = inputs::partition()?;
        let key = inputs::release_key()?;
        let scope = if named {
            let test = env::var_os("LEAN_CACHE_VOLUME_TEST_ID")
                .filter(|s| !s.is_empty())
                .map(|s| {
                    s.into_string()
                        .map_err(|_| "invalid LEAN_CACHE_VOLUME_TEST_ID")
                })
                .transpose()?;
            manifest::namespace(
                &native,
                &key,
                verification,
                "ci-publisher",
                test.as_deref(),
                Some(&source.reference),
            )?
        } else {
            String::new()
        };
        let mut prefixes = Vec::new();
        for part in inputs::partitions()? {
            for layout in [6, 5, 4] {
                if !named || (part == native && layout == 6) {
                    prefixes.push((
                        part.clone(),
                        layout,
                        manifest::prefix(&part, &key, verification, layout)?,
                    ));
                }
            }
        }
        let mut cursors = HashSet::new();
        let mut after = None::<String>;
        loop {
            let mut gh = Command::new("gh");
            gh.args([
                "api",
                "graphql",
                "-f",
                &format!("query={QUERY}"),
                "-f",
                "owner=the-omega-institute",
                "-f",
                "name=trureturing",
            ]);
            if let Some(cursor) = &after {
                gh.args(["-f", &format!("after={cursor}")]);
            }
            let page: Value =
                serde_json::from_slice(&checked(gh.args(["--jq", ".data.repository.releases"]))?)?;
            for row in page["nodes"].as_array().ok_or("missing Release nodes")? {
                let tag = row["tagName"].as_str().ok_or("missing Release tag")?;
                let draft = row["isDraft"]
                    .as_bool()
                    .ok_or("invalid Release draft flag")?;
                let Some((part, layout, _)) = prefixes.iter().find(|(part, layout, start)| {
                    let id = tag.strip_prefix(start);
                    super::eligible(
                        draft,
                        id.is_some(),
                        id.is_some_and(manifest::valid_publication_id),
                        named,
                        *part == native,
                        *layout == 6,
                    )
                }) else {
                    continue;
                };
                let Some(meta) = metadata(tag)? else { continue };
                manifest::validate_assets(&meta)?;
                let raw = download(tag)?;
                let data = manifest::snapshot(part, tag, &key, verification, &meta, &raw)?;
                let producer = data["producer_commit_sha"]
                    .as_str()
                    .ok_or("missing producer")?;
                let indexed = *layout >= 5;
                let inspect = if named {
                    inspect_sparse_base(
                        *layout == 6,
                        scope.as_bytes(),
                        data["volume_scope"].as_str().unwrap_or_default().as_bytes(),
                        strict,
                        source.commit.as_bytes(),
                        producer.as_bytes(),
                    )
                } else {
                    inspect_compatible_base(
                        true,
                        strict,
                        source.commit.as_bytes(),
                        producer.as_bytes(),
                    )
                };
                if !inspect {
                    continue;
                }
                let verified = identity::producer(&source, &data, &mut api)?;
                let actual = if verified && indexed {
                    inputs::lake_configuration()?
                } else {
                    String::new()
                };
                let expected = data["lake_inputs_sha256"].as_str().unwrap_or_default();
                if accept_verification_base(
                    verified,
                    indexed,
                    expected.as_bytes(),
                    actual.as_bytes(),
                ) {
                    return Ok(Some(Hit {
                        tag: tag.to_owned(),
                        producer: producer.to_owned(),
                        digest: format!("{:x}", Sha256::digest(&raw)),
                        indexed,
                    }));
                }
            }
            let info = &page["pageInfo"];
            if !info["hasNextPage"]
                .as_bool()
                .ok_or("missing Release pagination state")?
            {
                return Ok(None);
            }
            let cursor = info["endCursor"]
                .as_str()
                .filter(|s| !s.is_empty() && cursors.insert(s.to_string()))
                .ok_or("invalid GitHub Release pagination cursor")?;
            after = Some(cursor.to_owned());
        }
    }

    pub(crate) fn select(mode: &str, named: bool, strict: bool) -> Result<ExitCode> {
        use crate::public_preflight::runtime::{Journal, error_kind};
        let log = Journal::start_selection(mode);
        let result = select_and_emit(mode, named, strict);
        if let Some(log) = log {
            match &result {
                Ok(status) => log.finish_selection(status, None, 0),
                Err(error) => {
                    let kind = if let Some(io) = error.downcast_ref::<std::io::Error>() {
                        error_kind(io)
                    } else if error.is::<serde_json::Error>() {
                        "JSONDecodeError"
                    } else if error.is::<env::VarError>() {
                        "KeyError"
                    } else if error.is::<GitHubFailure>() {
                        "GitHubCommandError"
                    } else if error.to_string() == "Release operation deadline exhausted" {
                        "TimeoutError"
                    } else {
                        "ValueError"
                    };
                    log.finish_selection("failed", Some(kind), 2);
                }
            }
        }
        result.map(|_| ExitCode::SUCCESS)
    }

    fn select_and_emit(mode: &str, named: bool, strict: bool) -> Result<&'static str> {
        let _guard = crate::public_preflight::runtime::selection_guard(&env::current_dir()?)?;
        let timeout = env::var_os("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS");
        let seconds = crate::operation_budget::operation_timeout(
            timeout.as_ref().map(|s| s.as_encoded_bytes()),
        )
        .ok_or("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS must be 1..21600")?;
        DEADLINE.set(Some(Instant::now() + Duration::from_secs(seconds.into())));
        let selection = lookup(mode == "verification", named, strict);
        DEADLINE.set(None);
        let hit = selection?;
        let indexed = hit.as_ref().is_some_and(|v| v.indexed);
        let fields = [
            ("found", if hit.is_some() { "true" } else { "false" }),
            ("tag", hit.as_ref().map_or("", |v| v.tag.as_str())),
            ("producer", hit.as_ref().map_or("", |v| v.producer.as_str())),
            (
                "manifest_sha256",
                hit.as_ref().map_or("", |v| v.digest.as_str()),
            ),
            ("indexed", if indexed { "true" } else { "false" }),
        ];
        if let Some(path) = env::var_os("GITHUB_OUTPUT").filter(|v| !v.is_empty()) {
            let mut file = fs::OpenOptions::new()
                .append(true)
                .create(true)
                .open(path)?;
            for (key, value) in fields {
                writeln!(file, "{key}={value}")?;
            }
        }
        let status = if hit.is_some() { "hit" } else { "miss" };
        let mut receipt = json!({"status":status});
        for (key, value) in fields {
            receipt[key] = json!(value);
        }
        println!("LEAN_CACHE_SELECT-BASE {receipt}");
        Ok(status)
    }
}
