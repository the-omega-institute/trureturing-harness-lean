use crate::{policy, publication, Result};
use serde::Deserialize;
use serde_json::{json, Value};
use std::{
    collections::BTreeMap,
    env,
    io::{self, BufRead, BufReader, Write},
    path::Path,
    process::{Command, Stdio},
    time::{Duration, Instant},
};

const REPO: &str = "the-omega-institute/trureturing";
const PREFIX: &str = "lean-modules-";
const MARKER: &str = "refs/heads/lean-modules-published";
const TIMEOUT: &str = "STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS";

fn budget() -> Result<u64> {
    let Some(raw) = env::var_os(TIMEOUT) else {
        return Ok(1800);
    };
    let seconds = raw
        .to_str()
        .filter(|s| !s.is_empty() && s.bytes().all(|c| c.is_ascii_digit()))
        .and_then(|s| s.trim_start_matches('0').parse::<u64>().ok())
        .unwrap_or(0);
    if policy::compiler_discovery_budget(seconds) {
        Ok(seconds)
    } else {
        Err(format!("{TIMEOUT} must be 1..21600").into())
    }
}

fn marker_matches(source: &str) -> Result<bool> {
    let output = Command::new("gh")
        .args([
            "api",
            &format!("repos/{REPO}/git/ref/heads/lean-modules-published"),
        ])
        .output()?;
    if !output.status.success() {
        let error: Option<Value> = serde_json::from_slice(&output.stdout).ok();
        let diagnostic = String::from_utf8_lossy(&output.stderr);
        let missing = match error.as_ref().and_then(|doc| doc.get("status")) {
            Some(status) => status == "404" || status == 404,
            None => diagnostic
                .match_indices("HTTP 404")
                .any(|(start, matched)| {
                    let word = |c: char| c.is_alphanumeric() || c == '_';
                    !diagnostic[..start].ends_with(word)
                        && !diagnostic[start + matched.len()..].starts_with(word)
                }),
        };
        if missing {
            return Ok(false);
        }
        return Err(format!("read compiler cache ref: {diagnostic}").into());
    }
    let doc: Value = serde_json::from_slice(&output.stdout)?;
    let sha = doc["object"]["sha"]
        .as_str()
        .ok_or("missing compiler cache ref SHA")?;
    if doc["ref"] != MARKER || !policy::compiler_cache_version(PREFIX.as_bytes(), sha.as_bytes()) {
        return Err("invalid published module cache ref".into());
    }
    Ok(sha == source)
}

fn accepted(source: &str, version: &str, end: Instant) -> Result<bool> {
    let remaining = end
        .checked_duration_since(Instant::now())
        .ok_or("compiler discovery timed out")?
        .as_millis();
    let raw = Command::new("chrono-host-release")
        .args(["release-document", REPO, version, &remaining.to_string()])
        .stderr(Stdio::inherit())
        .output()?;
    if !raw.status.success() {
        return Err("compiler publication read failed".into());
    }
    match publication::evidence(version, &serde_json::from_slice(&raw.stdout)?)? {
        publication::Evidence::Published => Ok(true),
        publication::Evidence::Unpublished => Ok(false),
        publication::Evidence::CheckMarker => marker_matches(source),
    }
}

// Run inside the Chrono process budget so tag discovery, API reads and ref lookup
// share a deadline. Closing the source stream releases its temporary Git history.
pub(super) fn observe() -> Result<()> {
    let end = Instant::now() + Duration::from_secs(budget()?);
    let mut child = Command::new("chrono-host-release")
        .args(["source-tag-history", REPO, "dev", PREFIX])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    let mut input = child.stdin.take().ok_or("missing tag request stream")?;
    let mut lines = BufReader::new(child.stdout.take().ok_or("missing tag history")?).lines();
    let selected = (|| -> Result<Option<String>> {
        for source in &mut lines {
            let source = source?;
            if !policy::compiler_cache_version(PREFIX.as_bytes(), source.as_bytes()) {
                return Err("invalid compiler cache source".into());
            }
            let tag = format!("{PREFIX}{source}");
            if accepted(&source, &tag, end)? {
                return Ok(Some(tag));
            }
            // The iterator can exit as soon as it emits its last source.
            if let Err(error) = input.write_all(b"\n") {
                if error.kind() == io::ErrorKind::BrokenPipe {
                    break;
                }
                return Err(error.into());
            }
        }
        Ok(None)
    })();
    drop(input);
    drop(lines);
    let status = child.wait()?;
    let selected = selected?;
    if !status.success() {
        return Err("compiler release history failed".into());
    }
    if let Some(tag) = selected {
        writeln!(io::stdout().lock(), "{tag}")?
    }
    Ok(())
}

#[derive(Deserialize)]
struct Streams {
    exit_code: i32,
    stdout_length: usize,
    stderr_length: usize,
}

pub(super) fn write_version(path: &Path) -> Result<()> {
    let seconds = budget()?;
    let tmp = tempfile::tempdir()?;
    let mut environment: BTreeMap<_, _> = env::vars_os()
        .filter_map(|(k, v)| Some((k.into_string().ok()?, v.into_string().ok()?)))
        .collect();
    environment.insert(
        "TMPDIR".into(),
        tmp.path()
            .to_str()
            .ok_or("invalid temporary directory")?
            .into(),
    );
    let spec = json!({"program":env::current_exe()?,"args":["observe-compiler-publication"],
                    "env":environment,"timeout_seconds":seconds,"output_limit_bytes":1048576});
    let mut runner = Command::new("chrono-harness")
        .arg("run-command-v1")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    let send = (|| -> Result<()> {
        let mut input = runner.stdin.take().ok_or("missing Chrono command input")?;
        serde_json::to_writer(&mut input, &spec)?;
        input.write_all(b"\n")?;
        Ok(())
    })();
    let output = runner.wait_with_output()?;
    send?;
    if !output.status.success() {
        return Err("bounded compiler publication read failed".into());
    }
    let boundary = output
        .stdout
        .iter()
        .position(|b| *b == b'\n')
        .ok_or("missing Chrono command receipt")?;
    let (header, streams) = output.stdout.split_at(boundary + 1);
    let sizes: Streams = serde_json::from_slice(header)?;
    let (stdout, stderr) = streams
        .split_at_checked(sizes.stdout_length)
        .ok_or("truncated Chrono command output")?;
    if sizes.stderr_length != stderr.len() {
        return Err("truncated Chrono command diagnostics".into());
    }
    io::stderr().lock().write_all(stderr)?;
    if sizes.exit_code != 0 {
        return Err("compiler publication discovery failed".into());
    }
    if stdout.is_empty() {
        return Ok(());
    }
    let source = stdout
        .strip_prefix(PREFIX.as_bytes())
        .and_then(|s| s.strip_suffix(b"\n"))
        .ok_or("invalid discovered version")?;
    if !policy::compiler_cache_version(PREFIX.as_bytes(), source) {
        return Err("invalid discovered version".into());
    }
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    use std::os::unix::fs::PermissionsExt;
    let permissions = match std::fs::metadata(path) {
        Ok(original) => original.permissions(),
        Err(err) if err.kind() == io::ErrorKind::NotFound => std::fs::Permissions::from_mode(0o666),
        Err(err) => return Err(err.into()),
    };
    let mut marker = tempfile::Builder::new()
        .permissions(permissions)
        .tempfile_in(parent)?;
    marker.write_all(stdout)?;
    marker.persist(path)?;
    Ok(())
}
