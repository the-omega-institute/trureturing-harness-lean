//! Read GitHub observations and protected first-parent ranges for compiler pins and Reports.
use crate::publication_policy::equal_bytes;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

enum Reply {
    Body,
    Missing,
    CheckLimit,
    Refused,
}

// gh can print headers before a read fails. Only its final not-found
// diagnostic with exit code 1 establishes the absence of an optional Release.
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    (out is Body) == (exit == 0 && (status == 0 || 200 <= status < 300)),
    (out is Missing) == (optional && exit == 1 && status == 404
        && message.len() >= 10
        && message@.subrange(message.len() - 10, message.len() as int) == "(HTTP 404)".spec_bytes()),
    (out is CheckLimit) == (exit == 1 && attempt < 3 && (status == 403 || status == 429)),
    (out is Refused) == (!(out is Body) && !(out is Missing) && !(out is CheckLimit)),
))]
fn reply(exit: i32, status: u16, optional: bool, attempt: u8, message: &[u8]) -> Reply {
    if exit == 0 && (status == 0 || (status >= 200 && status < 300)) {
        Reply::Body
    } else if optional
        && exit == 1
        && status == 404
        && message.len() >= 10
        && equal_bytes(
            &message[message.len() - 10..message.len()],
            "(HTTP 404)".as_bytes(),
        )
    {
        Reply::Missing
    } else if exit == 1 && attempt < 3 && (status == 403 || status == 429) {
        Reply::CheckLimit
    } else {
        Reply::Refused
    }
}

// Without Retry-After, a quota reset can extend the normal backoff, never shorten it.
#[cfg_attr(verus_keep_ghost, verus_spec(wait => ensures
    (wait is Some) == (delay <= remaining && (explicit || fallback <= remaining)),
    wait is Some ==> wait->Some_0 == if explicit || delay >= fallback { delay } else { fallback },
))]
fn pin_wait(explicit: bool, delay: u64, fallback: u64, remaining: u64) -> Option<u64> {
    let seconds = if explicit || delay >= fallback {
        delay
    } else {
        fallback
    };
    if seconds <= remaining {
        Some(seconds)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(more => ensures
    more == (exists|j: int| 0 <= j && j + 10 <= link.len()
        && #[trigger] link@.subrange(j, j + 10) == "rel=\"next\"".spec_bytes()),
))]
fn has_next(link: &[u8]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= link.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] link@.subrange(j, j + 10) != "rel=\"next\"".spec_bytes(),
        decreases link.len() - i,
    ))]
    while link.len() - i >= 10 {
        if equal_bytes(&link[i..i + 10], "rel=\"next\"".as_bytes()) {
            #[cfg(verus_keep_ghost)]
            proof! { assert(link@.subrange(i as int, i as int + 10) == "rel=\"next\"".spec_bytes()); }
            return true;
        }
        i += 1;
    }
    false
}

enum History<'a> {
    Empty,
    Full,
    Compare(&'a str),
    Reject,
}

// Compiler pins request their own comparison (None). Report supplies either
// a comparison or JSON null, and only distinct endpoints need a comparison.
#[cfg_attr(verus_keep_ghost, verus_spec(plan => ensures
    (plan is Empty) == (marker is Some && marker->Some_0.spec_bytes() == tip.spec_bytes()
        && supplied != Some(true)),
    (plan is Full) == (marker is None && supplied != Some(true)),
    (plan is Compare) == (marker is Some && marker->Some_0.spec_bytes() != tip.spec_bytes()
        && supplied != Some(false)),
    plan is Compare ==> marker is Some && plan == History::Compare(marker->Some_0),
    (plan is Reject) == (supplied is Some && supplied->Some_0 !=
        (marker is Some && marker->Some_0.spec_bytes() != tip.spec_bytes())),
))]
fn history_plan<'a>(tip: &str, marker: Option<&'a str>, supplied: Option<bool>) -> History<'a> {
    if let Some(stop) = marker {
        if !equal_bytes(tip.as_bytes(), stop.as_bytes()) {
            return match supplied {
                Some(false) => History::Reject,
                _ => History::Compare(stop),
            };
        }
    }
    match (marker, supplied) {
        (_, Some(true)) => History::Reject,
        (Some(_), _) => History::Empty,
        (None, _) => History::Full,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(depth => ensures
    (depth is Some) == (base@ == marker@ && 0 < ahead < u64::MAX),
    depth is Some ==> depth->Some_0 == ahead + 1,
))]
fn fetch_depth(base: &[u8], marker: &[u8], ahead: u64) -> Option<u64> {
    if equal_bytes(base, marker) && ahead > 0 && ahead < u64::MAX {
        Some(ahead + 1)
    } else {
        None
    }
}

// Compare proves ancestry in the DAG. The marker must also occur in rev-list --first-parent.
#[cfg_attr(verus_keep_ghost, verus_spec(range => ensures
    (range is Some) == (commits.len() > 0 && commits@[0]@ == tip@
        && (marker is None || exists|j:int| 0 <= j < commits.len() &&
            (#[trigger] commits@[j])@ == marker->Some_0@)),
    range is Some ==> range->Some_0@ == commits@.subrange(0, range->Some_0.len() as int),
    range is Some && marker is None ==> range->Some_0@ == commits@,
    range is Some && marker is Some ==> range->Some_0.len() < commits.len()
        && commits@[range->Some_0.len() as int]@ == marker->Some_0@
        && forall|j: int| 0 <= j < range->Some_0.len() ==> (#[trigger] commits@[j])@ != marker->Some_0@,
))]
fn history_prefix<'a>(
    commits: &'a [&'a [u8]],
    tip: &[u8],
    marker: Option<&[u8]>,
) -> Option<&'a [&'a [u8]]> {
    if commits.is_empty() || !equal_bytes(commits[0], tip) {
        return None;
    }
    let Some(stop) = marker else {
        return Some(commits);
    };
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= commits.len(), marker == Some(stop),
            commits.len() > 0, commits@[0]@ == tip@,
            forall|j:int| 0 <= j < i ==> (#[trigger] commits@[j])@ != stop@,
        decreases commits.len() - i,
    ))]
    while i < commits.len() {
        if equal_bytes(commits[i], stop) {
            #[cfg(verus_keep_ghost)]
            proof! { assert(commits@[i as int]@ == stop@); }
            return Some(&commits[0..i]);
        }
        i += 1;
    }
    None
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::{
        History, Reply, fetch_depth, has_next, history_plan, history_prefix, pin_wait, reply,
    };
    use crate::{
        catalog_rate::runtime::retry_delay,
        catalog_transport::runtime::{Response, parse},
        compiler_pin::runtime::{PinResult, Reads},
        module_promotion::runtime::Scratch,
        operation_budget::output_until,
        publication_policy::commit_id,
    };
    use serde_json::Value;
    use std::{
        collections::BTreeMap,
        env, fs,
        path::{Path, PathBuf},
        process::{Command, Output},
        time::{Duration, Instant},
    };

    type Runner = dyn Fn(&mut Command, u64, Option<Instant>) -> PinResult<Output> + Send + Sync;

    fn command_deadline(now: Instant, seconds: u64, deadline: Option<Instant>) -> Instant {
        let cap = now + Duration::from_secs(seconds);
        deadline.map_or(cap, |end| end.min(cap))
    }

    pub(crate) struct Github {
        repository: String,
        server_url: String,
        temp: PathBuf,
        run: Box<Runner>,
        sleep: fn(Duration),
    }

    // The plan reader needs the final HTTP status, not a substring from a
    // transport diagnostic or a JSON error. Keep the CLI diagnostic intact.
    #[derive(Debug)]
    struct HttpFailure {
        status: u16,
        message: String,
    }

    impl std::fmt::Display for HttpFailure {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            write!(
                f,
                "GitHub read failed (HTTP {}): {}",
                self.status, self.message
            )
        }
    }
    impl std::error::Error for HttpFailure {}

    pub(crate) fn http_status(error: &(dyn std::error::Error + 'static)) -> Option<u16> {
        error
            .downcast_ref::<HttpFailure>()
            .map(|failure| failure.status)
    }

    enum Read<'a> {
        Json { optional: bool },
        Asset,
        Download(&'a Path),
    }

    // gh api --include may spell the HTTP/2 version with a minor component.
    fn response(
        mut stdout: Vec<u8>,
        message: &str,
        json: bool,
        success: bool,
    ) -> PinResult<Response> {
        if json && stdout.starts_with(b"HTTP/") {
            if stdout.starts_with(b"HTTP/2.0 ") {
                stdout.drain(6..8);
            }
            return parse(stdout);
        }
        if json && success {
            return Err("missing GitHub response headers".into());
        }
        let status = if success {
            0
        } else {
            message
                .split_once("HTTP ")
                .and_then(|(_, rest)| rest.split(|c: char| !c.is_ascii_digit()).next())
                .filter(|code| code.len() == 3)
                .and_then(|code| code.parse().ok())
                .unwrap_or_default()
        };
        Ok(Response {
            status,
            headers: BTreeMap::new(),
            body: stdout,
        })
    }

    impl Github {
        pub(crate) fn new(repository: &str, server_url: &str, temp: &Path) -> Self {
            Self {
                repository: repository.to_owned(),
                server_url: server_url.to_owned(),
                temp: temp.to_owned(),
                run: Box::new(|command, seconds, deadline| {
                    output_until(command, command_deadline(Instant::now(), seconds, deadline))
                }),
                sleep: std::thread::sleep,
            }
        }

        pub(crate) fn repository(&self) -> &str {
            &self.repository
        }

        pub(crate) fn artifact(&self, id: u64) -> PinResult<Vec<u8>> {
            let mut command = Command::new("gh");
            command.arg("api").arg(format!(
                "repos/{}/actions/artifacts/{id}/zip",
                self.repository
            ));
            Ok(self
                .gh(&mut command, Read::Asset)?
                .ok_or("missing compiler artifact")?
                .body)
        }

        fn quota(&self, headers: &mut BTreeMap<String, String>) -> PinResult<()> {
            // gh run download does not expose rate limit headers.
            let output = (self.run)(
                Command::new("gh").args([
                    "api",
                    "rate_limit",
                    "--jq",
                    ".resources.core | select(.remaining == 0) | .reset",
                ]),
                30,
                None,
            )?;
            if output.status.success() {
                let reset = String::from_utf8_lossy(&output.stdout);
                if let Ok(seconds) = reset.trim().parse::<u64>() {
                    headers.insert("x-ratelimit-remaining".into(), "0".into());
                    headers.insert("x-ratelimit-reset".into(), seconds.to_string());
                }
            }
            Ok(())
        }

        fn gh(&self, command: &mut Command, read: Read<'_>) -> PinResult<Option<Response>> {
            let deadline = Instant::now() + Duration::from_secs(65 * 60);
            let optional = matches!(read, Read::Json { optional: true });
            for attempt in 0..4 {
                if let Read::Download(dir) = read {
                    if !dir.symlink_metadata()?.is_dir() || fs::read_dir(dir)?.next().is_some() {
                        return Err("source pin download requires an empty directory".into());
                    }
                }
                let output = (self.run)(command, 120, None)?;
                let message = String::from_utf8_lossy(&output.stderr);
                let success = output.status.success();
                let mut result = response(
                    output.stdout,
                    &message,
                    matches!(read, Read::Json { .. }),
                    success,
                )?;
                let status = result.status;
                match reply(
                    output.status.code().unwrap_or(-1),
                    status,
                    optional,
                    attempt,
                    message.trim_end().as_bytes(),
                ) {
                    Reply::Body => return Ok(Some(result)),
                    Reply::Missing => return Ok(None),
                    Reply::Refused => {
                        if matches!(read, Read::Json { .. })
                            && output.status.code() == Some(1)
                            && status >= 400
                            && message.trim_end().ends_with(&format!("(HTTP {status})"))
                        {
                            return Err(HttpFailure {
                                status,
                                message: message.trim().into(),
                            }
                            .into());
                        }
                        return Err(format!(
                            "GitHub read failed (HTTP {status}): {}",
                            message.trim()
                        )
                        .into());
                    }
                    Reply::CheckLimit => {}
                }
                if matches!(read, Read::Download(_))
                    && message
                        .to_ascii_lowercase()
                        .contains("api rate limit exceeded")
                {
                    self.quota(&mut result.headers)?;
                }
                let Some(delay) = retry_delay(status, &result.headers, &message, attempt)? else {
                    return Err(
                        format!("GitHub read refused (HTTP {status}): {}", message.trim()).into(),
                    );
                };
                let delay = pin_wait(
                    result.headers.contains_key("retry-after"),
                    delay,
                    60 << attempt,
                    deadline.saturating_duration_since(Instant::now()).as_secs(),
                )
                // The Report coordinator uses the GitHub diagnostic to decide
                // whether the failed observation can be retried later.
                .ok_or_else(|| {
                    format!(
                        "GitHub rate limit exceeds the pin retry budget: {}",
                        message.trim()
                    )
                })?;
                eprintln!("GitHub rate limit on compiler pin read, retry in {delay}s");
                (self.sleep)(Duration::from_secs(delay));
            }
            Err("GitHub read attempts exhausted".into())
        }

        fn json(&self, endpoint: &str, optional: bool) -> PinResult<Option<(Value, bool)>> {
            let mut command = Command::new("gh");
            command
                .args(["api", "--include"])
                .arg(format!("repos/{}/{endpoint}", self.repository));
            let Some(result) = self.gh(&mut command, Read::Json { optional })? else {
                return Ok(None);
            };
            let more = result
                .headers
                .get("link")
                .is_some_and(|s| has_next(s.as_bytes()));
            Ok(Some((serde_json::from_slice(&result.body)?, more)))
        }

        fn git(
            &self,
            command: &mut Command,
            seconds: u64,
            deadline: Option<Instant>,
        ) -> PinResult<Vec<u8>> {
            let output = (self.run)(
                command.env_remove("GIT_DIR").env_remove("GIT_WORK_TREE"),
                seconds,
                deadline,
            )?;
            if !output.status.success() {
                return Err(format!(
                    "read protected dev history: {}",
                    String::from_utf8_lossy(&output.stderr).trim()
                )
                .into());
            }
            Ok(output.stdout)
        }
    }

    impl Reads for Github {
        fn api(&self, endpoint: &str) -> PinResult<Value> {
            self.json(endpoint, false)?
                .map(|(body, _)| body)
                .ok_or_else(|| "missing GitHub response".into())
        }

        fn optional(&self, endpoint: &str) -> PinResult<Option<Value>> {
            Ok(self.json(endpoint, true)?.map(|(body, _)| body))
        }

        fn pages(&self, endpoint: &str) -> PinResult<Vec<Value>> {
            let mut pages = Vec::new();
            let mut url = endpoint.to_owned();
            loop {
                let (body, more) = self.json(&url, false)?.ok_or("missing GitHub page")?;
                pages.push(body);
                if !more {
                    return Ok(pages);
                }
                // Only follow the relation. Keep the endpoint bound to this repository.
                let separator = if endpoint.contains('?') { '&' } else { '?' };
                url = format!("{endpoint}{separator}page={}", pages.len() + 1);
            }
        }

        fn asset(&self, id: u64) -> PinResult<Vec<u8>> {
            let mut command = Command::new("gh");
            command
                .args(["api", "-H", "Accept: application/octet-stream"])
                .arg(format!("repos/{}/releases/assets/{id}", self.repository));
            Ok(self
                .gh(&mut command, Read::Asset)?
                .ok_or("missing Release asset")?
                .body)
        }

        fn download(&self, run: &str, name: &str, destination: &Path) -> PinResult<()> {
            let mut command = Command::new("gh");
            command
                .args([
                    "run",
                    "download",
                    run,
                    "-R",
                    &self.repository,
                    "-n",
                    name,
                    "--dir",
                ])
                .arg(destination);
            self.gh(&mut command, Read::Download(destination))?
                .ok_or("missing compiler pin")?;
            Ok(())
        }

        fn history(&self, tip: &str, marker: Option<&str>) -> PinResult<Vec<String>> {
            self.first_parents(tip, marker, None)
        }
    }

    pub(crate) fn report_history(
        tip: &str,
        marker: Option<&str>,
        comparison: &Value,
        remaining: Duration,
    ) -> PinResult<Vec<String>> {
        let deadline = Instant::now()
            .checked_add(remaining)
            .ok_or("invalid Report history time budget")?;
        let temp = PathBuf::from(env::var_os("RUNNER_TEMP").ok_or("missing RUNNER_TEMP")?);
        if !temp.is_absolute() {
            return Err("expected an absolute RUNNER_TEMP for Report history".into());
        }
        let repository = env::var("GITHUB_REPOSITORY").map_err(|_| "missing GITHUB_REPOSITORY")?;
        let server = env::var("GITHUB_SERVER_URL").map_err(|_| "missing GITHUB_SERVER_URL")?;
        if repository.is_empty() || server.is_empty() {
            return Err("missing GitHub repository or server for Report history".into());
        }
        Github::new(&repository, &server, &temp).first_parents(
            tip,
            marker,
            Some((comparison, deadline)),
        )
    }

    impl Github {
        fn first_parents(
            &self,
            tip: &str,
            marker: Option<&str>,
            report: Option<(&Value, Instant)>,
        ) -> PinResult<Vec<String>> {
            if !commit_id(tip.as_bytes()) || marker.is_some_and(|s| !commit_id(s.as_bytes())) {
                return Err("invalid protected dev revision".into());
            }
            let supplied = report.map(|(row, _)| !row.is_null());
            let depth = match history_plan(tip, marker, supplied) {
                History::Reject => {
                    return Err("unexpected or missing Report history comparison".into());
                }
                History::Empty => return Ok(Vec::new()),
                History::Full => None,
                History::Compare(stop) => {
                    let fetched;
                    let comparison = match report {
                        Some((row, _)) => row,
                        None => {
                            fetched = self.api(&format!("compare/{stop}...{tip}?per_page=1"))?;
                            &fetched
                        }
                    };
                    let base = comparison["merge_base_commit"]["sha"]
                        .as_str()
                        .ok_or("missing merge base")?;
                    let ahead = comparison["ahead_by"]
                        .as_u64()
                        .ok_or("invalid comparison depth")?;
                    Some(
                        fetch_depth(base.as_bytes(), stop.as_bytes(), ahead)
                            .ok_or("invalid protected dev comparison")?,
                    )
                }
            };
            let deadline = report.map(|(_, end)| end);
            if deadline.is_some_and(|end| Instant::now() >= end) {
                return Err("Report history deadline exhausted".into());
            }
            let history = Scratch::named(&self.temp, "compiler-pin-first-parents")?;
            self.git(
                Command::new("git")
                    .args(["init", "--bare", "--quiet"])
                    .arg(&history.0),
                30,
                deadline,
            )?;
            let mut fetch = Command::new("git");
            fetch.arg("-C").arg(&history.0).args([
                "fetch",
                "--quiet",
                "--no-tags",
                "--filter=tree:0",
            ]);
            if let Some(n) = depth {
                fetch.arg(format!("--depth={n}"));
            }
            fetch
                .arg(format!("{}/{}.git", self.server_url, self.repository))
                .arg(tip);
            self.git(&mut fetch, 300, deadline)?;
            let bytes = self.git(
                Command::new("git").arg("-C").arg(&history.0).args([
                    "rev-list",
                    "--first-parent",
                    tip,
                ]),
                60,
                deadline,
            )?;
            let rows: Vec<_> = std::str::from_utf8(&bytes)?
                .lines()
                .map(str::as_bytes)
                .collect();
            let range = history_prefix(&rows, tip.as_bytes(), marker.map(str::as_bytes))
                .ok_or("missing tip or marker in protected dev first-parent history")?;
            let selected = range
                .iter()
                .map(|row| {
                    if !commit_id(row) {
                        return Err("invalid protected dev first parent".into());
                    }
                    Ok(std::str::from_utf8(row)?.to_owned())
                })
                .collect::<PinResult<Vec<_>>>()?;
            if deadline.is_some_and(|end| Instant::now() >= end) {
                return Err("Report history deadline exhausted".into());
            }
            Ok(selected)
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use serde_json::json;
        use std::{
            os::unix::{fs::symlink, process::ExitStatusExt},
            process::ExitStatus,
            sync::{Arc, Mutex},
        };

        const TIP: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        const MID: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
        const STOP: &str = "cccccccccccccccccccccccccccccccccccccccc";

        fn output(code: i32, body: impl AsRef<[u8]>, error: &str) -> Output {
            Output {
                status: ExitStatus::from_raw(code << 8),
                stdout: body.as_ref().to_vec(),
                stderr: error.as_bytes().to_vec(),
            }
        }

        fn mock(
            temp: &Path,
            execute: impl Fn(&str, Vec<&str>, u64) -> PinResult<Output> + Send + Sync + 'static,
        ) -> Github {
            mock_until(temp, None, execute)
        }

        fn mock_until(
            temp: &Path,
            expected: Option<Instant>,
            execute: impl Fn(&str, Vec<&str>, u64) -> PinResult<Output> + Send + Sync + 'static,
        ) -> Github {
            let mut client = Github::new("owner/repo", "https://github.com", temp);
            client.run = Box::new(move |cmd, seconds, deadline| {
                assert_eq!(deadline, expected);
                execute(
                    cmd.get_program().to_str().unwrap(),
                    cmd.get_args().map(|v| v.to_str().unwrap()).collect(),
                    seconds,
                )
            });
            client.sleep = |_| panic!("unexpected retry");
            client
        }

        #[test]
        fn complete_pages_bind_the_original_endpoint_and_keep_binary_assets_opaque() -> PinResult<()>
        {
            let client = mock(Path::new("."), |name, args, timeout| {
                assert_eq!((name, timeout), ("gh", 120));
                Ok(match args.as_slice() {
                    [
                        "api",
                        "--include",
                        "repos/owner/repo/actions/runs/9/artifacts?per_page=100",
                    ] => output(
                        0,
                        "HTTP/2.0 200 OK\r\nLink: <https://elsewhere.invalid/>; rel=\"next\"\r\n\r\n{\"artifacts\":[]}",
                        "",
                    ),
                    [
                        "api",
                        "--include",
                        "repos/owner/repo/actions/runs/9/artifacts?per_page=100&page=2",
                    ] => output(
                        0,
                        "HTTP/2 200\nlink: <1>; rel=\"prev\"\n\n{\"artifacts\":[9]}",
                        "",
                    ),
                    [
                        "api",
                        "-H",
                        "Accept: application/octet-stream",
                        "repos/owner/repo/releases/assets/7",
                    ] => output(0, b"HTTP/2 404\n\n\x00\xff", ""),
                    _ => panic!("unexpected command {args:?}"),
                })
            });
            assert_eq!(
                client.pages("actions/runs/9/artifacts?per_page=100")?,
                [json!({"artifacts":[]}), json!({"artifacts":[9]})]
            );
            assert_eq!(client.asset(7)?, b"HTTP/2 404\n\n\x00\xff");
            Ok(())
        }

        #[test]
        fn history_requires_a_consistent_terminal_http_failure() {
            for (exit, message, expected) in [
                (1, "gh: unavailable (HTTP 503)\n", Some(503)),
                (1, "HTTP 503 before disconnection", None),
                (1, "gh: forbidden (HTTP 403)", None),
                (2, "gh: unavailable (HTTP 503)", None),
            ] {
                let client = mock(Path::new("."), move |_, _, _| {
                    Ok(output(exit, "HTTP/2 503\n\n{}", message))
                });
                let err = client.pages("jobs").unwrap_err();
                assert_eq!(http_status(err.as_ref()), expected);
            }
        }

        #[test]
        fn missing_requires_an_optional_http_not_found_and_never_a_partial_listing() -> PinResult<()>
        {
            let client = mock(Path::new("."), |_, args, _| {
                Ok(match args[2] {
                    "repos/owner/repo/release" => output(
                        1,
                        "HTTP/1.1 404 Not Found\r\n\r\n{}",
                        "gh: Not Found (HTTP 404)\n",
                    ),
                    "repos/owner/repo/denied" => output(1, "HTTP/2 403\n\n{}", "denied"),
                    "repos/owner/repo/status" => output(1, "", "gh: Not Found (HTTP 404)\n"),
                    "repos/owner/repo/interrupted" => {
                        output(1, "", "expected HTTP 404 but connection reset")
                    }
                    "repos/owner/repo/eof" => {
                        output(1, "HTTP/2.0 404 Not Found\r\n\r\n", "unexpected EOF\n")
                    }
                    "repos/owner/repo/cancelled" => {
                        output(2, "HTTP/2 404\n\n", "gh: Not Found (HTTP 404)\n")
                    }
                    "repos/owner/repo/mismatch" => {
                        output(1, "HTTP/2 500\n\n{}", "gh: Not Found (HTTP 404)")
                    }
                    "repos/owner/repo/bad" => output(0, "HTTP/2 200\n\n[", ""),
                    "repos/owner/repo/tags?per_page=100" => {
                        output(0, "HTTP/2 200\nlink: rel=\"next\"\n\n[]", "")
                    }
                    "repos/owner/repo/tags?per_page=100&page=2" => {
                        return Err("deadline exhausted".into());
                    }
                    _ => panic!("unexpected command {args:?}"),
                })
            });
            assert_eq!(client.optional("release")?, None);
            assert_eq!(client.optional("status")?, None);
            assert!(client.optional("interrupted").is_err());
            assert!(client.optional("eof").is_err());
            assert!(client.optional("cancelled").is_err());
            assert!(client.optional("mismatch").is_err());
            assert!(client.api("release").is_err());
            assert!(client.optional("denied").is_err());
            assert!(client.optional("bad").is_err());
            assert!(client.pages("tags?per_page=100").is_err());
            Ok(())
        }

        #[test]
        fn rate_limit_recovery_and_per_read_budget() -> PinResult<()> {
            let count = Arc::new(Mutex::new(0));
            let observed = count.clone();
            let mut client = mock(Path::new("."), move |_, args, _| {
                let mut n = observed.lock().unwrap();
                *n += 1;
                Ok(match args[2] {
                    "repos/owner/repo/dev" if *n == 1 => {
                        output(1, "HTTP/2 403\nRetry-After: 2\n\n", "denied")
                    }
                    "repos/owner/repo/dev" => output(0, "HTTP/2 200\n\ntrue", ""),
                    "repos/owner/repo/long" => output(1, "HTTP/2 429\nRetry-After: 3901\n\n", ""),
                    "repos/owner/repo/busy" => output(1, "HTTP/2 429\n\n", ""),
                    _ => panic!("unexpected command {args:?}"),
                })
            });
            client.sleep = |wait| assert_eq!(wait.as_secs(), 2);
            assert_eq!(client.api("dev")?, true);
            assert!(client.api("long").is_err());
            client.sleep = |wait| assert!(matches!(wait.as_secs(), 60 | 120 | 240));
            assert!(client.api("busy").is_err());
            assert_eq!(*count.lock().unwrap(), 7);
            Ok(())
        }

        #[test]
        fn download_rechecks_an_empty_directory_and_queries_exhausted_quota() -> PinResult<()> {
            let dir = Scratch::named(&std::env::temp_dir(), "pin-download-test")?;
            let path = dir.0.join("pin");
            fs::create_dir(&path)?;
            let link = dir.0.join("alias");
            symlink(&path, &link)?;
            let target = path.clone();
            let count = Arc::new(Mutex::new(0));
            let observed = count.clone();
            let mut client = mock(&dir.0, move |program, args, seconds| {
                assert_eq!(program, "gh");
                let mut n = observed.lock().unwrap();
                *n += 1;
                if *n == 2 {
                    assert_eq!(seconds, 30);
                    assert_eq!(
                        args,
                        [
                            "api",
                            "rate_limit",
                            "--jq",
                            ".resources.core | select(.remaining == 0) | .reset"
                        ]
                    );
                    return Ok(output(0, "1\n", ""));
                }
                assert_eq!(seconds, 120);
                assert_eq!(
                    args,
                    [
                        "run",
                        "download",
                        "9",
                        "-R",
                        "owner/repo",
                        "-n",
                        "generation-pin-9",
                        "--dir",
                        target.to_str().unwrap()
                    ]
                );
                if *n == 1 {
                    return Ok(output(1, "", "gh: API rate limit exceeded (HTTP 403)"));
                }
                fs::write(target.join("source"), format!("{TIP}\n"))?;
                Ok(output(0, "", ""))
            });
            client.sleep = |wait| assert_eq!(wait.as_secs(), 60);
            let download = |p: &Path| client.download("9", "generation-pin-9", p);
            assert!(download(&link).is_err());
            download(&path)?;
            assert!(download(&path).is_err());
            assert_eq!(*count.lock().unwrap(), 3);
            assert_eq!(fs::read_to_string(path.join("source"))?, format!("{TIP}\n"));
            Ok(())
        }

        #[test]
        fn a_partial_download_cannot_be_reused_for_a_retry() -> PinResult<()> {
            let dir = Scratch::named(&std::env::temp_dir(), "pin-partial-test")?;
            let partial = dir.0.join("source");
            let mut client = mock(&dir.0, move |_, _, _| {
                assert!(!partial.exists());
                fs::write(&partial, b"incomplete")?;
                Ok(output(1, "", "gh: rate limit (HTTP 429)"))
            });
            client.sleep = |wait| assert_eq!(wait.as_secs(), 60);
            assert!(client.download("9", "generation-pin-9", &dir.0).is_err());
            assert_eq!(fs::read(dir.0.join("source"))?, b"incomplete");
            Ok(())
        }

        #[test]
        fn reject_invalid_comparisons_before_git() {
            let end = Instant::now() + Duration::from_secs(30);
            let report = mock(Path::new("."), |_, _, _| panic!("unexpected history read"));
            for (base, ahead) in [
                (TIP, json!(3)),
                (STOP, json!(false)),
                (STOP, json!("3")),
                (STOP, json!(3.0)),
                (STOP, json!(-1)),
                (STOP, json!(0)),
                (STOP, json!(u64::MAX)),
            ] {
                let body = json!({"ahead_by":ahead,"merge_base_commit":{"sha":base}});
                assert!(
                    report
                        .first_parents(TIP, Some(STOP), Some((&body, end)))
                        .is_err()
                );
                let client = mock(Path::new("."), move |program, _, _| {
                    assert_eq!(program, "gh");
                    Ok(output(0, format!("HTTP/2 200\n\n{body}"), ""))
                });
                assert!(client.history(TIP, Some(STOP)).is_err());
            }
        }

        #[test]
        fn report_requires_a_comparison_only_for_distinct_endpoints() -> PinResult<()> {
            let client = mock(Path::new("."), |_, _, _| panic!("unexpected history read"));
            let end = Instant::now() + Duration::from_secs(30);
            let row = json!({"ahead_by":3,"merge_base_commit":{"sha":STOP}});
            let read = |tip: &str, marker: Option<&str>, value: &Value| {
                client.first_parents(tip, marker, Some((value, end)))
            };
            assert!(read(TIP, Some(TIP), &Value::Null)?.is_empty());
            assert!(read(TIP, Some(TIP), &row).is_err());
            assert!(read(TIP, None, &row).is_err());
            assert!(read(TIP, Some(STOP), &Value::Null).is_err());
            assert!(read(TIP, Some(STOP), &json!({"ahead_by":3})).is_err());
            assert!(read(TIP, Some("bad"), &row).is_err());
            assert!(read("bad", Some("bad"), &Value::Null).is_err());
            assert!(client.history("bad", Some(STOP)).is_err());
            assert!(client.history(TIP, Some("bad")).is_err());
            assert!(client.history(TIP, Some(TIP))?.is_empty());
            Ok(())
        }

        #[test]
        fn report_git_caps_share_one_deadline_without_rounding() {
            let start = Instant::now();
            let end = start + Duration::from_millis(45_250);
            assert_eq!(
                command_deadline(start, 30, Some(end)),
                start + Duration::from_secs(30)
            );
            for (elapsed, cap) in [(5, 300), (45, 60)] {
                let now = start + Duration::from_secs(elapsed);
                assert_eq!(command_deadline(now, cap, Some(end)), end);
            }
            assert_eq!(
                command_deadline(start, 300, None),
                start + Duration::from_secs(300)
            );
            let client = mock(Path::new("."), |_, _, _| panic!("expired history read"));
            let result = client.first_parents(TIP, None, Some((&Value::Null, start)));
            assert!(result.unwrap_err().to_string().contains("deadline"));
        }

        #[test]
        fn require_exclusive_first_parent_range_even_with_a_valid_merge_base() -> PinResult<()> {
            let dir = Scratch::named(&std::env::temp_dir(), "pin-history-test")?;
            let history = dir
                .0
                .join(format!("compiler-pin-first-parents-{}", std::process::id()));
            let root = history.clone();
            let run = move |rows: &'static str, marker: Option<&str>, deadline: Option<Instant>| {
                let path = root.clone();
                let bounded = marker.is_some();
                let temp = root.parent().unwrap();
                let step = Mutex::new(if bounded && deadline.is_none() { 0 } else { 1 });
                let client = mock_until(temp, deadline, move |program, args, seconds| {
                    let folder = path.to_str().unwrap();
                    let mut step = step.lock().unwrap();
                    *step += 1;
                    match (*step, program, args.as_slice(), seconds) {
                        (1, "gh", ["api", "--include", url], 120) => {
                            assert!(!path.exists());
                            assert_eq!(
                                *url,
                                format!("repos/owner/repo/compare/{STOP}...{TIP}?per_page=1")
                            );
                            Ok(output(
                                0,
                                format!(
                                    "HTTP/2 200\n\n{}",
                                    json!({"ahead_by":3,"merge_base_commit":{"sha":STOP}})
                                ),
                                "",
                            ))
                        }
                        (2, "git", ["init", "--bare", "--quiet", d], 30) if *d == folder => {
                            fs::write(path.join("HEAD"), b"ref: refs/heads/dev\n")?;
                            Ok(output(0, "", ""))
                        }
                        (
                            3,
                            "git",
                            [
                                "-C",
                                d,
                                "fetch",
                                "--quiet",
                                "--no-tags",
                                "--filter=tree:0",
                                rest @ ..,
                            ],
                            300,
                        ) if *d == folder => {
                            let mut expected = vec!["https://github.com/owner/repo.git", TIP];
                            if bounded {
                                expected.insert(0, "--depth=4")
                            }
                            assert_eq!(rest, expected);
                            if rows == "fail-fetch" {
                                return Ok(output(1, "", "fetch failed"));
                            }
                            if rows == "timeout" {
                                return Err("Release operation deadline exhausted".into());
                            }
                            Ok(output(0, "", ""))
                        }
                        (4, "git", ["-C", d, "rev-list", "--first-parent", TIP], 60)
                            if *d == folder =>
                        {
                            Ok(output(
                                0,
                                rows.replace('T', TIP).replace('M', MID).replace('S', STOP),
                                "",
                            ))
                        }
                        _ => panic!("unexpected {program} {args:?} {seconds}"),
                    }
                });
                match deadline {
                    None => client.history(TIP, marker),
                    Some(end) => {
                        let row = if bounded {
                            json!({"ahead_by":3,"merge_base_commit":{"sha":STOP}})
                        } else {
                            Value::Null
                        };
                        client.first_parents(TIP, marker, Some((&row, end)))
                    }
                }
            };
            for deadline in [None, Some(Instant::now() + Duration::from_secs(30))] {
                for rows in [
                    "",
                    "T\nM\n",
                    "M\nS\n",
                    "T\nbad\nS\n",
                    "fail-fetch",
                    "timeout",
                ] {
                    assert!(run(rows, Some(STOP), deadline).is_err());
                    assert!(!history.exists());
                }
                assert_eq!(run("T\nM\nS\n", Some(STOP), deadline)?, [TIP, MID]);
                assert_eq!(run("T\nM\n", None, deadline)?, [TIP, MID]);
                assert!(!history.exists());
            }
            Ok(())
        }
    }
}
