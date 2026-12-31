//! GitHub reads for the protected Report worker. Each read has its own
//! four-attempt budget, including timeouts and throttled responses.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(not(verus_keep_ghost), derive(Default))]
struct Observation {
    // A timed-out child has no usable output, even if it wrote a partial page.
    success: Option<bool>,
    status: Option<u16>,
    exhausted: bool,
    has_retry_after: bool,
    rate_message: bool,
    interrupted: bool,
    after: Option<u64>,
    reset: Option<u64>,
}

enum Action {
    Body,
    Reject,
    Wait(u128),
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn limited(o: Observation) -> bool {
        o.status == Some(429u16) || (o.status == Some(403u16)
            && (o.exhausted || o.has_retry_after || o.rate_message))
    }

    spec fn temporary(o: Observation) -> bool {
        o.status == Some(404u16) || o.status == Some(408u16)
            || o.status == Some(500u16) || o.status == Some(502u16)
            || o.status == Some(503u16) || o.status == Some(504u16)
            || (o.status.is_none() && o.interrupted)
    }

    spec fn seconds(o: Observation, attempt: u8, now: u64) -> int {
        let backoff = if attempt == 0 { 1int } else if attempt == 1 { 2int } else { 4int };
        if o.success.is_none() || !limited(o) {
            backoff
        } else {
            let base = if o.has_retry_after && o.after.is_some() {
                if o.after.unwrap() == 0 { 1int } else { o.after.unwrap() as int }
            } else { 60 * backoff };
            let reset = if o.exhausted && o.reset.is_some() {
                o.reset.unwrap() as int - now as int + 1
            } else { 0int };
            if reset > base { reset } else { base }
        }
    }
}

// The header's presence can establish throttling even when its value cannot
// supply a delay. A reset only extends the chosen delay for an exhausted quota.
#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    (action is Body) == (o.success == Some(true) && o.status != Some(304u16)),
    (action is Wait) == (attempt < 3 && (o.success.is_none()
        || (o.success == Some(false) && (limited(o) || temporary(o))))),
    match action {
        Action::Wait(n) => n as int == seconds(o, attempt, now) && n > 0,
        _ => true,
    },
    (action is Reject) == (!(action is Body) && !(action is Wait)),
))]
fn decide(o: Observation, attempt: u8, now: u64) -> Action {
    if let Some(true) = o.success {
        return if o.status == Some(304) {
            Action::Reject
        } else {
            Action::Body
        };
    }
    if attempt >= 3 {
        return Action::Reject;
    }
    let backoff: u128 = match attempt {
        0 => 1,
        1 => 2,
        _ => 4,
    };
    if let None = o.success {
        return Action::Wait(backoff);
    }
    if o.status == Some(429)
        || (o.status == Some(403) && (o.exhausted || o.has_retry_after || o.rate_message))
    {
        let base = match (o.has_retry_after, o.after) {
            (true, Some(0)) => 1,
            (true, Some(n)) => n as u128,
            _ => 60 * backoff,
        };
        if o.exhausted {
            if let Some(at) = o.reset {
                if at >= now {
                    let wait = (at as u128) - (now as u128) + 1;
                    if wait > base {
                        return Action::Wait(wait);
                    }
                }
            }
        }
        return Action::Wait(base);
    }
    if matches!(o.status, Some(404 | 408 | 500 | 502 | 503 | 504))
        || (o.status.is_none() && o.interrupted)
    {
        Action::Wait(backoff)
    } else {
        Action::Reject
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use runtime::get;

#[cfg(not(verus_keep_ghost))]
mod runtime {
    use super::{decide, Action, Observation};
    use crate::{catalog_rate, child::Managed};
    use serde_json::Value;
    use std::{
        collections::BTreeMap,
        error::Error,
        io::{Read, Seek},
        process::{Command, Output, Stdio},
        thread,
        time::{Duration, SystemTime, UNIX_EPOCH},
    };

    type Result<T> = std::result::Result<T, Box<dyn Error>>;

    /// Read one Actions endpoint relative to the protected repository.
    /// Single reads accept a JSON body with or without the included headers.
    /// Paginated reads return the entire slurped value to the owner check.
    pub(crate) fn get(endpoint: &str, pages: bool) -> Result<Value> {
        read(endpoint, pages, capture, thread::sleep)
    }

    fn capture(command: &mut Command, seconds: u64) -> Result<Option<Output>> {
        // Independent files let gh finish even when the job list fills a pipe.
        let mut stdout = tempfile::tempfile()?;
        let mut stderr = tempfile::tempfile()?;
        let child = Managed(
            command
                .stdin(Stdio::null())
                .stdout(stdout.try_clone()?)
                .stderr(stderr.try_clone()?)
                .spawn()?,
        );
        let Some(status) = child.wait_for(seconds)? else {
            return Ok(None);
        };
        stdout.rewind()?;
        stderr.rewind()?;
        let mut output = Output {
            status,
            stdout: Vec::new(),
            stderr: Vec::new(),
        };
        stdout.read_to_end(&mut output.stdout)?;
        stderr.read_to_end(&mut output.stderr)?;
        Ok(Some(output))
    }

    fn read(
        endpoint: &str,
        pages: bool,
        mut run: impl FnMut(&mut Command, u64) -> Result<Option<Output>>,
        mut sleep: impl FnMut(Duration),
    ) -> Result<Value> {
        let path = endpoint.split_once('?').map_or(endpoint, |(path, _)| path);
        if !path.starts_with("actions/")
            || path.split('/').any(|part| matches!(part, "" | "." | ".."))
        {
            return Err("invalid GitHub Actions endpoint".into());
        }
        let mut command = Command::new("gh");
        command.args(["api", "--allow-escape-sequences"]);
        if pages {
            command.args(["--paginate", "--slurp"]);
        } else {
            command.arg("--include");
        }
        command.arg(format!("repos/the-omega-institute/trureturing/{endpoint}"));

        for attempt in 0..4 {
            let output = run(&mut command, 120)?;
            let (observation, body) = match &output {
                None => (Observation::default(), &[][..]),
                Some(reply) => observe(reply, pages, attempt)?,
            };
            let status = observation.status;
            let now = SystemTime::now().duration_since(UNIX_EPOCH)?.as_secs();
            match decide(observation, attempt, now) {
                Action::Body => {
                    if body.iter().all(u8::is_ascii_whitespace) {
                        return Ok(Value::Null);
                    }
                    return serde_json::from_slice(body).map_err(|_| {
                        format!(
                            "GET {path} (attempt {} of 4): invalid GitHub Actions JSON",
                            attempt + 1
                        )
                        .into()
                    });
                }
                Action::Reject => {
                    // Only the numeric status is safe to carry out of the child.
                    let reason = match status {
                        Some(304) => "unexpected HTTP 304 for GitHub Actions".to_owned(),
                        Some(code) => format!("GitHub Actions read failed (HTTP {code})"),
                        None if output.is_none() => "GitHub Actions read timed out".into(),
                        None => "GitHub Actions read failed".into(),
                    };
                    return Err(
                        format!("GET {path} (attempt {} of 4): {reason}", attempt + 1).into(),
                    );
                }
                Action::Wait(seconds) => {
                    // The coordinator's sleep takes a signed nanosecond interval.
                    let nanos = i64::try_from(seconds * 1_000_000_000)
                        .map_err(|_| "GitHub Actions retry interval out of range")?;
                    let reason = match status {
                        Some(code) => format!("HTTP {code}"),
                        None if output.is_none() => "timeout".to_owned(),
                        None => "connection interrupted".to_owned(),
                    };
                    eprintln!(
                        "Report worker verification GET {path} failed ({reason}, attempt {} of 4). Retrying in {seconds}s.",
                        attempt + 1,
                    );
                    sleep(Duration::from_nanos(nanos as u64));
                }
            }
        }
        Err("GitHub Actions read attempts exhausted".into())
    }

    // Split once at the first blank line, leaving all body bytes untouched.
    fn included(bytes: &[u8]) -> Result<(&[u8], &[u8])> {
        for (i, &byte) in bytes.iter().enumerate() {
            if byte == b'\n' {
                let rest = &bytes[i + 1..];
                if let Some(body) = rest
                    .strip_prefix(b"\n")
                    .or_else(|| rest.strip_prefix(b"\r\n"))
                {
                    return Ok((&bytes[..i], body));
                }
            }
        }
        Err("incomplete GitHub Actions headers".into())
    }

    // gh omits headers for --slurp. Only the first whole HTTP status in its
    // diagnostic counts, and an included status always takes precedence.
    fn diagnostic_status(message: &str) -> Option<u16> {
        let word = |c: char| c == '_' || c.is_alphanumeric();
        message.match_indices("HTTP ").find_map(|(start, prefix)| {
            if message[..start].chars().next_back().is_some_and(word) {
                return None;
            }
            let tail = &message[start + prefix.len()..];
            let code = tail.get(..3)?;
            if !code.bytes().all(|byte| byte.is_ascii_digit())
                || tail[3..].chars().next().is_some_and(word)
            {
                return None;
            }
            code.parse().ok()
        })
    }

    fn decimal(value: &str) -> Option<u64> {
        if value.is_empty() || !value.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        // An overflowing decimal still represents a wait, never a missing hint.
        Some(value.parse().unwrap_or(u64::MAX))
    }

    fn observe(reply: &Output, pages: bool, attempt: u8) -> Result<(Observation, &[u8])> {
        let mut o = Observation {
            success: Some(reply.status.success()),
            ..Observation::default()
        };
        let mut body = reply.stdout.as_slice();
        let mut headers = BTreeMap::new();
        if !pages && body.starts_with(b"HTTP/") {
            let (head, rest) = included(body)?;
            body = rest;
            let text = String::from_utf8_lossy(head);
            let mut lines = text.lines();
            o.status = lines
                .next()
                .and_then(|line| line.split_whitespace().nth(1))
                .and_then(|code| code.parse().ok());
            if o.status.is_none() {
                return Err("invalid GitHub Actions status".into());
            }
            for line in lines {
                if let Some((name, value)) = line.split_once(':') {
                    headers.insert(name.to_ascii_lowercase(), value.trim().to_owned());
                }
            }
        }
        if reply.status.success() {
            return Ok((o, body));
        }
        let message = String::from_utf8_lossy(&reply.stderr);
        if o.status.is_none() {
            o.status = diagnostic_status(&message);
        }
        let lower = message.to_lowercase();
        o.rate_message = lower.contains("rate limit");
        o.interrupted = [
            "timed out",
            "i/o timeout",
            "connection reset",
            "unexpected eof",
            "tls handshake",
        ]
        .iter()
        .any(|reason| lower.contains(reason));
        o.exhausted = headers
            .get("x-ratelimit-remaining")
            .is_some_and(|v| v == "0");
        o.reset = headers.get("x-ratelimit-reset").and_then(|v| decimal(v));
        o.has_retry_after = headers.contains_key("retry-after");
        if let Some(after) = headers.get("retry-after").filter(|v| !v.is_empty()) {
            // Share the catalog's date reader with the local clock. The host
            // ignores Date and applies the reset separately to the final wait.
            o.after = decimal(after).or_else(|| {
                headers.remove("date");
                headers.remove("x-ratelimit-reset");
                catalog_rate::runtime::retry_delay(o.status?, &headers, &message, attempt)
                    .ok()
                    .flatten()
            });
        }
        Ok((o, body))
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use serde_json::json;
        use std::{ffi::OsStr, os::unix::process::ExitStatusExt};

        fn reply(exit: i32, stdout: &str, stderr: &str) -> Output {
            Output {
                status: std::process::ExitStatus::from_raw(exit << 8),
                stdout: stdout.as_bytes().to_vec(),
                stderr: stderr.as_bytes().to_vec(),
            }
        }

        fn wait(output: Output, pages: bool, attempt: u8, now: u64) -> Option<u128> {
            let (observation, _) = observe(&output, pages, attempt).unwrap();
            match decide(observation, attempt, now) {
                Action::Wait(seconds) => Some(seconds),
                Action::Reject => None,
                Action::Body => panic!("expected a failed read"),
            }
        }

        #[test]
        fn quota_signals_and_backoff() {
            for (attempt, delay) in [(0, Some(60)), (1, Some(120)), (2, Some(240)), (3, None)] {
                for message in ["gh: (HTTP 429)", "gh: SeConDary Rate Limit (HTTP 403)"] {
                    assert_eq!(wait(reply(1, "[]", message), true, attempt, 100), delay);
                }
            }
            for (headers, delay) in [
                ("", None),
                ("X-RateLimit-Remaining: 900\r\n", None),
                ("X-RateLimit-Remaining: 00\r\n", None),
                ("X-RateLimit-Remaining: 0\r\n", Some(60)),
                ("Retry-After:\r\n", Some(60)),
                ("Retry-After: malformed\r\n", Some(60)),
                ("Retry-After: 0\r\n", Some(1)),
                ("Retry-After: 5\r\nrEtRy-AfTeR: 7\r\n", Some(7)),
                ("Retry-After: Sun, 06 Nov 1994 08:49:37 GMT\r\nDate: Sun, 06 Nov 1994 08:49:00 GMT\r\n", Some(1)),
                (
                    "X-RateLimit-Remaining: 0\r\nRetry-After: 3\r\nX-RateLimit-Reset: 500\r\n",
                    Some(401),
                ),
                (
                    "X-RateLimit-Remaining: 0\r\nRetry-After: 500\r\nX-RateLimit-Reset: 500\r\n",
                    Some(500),
                ),
                ("X-RateLimit-Remaining: 0\r\nX-RateLimit-Reset: 101\r\n", Some(60)),
                ("X-RateLimit-Remaining: 0\r\nX-RateLimit-Reset: 99\r\n", Some(60)),
                ("X-RateLimit-Remaining: 0\r\nX-RateLimit-Reset: bad\r\n", Some(60)),
                ("Retry-After: 3\r\nX-RateLimit-Reset: 500\r\n", Some(3)),
            ] {
                let stdout = format!("HTTP/2.0 403\r\n{headers}\r\n{{}}");
                assert_eq!(wait(reply(1, &stdout, "denied"), false, 0, 100), delay);
            }
        }

        #[test]
        fn retries_only_temporary_get_failures() {
            for status in [404, 408, 500, 502, 503, 504] {
                let stdout = format!("HTTP/2.0 {status}\n\n{{}}");
                for (attempt, delay) in [(0, Some(1)), (1, Some(2)), (2, Some(4)), (3, None)] {
                    assert_eq!(
                        wait(reply(1, &stdout, "HTTP 403"), false, attempt, 0),
                        delay
                    );
                }
            }
            for reason in [
                "TIMED OUT",
                "i/o timeout",
                "Connection reset",
                "unexpected EOF",
                "TLS handshake",
            ] {
                assert_eq!(wait(reply(1, "", reason), true, 0, 0), Some(1));
            }
            for message in [
                "HTTP 401: timed out",
                "HTTP 403: connection reset",
                "HTTP 418",
                "HTTP 618",
                "HTTP 422; proxy HTTP 503",
                "_HTTP 503",
                "HTTP 5034",
                "HTTP 503suffix",
                "http 503",
                "TLS certificate error",
            ] {
                assert_eq!(wait(reply(1, "", message), true, 0, 0), None);
            }
        }

        #[test]
        fn timeouts_and_404_share_the_budget_and_can_recover() {
            let replies = [
                None,
                Some(reply(1, "", "gh: Not Found (HTTP 404)")),
                None,
                Some(reply(0, "HTTP/2.0 200 OK\r\n\r\n{\n\"id\":91\n}", "")),
            ];
            let mut replies = replies.into_iter();
            let mut sleeps = Vec::new();
            let result = read(
                "actions/runs/91",
                false,
                |command, timeout| {
                    assert_eq!(command.get_program(), "gh");
                    assert!(command.get_args().eq([
                        "api",
                        "--allow-escape-sequences",
                        "--include",
                        "repos/the-omega-institute/trureturing/actions/runs/91",
                    ]
                    .map(OsStr::new)));
                    assert_eq!(timeout, 120);
                    Ok(replies.next().expect("at most four calls"))
                },
                |duration| sleeps.push(duration.as_secs()),
            )
            .unwrap();
            assert_eq!(result, json!({"id":91}));
            assert_eq!(sleeps, [1, 2, 4]);
            assert!(replies.next().is_none());
        }

        #[test]
        fn pagination_preserves_the_slurped_document() {
            let pages = json!([{"jobs":[1]},{"jobs":[2]}]);
            let result = read(
                "actions/runs/91/attempts/2/jobs?per_page=100",
                true,
                |command, timeout| {
                    assert_eq!(command.get_program(), "gh");
                    assert!(command.get_args().eq([
                        "api",
                        "--allow-escape-sequences",
                        "--paginate",
                        "--slurp",
                        "repos/the-omega-institute/trureturing/actions/runs/91/attempts/2/jobs?per_page=100",
                    ].map(OsStr::new)));
                    assert_eq!(timeout, 120);
                    Ok(Some(reply(0, &pages.to_string(), "")))
                },
                |_| panic!("successful read has no retry"),
            ).unwrap();
            assert_eq!(result, pages);
        }

        #[test]
        fn rejects_without_echoing_child_output_or_retrying() {
            for (exit, stdout, expected) in [
                (
                    1,
                    "HTTP/2.0 403\nX-GitHub-Request-Id: private\n\nprivate",
                    "HTTP 403",
                ),
                (1, "HTTP/2.0 304\n\n", "unexpected HTTP 304"),
                (0, "HTTP/2.0 304\n\n", "unexpected HTTP 304"),
                (
                    0,
                    "HTTP/2.0 200\n\ninvalid private JSON",
                    "invalid GitHub Actions JSON",
                ),
            ] {
                let mut calls = 0;
                let error = read(
                    "actions/artifacts/9",
                    false,
                    |_, _| {
                        calls += 1;
                        Ok(Some(reply(exit, stdout, "private")))
                    },
                    |_| panic!("permanent failure has no retry"),
                )
                .unwrap_err()
                .to_string();
                assert_eq!(calls, 1);
                assert!(error.contains(expected));
                assert!(!error.contains("private"));
            }
        }

        #[test]
        fn fourth_timeout_fails_without_another_wait() {
            let mut calls = 0;
            let mut sleeps = Vec::new();
            let error = read(
                "actions/artifacts/9",
                false,
                |_, _| {
                    calls += 1;
                    Ok(None)
                },
                |duration| sleeps.push(duration.as_secs()),
            )
            .unwrap_err();
            assert_eq!(calls, 4);
            assert_eq!(sleeps, [1, 2, 4]);
            assert_eq!(
                error.to_string(),
                "GET actions/artifacts/9 (attempt 4 of 4): GitHub Actions read timed out"
            );
        }
    }
}
