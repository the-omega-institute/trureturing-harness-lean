//! Single authenticated GitHub API exchange for the Release catalog.
//! HTTP failure statuses belong to the caller's retry and publication policy.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(limit => ensures
    limit == if remaining_ms > 120000 { 120000u128 } else { remaining_ms },
    (limit == 0) == (remaining_ms == 0),
))]
fn timeout_ms(remaining_ms: u128) -> u128 {
    if remaining_ms > 120_000 {
        120_000
    } else {
        remaining_ms
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (token@.len() > 0 && forall|j: int| 0 <= j < token@.len() ==>
        33 <= (#[trigger] token@[j]) <= 126)
))]
fn bearer(token: &[u8]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= token.len(),
            forall|j: int| 0 <= j < i ==> 33 <= (#[trigger] token@[j]) <= 126,
        decreases token.len() - i,
    ))]
    while i < token.len() {
        if token[i] < 33 || token[i] > 126 {
            return false;
        }
        i += 1;
    }
    !token.is_empty()
}

enum Head {
    Interim,
    Final,
    Reject,
}

#[cfg_attr(verus_keep_ghost, verus_spec(head => ensures
    (head is Interim) == (100 <= status < 200 && status != 101),
    (head is Final) == (200 <= status < 600),
    (head is Reject) == (status < 100 || status == 101 || status >= 600),
))]
fn classify(status: u16) -> Head {
    if status < 100 || status == 101 || status >= 600 {
        Head::Reject
    } else if status < 200 {
        Head::Interim
    } else {
        Head::Final
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use std::{
        collections::BTreeMap,
        error::Error,
        io::Write,
        path::Path,
        process::{Command, Stdio},
        time::Duration,
    };

    type Result<T> = std::result::Result<T, Box<dyn Error>>;

    pub struct Response {
        pub status: u16,
        pub headers: BTreeMap<String, String>,
        pub body: Vec<u8>,
    }

    const INTERRUPTED: &str = "GitHub connection interrupted";

    fn slug(value: &str) -> bool {
        !matches!(value, "" | "." | "..")
            && value
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'_' | b'-'))
    }

    fn command(
        root: &Path,
        repo: &str,
        path: &str,
        token: &str,
        payload: Option<&str>,
        timeout: Duration,
    ) -> Result<Command> {
        let ms = timeout_ms(timeout.as_millis());
        // curl interprets zero as an unlimited transfer.
        if ms == 0 {
            return Err("Release operation deadline exhausted".into());
        }
        if !bearer(token.as_bytes()) {
            return Err("invalid GitHub bearer token".into());
        }
        if !repo
            .split_once('/')
            .is_some_and(|(owner, name)| slug(owner) && slug(name))
            || path.is_empty()
            || path.starts_with('/')
            || path.contains("://")
            || path.contains(['\\', '#'])
            || !path.bytes().all(|b| b.is_ascii_graphic())
            || path.split('/').any(|part| matches!(part, "." | ".."))
        {
            return Err("invalid authenticated GitHub API address".into());
        }
        let url = format!("https://api.github.com/repos/{repo}/{path}");
        if url.contains(token) || payload.is_some_and(|body| body.contains(token)) {
            return Err("credential in GitHub request arguments".into());
        }
        let mut curl = Command::new("curl");
        curl.current_dir(root)
            .env_remove("GH_TOKEN")
            .env_remove("GITHUB_TOKEN")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            // -q must be the first argument to suppress the default curl configuration.
            .args([
                "-q",
                "--silent",
                "--globoff",
                "--proto",
                "=https",
                "--max-redirs",
                "0",
            ])
            .args(["--suppress-connect-headers", "--include", "--max-time"])
            .arg(format!("{}.{:03}", ms / 1000, ms % 1000))
            .args(["--request", if payload.is_some() { "POST" } else { "GET" }])
            .args(["--header", "@-"])
            .args(["--header", "Accept: application/vnd.github+json"])
            .args(["--header", "User-Agent: trureturing-generation"]);
        if let Some(body) = payload {
            // In particular, curl must never interpret the payload as @filename.
            if !body.is_ascii() || serde_json::from_str::<serde_json::Value>(body).is_err() {
                return Err("expected ASCII JSON for GitHub POST".into());
            }
            curl.args([
                "--header",
                "Content-Type: application/json",
                "--data-binary",
                body,
            ]);
        }
        curl.args(["--url", &url]);
        Ok(curl)
    }

    fn authorize(mut input: impl Write, token: &str) -> std::io::Result<()> {
        writeln!(input, "Authorization: Bearer {token}")
    }

    /// Perform one exchange. Only transport and framing errors fail here.
    pub(crate) fn request(
        root: &Path,
        repo: &str,
        path: &str,
        token: &str,
        payload: Option<&str>,
        timeout: Duration,
    ) -> Result<Response> {
        let mut curl = command(root, repo, path, token, payload, timeout)?;
        let mut child = curl.spawn().map_err(|_| INTERRUPTED)?;
        if child
            .stdin
            .take()
            .is_none_or(|input| authorize(input, token).is_err())
        {
            let _ = child.kill();
            let _ = child.wait();
            return Err(INTERRUPTED.into());
        }
        let output = child.wait_with_output().map_err(|_| INTERRUPTED)?;
        if !output.status.success() {
            return Err(INTERRUPTED.into());
        }
        parse(output.stdout)
    }

    fn line<'a>(rest: &mut &'a [u8]) -> Result<&'a [u8]> {
        let end = rest.iter().position(|&b| b == b'\n').ok_or(INTERRUPTED)?;
        let (line, tail) = rest.split_at(end);
        *rest = &tail[1..];
        Ok(line.strip_suffix(b"\r").unwrap_or(line))
    }

    pub(crate) fn parse(mut wire: Vec<u8>) -> Result<Response> {
        let mut rest = wire.as_slice();
        loop {
            let mut fields = line(&mut rest)?.split(|&b| b == b' ');
            if !matches!(
                fields.next(),
                Some(b"HTTP/1.0" | b"HTTP/1.1" | b"HTTP/2" | b"HTTP/3")
            ) {
                return Err(INTERRUPTED.into());
            }
            let code = fields
                .next()
                .filter(|v| v.len() == 3 && v.iter().all(u8::is_ascii_digit))
                .ok_or(INTERRUPTED)?;
            let status = std::str::from_utf8(code)?.parse::<u16>()?;
            let mut headers = BTreeMap::new();
            loop {
                let field = line(&mut rest)?;
                if field.is_empty() {
                    break;
                }
                let colon = field.iter().position(|&b| b == b':').ok_or(INTERRUPTED)?;
                let name = std::str::from_utf8(&field[..colon]).map_err(|_| INTERRUPTED)?;
                if name.is_empty() || !name.bytes().all(|b| b.is_ascii_graphic()) {
                    return Err(INTERRUPTED.into());
                }
                // HTTPMessage.get returns the first value for duplicate fields.
                headers.entry(name.to_ascii_lowercase()).or_insert_with(|| {
                    field[colon + 1..]
                        .trim_ascii()
                        .iter()
                        .copied()
                        .map(char::from)
                        .collect()
                });
            }
            match classify(status) {
                Head::Interim => continue,
                Head::Reject => return Err(INTERRUPTED.into()),
                Head::Final => {
                    let offset = wire.len() - rest.len();
                    wire.drain(..offset);
                    return Ok(Response {
                        status,
                        headers,
                        body: wire,
                    });
                }
            }
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        const TOKEN: &str = "fixture-secret";
        const REPO: &str = "owner/repo";
        const PATH: &str = "releases/tags/lean-modules-abc";

        #[test]
        fn curl_receives_one_url_and_authorization_only_on_stdin() {
            let json = r#"{"name":"Lean \u00b7 cache"}"#;
            for (path, payload, method) in [(PATH, None, "GET"), ("releases", Some(json), "POST")] {
                let cmd = command(
                    Path::new("."),
                    REPO,
                    path,
                    TOKEN,
                    payload,
                    Duration::from_secs(180),
                )
                .unwrap();
                let args: Vec<_> = cmd.get_args().map(|s| s.to_str().unwrap()).collect();
                let pair = |key: &str, value: &str| args.windows(2).any(|w| w == [key, value]);
                assert_eq!(args[0], "-q");
                assert!(args.contains(&"--include"));
                assert!(args.contains(&"--globoff"));
                assert!(pair("--proto", "=https"));
                assert!(pair("--max-redirs", "0"));
                assert!(pair("--max-time", "120.000"));
                assert!(pair("--request", method));
                assert!(pair(
                    "--url",
                    &format!("https://api.github.com/repos/{REPO}/{path}")
                ));
                assert!(pair("--header", "@-"));
                assert!(pair("--header", "Accept: application/vnd.github+json"));
                assert!(pair("--header", "User-Agent: trureturing-generation"));
                assert_eq!(
                    pair("--header", "Content-Type: application/json"),
                    payload.is_some()
                );
                assert_eq!(pair("--data-binary", json), payload.is_some());
                assert!(args.iter().all(|arg| !arg.contains(TOKEN)));
                assert!(
                    !args
                        .iter()
                        .any(|arg| matches!(*arg, "--retry" | "-L" | "--location"))
                );
                let mut input = Vec::new();
                authorize(&mut input, TOKEN).unwrap();
                assert_eq!(input, b"Authorization: Bearer fixture-secret\n");
            }
        }

        #[test]
        fn invalid_requests_fail_before_spawn() {
            for (path, token, payload) in [
                (PATH, "", None),
                (PATH, "bad\r\nOther: value", None),
                ("https://example.invalid", TOKEN, None),
                ("releases/fixture-secret", TOKEN, None),
                ("releases", TOKEN, Some("@file")),
                ("releases", TOKEN, Some(r#"{"name":"\q"}"#)),
                ("releases", TOKEN, Some(r#"{"name":"fixture-secret"}"#)),
                ("releases", TOKEN, Some("\"non-ascii \u{b7}\"")),
            ] {
                let err = command(
                    Path::new("."),
                    REPO,
                    path,
                    token,
                    payload,
                    Duration::from_secs(1),
                )
                .unwrap_err();
                assert!(!err.to_string().contains(TOKEN));
            }
            assert!(command(Path::new("."), REPO, PATH, TOKEN, None, Duration::ZERO).is_err());
            let cmd = command(
                Path::new("."),
                REPO,
                PATH,
                TOKEN,
                None,
                Duration::from_millis(75),
            )
            .unwrap();
            assert!(cmd.get_args().any(|a| a == "0.075"));
        }

        #[test]
        fn only_final_headers_are_returned_and_body_is_opaque() {
            let bytes = b"HTTP/1.1 100 Continue\r\nX-Tmp: ignored\r\n\r\nHTTP/2 429 \r\nRetry-After: 7\r\nX-RateLimit-Remaining: 0\r\nDate: Thu, 01 Jan 1970 00:00:00 GMT\r\n\r\n\xff\0\r\n\r\nHTTP/1.1 200 OK";
            let reply = parse(bytes.to_vec()).unwrap();
            assert_eq!(reply.status, 429);
            assert_eq!(reply.headers.len(), 3);
            assert_eq!(reply.headers["retry-after"], "7");
            assert_eq!(reply.headers["x-ratelimit-remaining"], "0");
            assert_eq!(reply.headers["date"], "Thu, 01 Jan 1970 00:00:00 GMT");
            assert_eq!(reply.body, b"\xff\0\r\n\r\nHTTP/1.1 200 OK");
        }

        #[test]
        fn http_errors_keep_the_first_rate_limit_header() {
            let reply = parse(
                b"HTTP/1.1 403 Forbidden\r\nRetry-After: 5\r\nretry-after: 9\r\n\r\nlimited"
                    .to_vec(),
            )
            .unwrap();
            assert_eq!(reply.status, 403);
            assert_eq!(reply.headers["retry-after"], "5");
            assert_eq!(reply.body, b"limited");
        }

        #[test]
        fn redirect_is_a_response_and_broken_framing_is_an_error() {
            let reply =
                parse(b"HTTP/1.1 302 Found\nLocation: https://example.invalid/\n\n".to_vec())
                    .unwrap();
            assert_eq!(reply.status, 302);
            assert!(reply.body.is_empty());
            for bad in [
                "",
                "HTTP/1.1 100 Continue\r\n\r\n",
                "HTTP/2 20\n\n",
                "HTTP/2 200\nbroken\n\n",
                "HTTP/2 200\r\n",
            ] {
                assert!(parse(bad.as_bytes().to_vec()).is_err());
            }
        }
    }
}
