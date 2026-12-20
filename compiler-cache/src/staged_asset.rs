//! Bounded, resumable GitHub downloads for staged compiler indexes.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

enum Action {
    Body,
    Redirect,
    Api,
    Refresh,
    Retry,
    Reject,
}

// Rate-limit handling precedes this decision. A signed request never carries
// the API credential, and a second redirect from the CDN is not followed.
#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    (action is Body) == (200 <= status < 300),
    (action is Redirect) == (!signed && status == 302),
    (action is Api) == (public && !signed && (status == 401 || status == 403 || status == 404)),
    (action is Refresh) == (signed && !refreshed &&
        (status == 401 || status == 403 || status == 404 || status == 618)),
    (action is Retry) == (status == 500 || status == 502 || status == 503 || status == 504),
))]
fn route(status: u16, public: bool, signed: bool, refreshed: bool) -> Action {
    let denied = status == 401 || status == 403 || status == 404;
    if 200 <= status && status < 300 {
        Action::Body
    } else if !signed && status == 302 {
        Action::Redirect
    } else if public && !signed && denied {
        Action::Api
    } else if signed && !refreshed && (denied || status == 618) {
        Action::Refresh
    } else if status == 500 || status == 502 || status == 503 || status == 504 {
        Action::Retry
    } else {
        Action::Reject
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (range_matches && ((status == 200 && !resumed) || (status == 206 && resumed))),
))]
fn valid_range(resumed: bool, status: u16, range_matches: bool) -> bool {
    range_matches && status == if resumed { 206 } else { 200 }
}

// These unauthenticated error responses are decided entirely by their headers.
#[cfg_attr(verus_keep_ghost, verus_spec(allow => ensures
    allow == ((signed && status == 618 && exit == 18)
        || (public && (status == 403 || status == 404) && capped
            && (exit == 0 || exit == 18 || exit == 23))),
))]
fn headers_only(public: bool, signed: bool, status: u16, exit: i32, capped: bool) -> bool {
    (signed && status == 618 && exit == 18)
        || (public
            && (status == 403 || status == 404)
            && capped
            && (exit == 0 || exit == 18 || exit == 23))
}

#[cfg_attr(verus_keep_ghost, verus_spec(allow => ensures
    allow == (api && trusted_api && valid_token),
))]
fn authorize(api: bool, trusted_api: bool, valid_token: bool) -> bool {
    api && trusted_api && valid_token
}

#[cfg_attr(verus_keep_ghost, verus_spec(delay => ensures
    delay == if attempt == 0 { 1u8 } else if attempt == 1 { 2u8 }
        else if attempt == 2 { 4u8 } else if attempt == 3 { 8u8 } else { 0u8 },
))]
fn retry_seconds(attempt: u8) -> u8 {
    match attempt {
        0 => 1,
        1 => 2,
        2 => 4,
        3 => 8,
        _ => 0,
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::{Action, authorize, headers_only, retry_seconds, route, valid_range};
    use crate::catalog_rate::runtime::retry_delay;
    use crate::catalog_transport::runtime::{Response, parse};
    use serde_json::Value;
    use std::{
        error::Error,
        io::{Read, Write},
        os::unix::process::CommandExt,
        path::Path,
        process::{Command, Stdio},
        thread,
        time::{Duration, Instant},
    };

    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    const LIMIT: u64 = 128 * 1024 * 1024;
    const DEADLINE: &str = "Release operation deadline exhausted";
    const INTERRUPTED: &str = "GitHub connection interrupted";

    fn segment(s: &str) -> bool {
        !matches!(s, "" | "." | "..")
            && s.bytes()
                .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_' | b'.'))
    }

    fn signed_address(url: &str) -> bool {
        let Some((scheme, rest)) = url.split_once("://") else {
            return false;
        };
        let authority = rest.split(['/', '?', '#']).next().unwrap_or_default();
        let host = authority.strip_suffix(":443").unwrap_or(authority);
        scheme.eq_ignore_ascii_case("https")
            && url.bytes().all(|b| b.is_ascii_graphic() && b != b'\\')
            && host
                .to_ascii_lowercase()
                .ends_with(".githubusercontent.com")
            && host.split('.').all(|label| {
                !label.is_empty()
                    && !label.starts_with('-')
                    && !label.ends_with('-')
                    && label
                        .bytes()
                        .all(|b| b.is_ascii_alphanumeric() || b == b'-')
            })
    }

    struct Asset {
        id: u64,
        size: u64,
        public: String,
        api: String,
    }

    impl Asset {
        fn new(repo: &str, tag: &str, asset: &Value) -> Result<Self> {
            let invalid = "invalid Release asset identity";
            let id = asset["id"].as_u64().filter(|id| *id > 0).ok_or(invalid)?;
            let size = asset["size"]
                .as_u64()
                .filter(|v| (1..=LIMIT).contains(v))
                .ok_or(invalid)?;
            let name = asset["name"]
                .as_str()
                .filter(|s| segment(s))
                .ok_or(invalid)?;
            if !segment(tag)
                || !repo
                    .split_once('/')
                    .is_some_and(|(a, b)| segment(a) && segment(b))
            {
                return Err("invalid GitHub Release address".into());
            }
            Ok(Self {
                id,
                size,
                public: format!("https://github.com/{repo}/releases/download/{tag}/{name}"),
                api: format!("https://api.github.com/repos/{repo}/releases/assets/{id}"),
            })
        }
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum Origin {
        Public,
        Api,
        Signed,
    }

    struct Request<'a> {
        origin: Origin,
        url: &'a str,
        cursor: u64,
        size: u64,
        no_cache: bool,
    }

    fn command(root: &Path, token: &str, req: &Request<'_>, timeout: Duration) -> Result<Command> {
        let millis = timeout.as_millis().min(120_000);
        if millis == 0 {
            return Err(DEADLINE.into());
        }
        let api = authorize(
            req.origin == Origin::Api,
            req.url.starts_with("https://api.github.com/repos/"),
            !token.is_empty() && token.bytes().all(|b| b.is_ascii_graphic()),
        );
        if req.origin == Origin::Api && !api {
            return Err("invalid authenticated GitHub API request".into());
        }
        if !token.is_empty() && req.url.contains(token) {
            return Err("credential in GitHub request arguments".into());
        }
        let mut curl = Command::new("curl");
        curl.current_dir(root)
            .process_group(0)
            .env_remove("GH_TOKEN")
            .env_remove("GITHUB_TOKEN")
            .stdin(if api { Stdio::piped() } else { Stdio::null() })
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .args([
                "-q",
                "--silent",
                "--globoff",
                "--proto",
                "=https",
                "--max-redirs",
                "0",
                "--suppress-connect-headers",
                "--include",
                "--max-time",
            ])
            .arg(format!("{}.{:03}", millis / 1000, millis % 1000))
            .args([
                "--request",
                "GET",
                "--header",
                "User-Agent: trureturing-generation",
            ])
            .args([
                "--header",
                if req.origin == Origin::Public {
                    "Accept: application/vnd.github+json"
                } else {
                    "Accept: application/octet-stream"
                },
            ]);
        if api {
            curl.args(["--header", "@-"]);
        }
        if req.no_cache {
            curl.args(["--header", "Cache-Control: no-cache"]);
        }
        if req.cursor != 0 {
            curl.arg("--header")
                .arg(format!("Range: bytes={}-{}", req.cursor, req.size - 1));
        }
        curl.args(["--url", req.url]);
        Ok(curl)
    }

    // The shared parser accepts statuses through 599. Normalize only the
    // CDN's final 618 during parsing so all header blocks are still validated.
    fn parse_asset(mut wire: Vec<u8>, origin: Origin) -> Result<Response> {
        if origin == Origin::Signed {
            let mut offset = 0;
            let mut lines = wire.split_inclusive(|b| *b == b'\n');
            while let Some(line) = lines.next() {
                let mut fields = line.trim_ascii_end().split(|b| *b == b' ');
                let Some(version) = fields.next() else { break };
                let Some(code) = fields.next() else { break };
                if code == b"618" {
                    let pos = offset + version.len() + 1;
                    wire[pos] = b'4';
                    let mut reply = parse(wire)?;
                    reply.status = 618;
                    reply.body.clear();
                    return Ok(reply);
                }
                if code.len() != 3
                    || code[0] != b'1'
                    || code == b"101"
                    || !code.iter().all(u8::is_ascii_digit)
                {
                    break;
                }
                offset += line.len();
                for field in lines.by_ref() {
                    offset += field.len();
                    if field == b"\n" || field == b"\r\n" {
                        break;
                    }
                }
            }
        }
        parse(wire)
    }

    // Bound stdout independently of curl's time limit, including when the peer
    // omits Content-Length. Leave room for HTTP headers and rate-limit errors.
    fn exchange(
        root: &Path,
        token: &str,
        deadline: Instant,
        req: &Request<'_>,
    ) -> Result<Option<Response>> {
        let until = deadline.min(Instant::now() + Duration::from_secs(120));
        let curl = command(
            root,
            token,
            req,
            until.saturating_duration_since(Instant::now()),
        )?;
        run_curl(curl, token, deadline, until, req)
    }

    fn run_curl(
        mut curl: Command,
        token: &str,
        deadline: Instant,
        until: Instant,
        req: &Request<'_>,
    ) -> Result<Option<Response>> {
        use rustix::process::{Pid, Signal, kill_process_group};
        let mut child = curl
            .spawn()
            .map_err(|_| "cannot start GitHub asset transport")?;
        let remaining = req.size - req.cursor;
        let limit = remaining + 128 * 1024;
        let stdout = child.stdout.take().expect("piped curl output");
        let input = child.stdin.take();
        let authorization = input.map(|mut pipe| writeln!(pipe, "Authorization: Bearer {token}"));
        let reader = thread::spawn(move || {
            let mut wire = Vec::new();
            stdout.take(limit + 1).read_to_end(&mut wire).map(|_| wire)
        });
        let status = loop {
            if Instant::now() >= until || matches!(authorization, Some(Err(_))) {
                let _ = kill_process_group(Pid::from_child(&child), Signal::KILL);
                let _ = child.kill();
                let _ = child.wait();
                if Instant::now() >= deadline {
                    return Err(DEADLINE.into());
                }
                break None;
            }
            if reader.is_finished() {
                if let Some(status) = child.try_wait()? {
                    break Some(status);
                }
            }
            thread::sleep(Duration::from_millis(1));
        };
        let wire = reader.join().map_err(|_| INTERRUPTED)??;
        let capped = wire.len() as u64 > limit;
        let Ok(mut reply) = parse_asset(wire, req.origin) else {
            if capped {
                return Err("Release asset exceeded requested length".into());
            }
            return Ok(None);
        };
        // Curl may report a partial transfer (18) or a closed output pipe
        // (23) when the bounded reader discards a large public error page.
        if status.and_then(|s| s.code()).is_some_and(|exit| {
            headers_only(
                req.origin == Origin::Public,
                req.origin == Origin::Signed,
                reply.status,
                exit,
                capped,
            )
        }) {
            reply.body.clear();
            return Ok(Some(reply));
        }
        if capped {
            return Err("Release asset exceeded requested length".into());
        }
        // curl reports short reads as nonzero. Retain only a partial body
        // whose status and range will still be checked before advancing.
        if !status.is_some_and(|s| s.success())
            && (!matches!(reply.status, 200 | 206) || reply.body.len() as u64 >= remaining)
        {
            return Ok(None);
        }
        Ok(Some(reply))
    }

    fn request(
        req: &Request<'_>,
        deadline: Instant,
        fetch: &mut impl FnMut(&Request<'_>) -> Result<Option<Response>>,
        sleep: &mut impl FnMut(Duration),
    ) -> Result<Option<Response>> {
        for attempt in 0..8 {
            if Instant::now() >= deadline {
                return Err(DEADLINE.into());
            }
            let Some(reply) = fetch(req)? else {
                return Ok(None);
            };
            let message = if req.origin == Origin::Api {
                &reply.body[..reply.body.len().min(8192)]
            } else {
                &[][..]
            };
            let delay = retry_delay(
                reply.status,
                &reply.headers,
                &String::from_utf8_lossy(message),
                attempt,
            )?;
            let Some(seconds) = delay.filter(|_| attempt < 7) else {
                return Ok(Some(reply));
            };
            let wait = Duration::from_secs(seconds);
            if wait >= deadline.saturating_duration_since(Instant::now()) {
                return Err(format!(
                    "GitHub rate limit requires {seconds}s beyond the remaining Release budget"
                )
                .into());
            }
            eprintln!("GitHub rate limit: waiting {seconds}s before retrying GET");
            sleep(wait);
        }
        unreachable!()
    }

    fn append(data: &mut Vec<u8>, size: u64, reply: Response) -> Result<bool> {
        let cursor = data.len() as u64;
        let expected = (cursor != 0).then(|| format!("bytes {cursor}-{}/{size}", size - 1));
        if !valid_range(
            cursor != 0,
            reply.status,
            reply.headers.get("content-range") == expected.as_ref(),
        ) {
            return Err(format!("Release asset range mismatch (HTTP {})", reply.status).into());
        }
        let remaining = size - cursor;
        if let Some(value) = reply.headers.get("content-length") {
            if !(1..=18).contains(&value.len())
                || !value.bytes().all(|b| b.is_ascii_digit())
                || value.parse::<u64>().ok() != Some(remaining)
            {
                return Err("Release asset Content-Length mismatch".into());
            }
        }
        if reply.body.len() as u64 > remaining {
            return Err("Release asset exceeded requested length".into());
        }
        if data.is_empty() {
            *data = reply.body;
        } else {
            data.extend_from_slice(&reply.body);
        }
        Ok(data.len() as u64 == size)
    }

    fn transfer(
        asset: &Asset,
        deadline: Instant,
        mut fetch: impl FnMut(&Request<'_>) -> Result<Option<Response>>,
        mut sleep: impl FnMut(Duration),
    ) -> Result<Vec<u8>> {
        let mut data = Vec::new();
        let mut signed: Option<String> = None;
        for attempt in 0..5 {
            let mut origin = if signed.is_some() {
                Origin::Signed
            } else {
                Origin::Public
            };
            let mut refresh = String::new();
            let failure = loop {
                let refreshed = !refresh.is_empty();
                let url = match origin {
                    Origin::Public => format!("{}{refresh}", asset.public),
                    Origin::Api => format!("{}{refresh}", asset.api),
                    Origin::Signed => signed.clone().ok_or("missing Release asset redirect")?,
                };
                let req = Request {
                    origin,
                    url: &url,
                    cursor: data.len() as u64,
                    size: asset.size,
                    no_cache: refreshed && origin != Origin::Signed,
                };
                let Some(reply) = request(&req, deadline, &mut fetch, &mut sleep)? else {
                    break INTERRUPTED.to_owned();
                };
                if Instant::now() >= deadline {
                    return Err(DEADLINE.into());
                }
                let status = reply.status;
                match route(
                    status,
                    origin == Origin::Public,
                    origin == Origin::Signed,
                    refreshed,
                ) {
                    Action::Body => {
                        if append(&mut data, asset.size, reply)? {
                            return Ok(data);
                        }
                        break "truncated Release asset".to_owned();
                    }
                    Action::Api => origin = Origin::Api,
                    Action::Redirect => {
                        let location = reply
                            .headers
                            .get("location")
                            .filter(|s| signed_address(s))
                            .ok_or("unexpected GitHub Release download origin")?;
                        signed = Some(location.clone());
                        origin = Origin::Signed;
                    }
                    Action::Refresh => {
                        eprintln!(
                            "Refreshing Release asset {} redirect after HTTP {status}",
                            asset.id
                        );
                        signed = None;
                        refresh = format!("?retry={}", uuid::Uuid::new_v4().simple());
                        origin = Origin::Public;
                    }
                    Action::Retry => break format!("HTTP {status}: Release asset request failed"),
                    Action::Reject => {
                        return Err(format!("HTTP {status}: Release asset request failed").into());
                    }
                }
            };
            let seconds = retry_seconds(attempt);
            if seconds == 0 {
                return Err(failure.into());
            }
            let wait = Duration::from_secs(u64::from(seconds));
            if wait >= deadline.saturating_duration_since(Instant::now()) {
                return Err("remaining Release budget exhausted before asset retry".into());
            }
            eprintln!(
                "Retrying Release asset {} at byte {} in {seconds}s",
                asset.id,
                data.len()
            );
            sleep(wait);
        }
        unreachable!()
    }

    pub(crate) fn download(
        root: &Path,
        repo: &str,
        token: &str,
        deadline: Instant,
        tag: &str,
        asset: &Value,
    ) -> Result<Vec<u8>> {
        let asset = Asset::new(repo, tag, asset)?;
        transfer(
            &asset,
            deadline,
            |req| exchange(root, token, deadline, req),
            thread::sleep,
        )
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use serde_json::json;

        fn fixture() -> Asset {
            Asset::new(
                "owner/repo",
                "tag",
                &json!({"id":7,"size":4,"name":"index.json"}),
            )
            .unwrap()
        }

        fn reply(status: u16, fields: &[(&str, &str)], body: &[u8]) -> Response {
            Response {
                status,
                headers: fields
                    .iter()
                    .map(|&(k, v)| (k.to_owned(), v.to_owned()))
                    .collect(),
                body: body.to_vec(),
            }
        }

        #[test]
        fn expired_signature_is_a_cdn_status_only() -> Result<()> {
            let wire = b"HTTP/2 103\r\n\r\nHTTP/2 618 jwt:expired\r\n\r\n";
            assert_eq!(parse_asset(wire.to_vec(), Origin::Signed)?.status, 618);
            assert!(parse_asset(wire.to_vec(), Origin::Api).is_err());
            assert!(parse_asset(b"HTTP/2 618\r\nX: a\r\n".to_vec(), Origin::Signed).is_err());
            assert!(parse_asset(b"HTTP/2 618\r\nbroken\r\n\r\n".to_vec(), Origin::Signed).is_err());
            let body = b"HTTP/2 200\r\n\r\nHTTP/2 618\r\n\r\n";
            assert_eq!(parse_asset(body.to_vec(), Origin::Signed)?.status, 200);
            Ok(())
        }

        // Exercise curl's real partial-transfer and closed-output-pipe exits.
        fn curl_fixture(req: &Request<'_>, wire: Vec<u8>) -> Result<Option<Response>> {
            use std::io::{BufRead, BufReader, ErrorKind};
            use std::net::TcpListener;
            assert_ne!(req.origin, Origin::Api);
            let listener = TcpListener::bind(("127.0.0.1", 0))?;
            let url = format!("http://{}/fixture", listener.local_addr()?);
            let timeout = Duration::from_secs(5);
            let deadline = Instant::now() + timeout;
            listener.set_nonblocking(true)?;
            let server = thread::spawn(move || -> std::io::Result<()> {
                let mut socket = loop {
                    match listener.accept() {
                        Ok((socket, _)) => break socket,
                        Err(e)
                            if e.kind() == ErrorKind::WouldBlock && Instant::now() < deadline =>
                        {
                            thread::sleep(Duration::from_millis(1));
                        }
                        Err(e) => return Err(e),
                    }
                };
                socket.set_nonblocking(false)?;
                socket.set_read_timeout(Some(timeout))?;
                socket.set_write_timeout(Some(timeout))?;
                for line in BufReader::new(&socket).lines() {
                    let line = line?;
                    if line.is_empty() {
                        break;
                    }
                    assert!(!line.to_ascii_lowercase().starts_with("authorization:"));
                }
                match socket.write_all(&wire) {
                    Err(e)
                        if matches!(
                            e.kind(),
                            ErrorKind::BrokenPipe | ErrorKind::ConnectionReset
                        ) =>
                    {
                        Ok(())
                    }
                    result => result,
                }
            });
            let mut curl = Command::new("curl");
            curl.args([
                "-q",
                "--silent",
                "--noproxy",
                "*",
                "--include",
                "--max-time",
                "5",
                "--url",
                &url,
            ])
            .env_remove("GH_TOKEN")
            .env_remove("GITHUB_TOKEN")
            .process_group(0)
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::null());
            let result = run_curl(curl, "", deadline, deadline, req);
            server.join().unwrap()?;
            result
        }

        #[test]
        fn curl_short_618_refreshes_the_signed_url() -> Result<()> {
            let mut calls = 0;
            let data = transfer(
                &fixture(),
                Instant::now() + Duration::from_secs(10),
                |req| {
                    calls += 1;
                    match (calls, req.origin) {
                    (1, Origin::Public) => Ok(Some(reply(302, &[("location", "https://objects.githubusercontent.com/old")], b""))),
                    (2, Origin::Signed) => curl_fixture(req, b"HTTP/1.1 618 jwt:expired\r\nContent-Length: 100\r\nConnection: close\r\n\r\nshort".to_vec()),
                    (3, Origin::Public) => {
                        assert!(req.no_cache && req.url.contains("?retry="));
                        assert_eq!(req.cursor, 0);
                        Ok(Some(reply(200, &[], b"data")))
                    }
                    _ => panic!("unexpected request after short 618"),
                }
                },
                |_| panic!("expired signature should refresh immediately"),
            )?;
            assert_eq!(data, b"data");
            assert_eq!(calls, 3);
            Ok(())
        }

        #[test]
        fn curl_large_public_error_falls_back_to_api() -> Result<()> {
            for status in [403, 404] {
                let mut calls = 0;
                let data = transfer(
                    &fixture(),
                    Instant::now() + Duration::from_secs(10),
                    |req| {
                        calls += 1;
                        match (calls, req.origin) {
                            (1, Origin::Public) => {
                                let mut wire = format!("HTTP/1.1 {status} denied\r\nContent-Length: 524288\r\nConnection: close\r\n\r\n").into_bytes();
                                wire.resize(wire.len() + 524288, b'x');
                                curl_fixture(req, wire)
                            }
                            (2, Origin::Api) => {
                                assert_eq!(req.cursor, 0);
                                assert!(!req.no_cache);
                                Ok(Some(reply(200, &[], b"data")))
                            }
                            _ => panic!("unexpected request after large public error"),
                        }
                    },
                    |_| panic!("public error should fall back immediately"),
                )?;
                assert_eq!(data, b"data");
                assert_eq!(calls, 2);
            }
            Ok(())
        }

        #[test]
        fn large_success_and_unrelated_failures_are_not_header_only() {
            let req = Request {
                origin: Origin::Public,
                url: "https://github.com/owner/repo/releases/download/tag/index.json",
                cursor: 0,
                size: 4,
                no_cache: false,
            };
            let mut wire =
                b"HTTP/1.1 200 OK\r\nContent-Length: 524288\r\nConnection: close\r\n\r\n".to_vec();
            wire.resize(wire.len() + 524288, b'x');
            let error = curl_fixture(&req, wire).err().expect("oversized asset");
            assert!(error.to_string().contains("exceeded requested length"));
            assert!(!headers_only(true, false, 403, 28, true));
            assert!(!headers_only(false, true, 618, 28, false));
            assert!(!headers_only(false, false, 403, 23, true));
            assert!(!headers_only(false, true, 206, 18, false));
        }

        #[test]
        fn authorization_is_confined_to_the_api_pipe() -> Result<()> {
            let asset = fixture();
            let token = "fixture-secret";
            for (origin, url) in [
                (Origin::Public, asset.public.as_str()),
                (Origin::Api, asset.api.as_str()),
                (Origin::Signed, "https://objects.githubusercontent.com/file"),
            ] {
                let req = Request {
                    origin,
                    url,
                    cursor: 2,
                    size: 4,
                    no_cache: false,
                };
                let cmd = command(Path::new("."), token, &req, Duration::from_secs(250))?;
                let args: Vec<_> = cmd.get_args().map(|s| s.to_str().unwrap()).collect();
                assert_eq!(args[0], "-q");
                assert!(args.contains(&"--include") && !args.contains(&"--location"));
                assert!(args.windows(2).any(|pair| pair == ["--url", url]));
                assert!(
                    args.windows(2)
                        .any(|pair| pair == ["--max-time", "120.000"])
                );
                assert!(args.contains(&"Range: bytes=2-3"));
                assert_eq!(args.contains(&"@-"), origin == Origin::Api);
                assert!(
                    args.iter()
                        .all(|arg| !arg.contains(token) && !arg.contains("Authorization"))
                );
                assert!(command(Path::new("."), token, &req, Duration::ZERO).is_err());
            }
            Ok(())
        }

        #[test]
        fn refresh_and_resume_keep_the_range_without_forwarding_credentials() -> Result<()> {
            let first = "https://objects.githubusercontent.com/expired";
            let next = "https://release-assets.githubusercontent.com/new";
            let mut requests = Vec::new();
            let mut waits = Vec::new();
            let data = transfer(
                &fixture(),
                Instant::now() + Duration::from_secs(20),
                |req| {
                    requests.push((req.origin, req.url.to_owned(), req.cursor, req.no_cache));
                    Ok(Some(match requests.len() {
                        1 => reply(404, &[], b""),
                        2 => reply(302, &[("location", first)], b""),
                        3 => reply(200, &[("content-length", "4")], b"ab"),
                        4 => reply(618, &[], b""),
                        5 => reply(403, &[], b"rate limit"),
                        6 => reply(302, &[("location", next)], b""),
                        7 => reply(
                            206,
                            &[("content-range", "bytes 2-3/4"), ("content-length", "2")],
                            b"cd",
                        ),
                        _ => panic!("unexpected asset request"),
                    }))
                },
                |d| waits.push(d.as_secs()),
            )?;
            assert_eq!(data, b"abcd");
            assert_eq!(waits, [1]);
            use Origin::{Api, Public, Signed};
            assert_eq!(
                requests.iter().map(|r| r.0).collect::<Vec<_>>(),
                [Public, Api, Signed, Signed, Public, Api, Signed]
            );
            assert_eq!(requests[3].1, first);
            assert_eq!(requests[6].1, next);
            assert!(requests[..3].iter().all(|r| r.2 == 0));
            assert!(requests[3..].iter().all(|r| r.2 == 2));
            assert!(requests[4].3 && requests[5].3 && !requests[6].3);
            let nonce = requests[4].1.split_once("?retry=").unwrap().1;
            assert_eq!(nonce.len(), 32);
            assert!(requests[5].1.ends_with(nonce));
            Ok(())
        }

        #[test]
        fn bad_ranges_and_lengths_do_not_advance() {
            for response in [
                reply(200, &[], b"abcd"),
                reply(206, &[], b"cd"),
                reply(206, &[("content-range", "bytes 1-3/4")], b"cd"),
                reply(
                    206,
                    &[("content-range", "bytes 2-3/4"), ("content-length", "3")],
                    b"cd",
                ),
                reply(206, &[("content-range", "bytes 2-3/4")], b"cde"),
            ] {
                let mut data = b"ab".to_vec();
                assert!(append(&mut data, 4, response).is_err());
                assert_eq!(data, b"ab");
            }
            assert!(
                append(
                    &mut Vec::new(),
                    4,
                    reply(200, &[("content-range", "bytes 0-3/4")], b"abcd")
                )
                .is_err()
            );
        }

        #[test]
        fn separates_rate_limits_from_transport_retries() {
            for (status, expected) in [(429, vec![1; 7]), (503, vec![1, 2, 4, 8]), (400, vec![])] {
                let mut calls = 0;
                let mut waits = Vec::new();
                let result = transfer(
                    &fixture(),
                    Instant::now() + Duration::from_secs(20),
                    |_| {
                        calls += 1;
                        Ok(Some(reply(status, &[("retry-after", "1")], b"")))
                    },
                    |d| waits.push(d.as_secs()),
                );
                assert!(result.is_err());
                assert_eq!(waits, expected);
                assert_eq!(calls, waits.len() + 1);
            }
            let error = transfer(
                &fixture(),
                Instant::now() + Duration::from_secs(10),
                |_| Ok(Some(reply(429, &[], b""))),
                |_| panic!("rate delay exceeds budget"),
            )
            .unwrap_err();
            assert!(
                error
                    .to_string()
                    .contains("beyond the remaining Release budget")
            );
        }

        #[test]
        fn only_https_cdn_hosts() {
            assert!(signed_address(
                "https://release-assets.githubusercontent.com/a?sig=abc%3D"
            ));
            assert!(signed_address(
                "https://objects.githubusercontent.com:443/file"
            ));
            for url in [
                "http://x.githubusercontent.com/a",
                "https://githubusercontent.com/a",
                "https://x.githubusercontent.com.example.org/a",
                "https://bad@x.githubusercontent.com/a",
                "https://x.githubusercontent.com:444/a",
                "https://evil.invalid\\x.githubusercontent.com/a",
                "https://evil.invalid/.githubusercontent.com/a",
                "https://x.githubusercontent.com/\r\nheader",
            ] {
                assert!(!signed_address(url), "{url}");
            }
        }

        #[test]
        fn rejects_invalid_identity_before_transport() {
            for size in [
                json!(0),
                json!(-1),
                json!(true),
                json!("2"),
                json!(LIMIT + 1),
            ] {
                assert!(
                    Asset::new(
                        "a/b",
                        "tag",
                        &json!({"id":1,"size":size,"name":"index.json"})
                    )
                    .is_err()
                );
            }
            let row = json!({"id":1,"size":1,"name":"index.json"});
            assert!(Asset::new("a/../b", "tag", &row).is_err());
            assert!(Asset::new("a/b", "../tag", &row).is_err());
        }
    }
}
