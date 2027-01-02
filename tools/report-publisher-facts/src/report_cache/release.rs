//! Stream the physical Release asset. The module cache is optional, but
//! failure of the authenticated Release is terminal for this final lane.
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

// The worker reads index.json in whole blocks. Shards and range probes
// resume at the last streamed byte, even after a connection reset.
#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (worker && !header && name@ == "index.json".spec_bytes()),
))]
fn index_blocks(worker: bool, header: bool, name: &[u8]) -> bool {
    worker && !header && crate::publication_policy::equal_bytes(name, "index.json".as_bytes())
}

enum FailedGet {
    Resume,
    Route,
    Stop,
}

// On the last quota attempt an unauthenticated 403 is a rejected compiler
// location. A delay outside the budget never authorizes another request.
#[cfg_attr(verus_keep_ghost, verus_spec(next => ensures
    (next is Resume) == (interrupted && !quota && !expired),
    (next is Route) == (!interrupted && !expired && status.is_some()
        && (!quota || (compiler && !authenticated && status == Some(403u16)))),
))]
fn failed_get(
    status: Option<u16>,
    interrupted: bool,
    quota: bool,
    expired: bool,
    compiler: bool,
    authenticated: bool,
) -> FailedGet {
    if expired {
        FailedGet::Stop
    } else if interrupted && !quota {
        FailedGet::Resume
    } else if !interrupted
        && status.is_some()
        && (!quota || (compiler && !authenticated && matches!(status, Some(403))))
    {
        FailedGet::Route
    } else {
        FailedGet::Stop
    }
}

// Only a complete local write may commit this cursor for a later Range.
#[cfg_attr(verus_keep_ghost, verus_spec(next =>
    ensures
        (next is Some) == (cursor + bytes <= size),
        next is Some ==> next.unwrap() == cursor + bytes,
))]
fn advance(cursor: u64, bytes: u64, size: u64) -> Option<u64> {
    if cursor <= size && bytes <= size - cursor {
        Some(cursor + bytes)
    } else {
        None
    }
}

// Even when the whole file has exactly 75 bytes the FNAME probe must
// be an explicit range. A short file is never a checkpoint.
#[cfg_attr(verus_keep_ghost, verus_spec(end => ensures
    (end is Some) == (size > 0 && (!header || size >= 75)),
    end is Some ==> 0 < end.unwrap() <= size,
    end is Some ==> end.unwrap() == (if header { 75u64 } else { size }),
))]
fn limit(size: u64, header: bool) -> Option<u64> {
    if size == 0 || (header && size < 75) {
        None
    } else if header {
        Some(75)
    } else {
        Some(size)
    }
}

// The first tar member is the only input to compiler checkpoint discovery.
// Bound compressed reads independently of the decoder's manifest limit.
#[cfg_attr(verus_keep_ghost, verus_spec(end => ensures
    end.is_some() <==> start < size && start < 134217728 && width > 0,
    end.is_some() ==> start < end.unwrap() <= size && end.unwrap() <= 134217728
        && end.unwrap() <= start as int + width as int,
    end.is_some() ==> end.unwrap() == size || end.unwrap() == 134217728
        || end.unwrap() == start as int + width as int,
))]
fn range_end(start: u64, width: u64, size: u64) -> Option<u64> {
    let cap = if size < 134217728 { size } else { 134217728 };
    if start >= cap || width == 0 {
        return None;
    }
    Some(if width < cap - start {
        start + width
    } else {
        cap
    })
}

#[cfg(not(verus_keep_ghost))]
use super::transport::{write_verified, Failure, Result};
#[cfg(not(verus_keep_ghost))]
use crate::asset_policy::{retry_seconds, route, segment, signed_address, valid_range, Action};
#[cfg(not(verus_keep_ghost))]
use sha2::{Digest, Sha256};
#[cfg(not(verus_keep_ghost))]
use std::{
    fs::File,
    io::{Read, Write},
    sync::atomic::{AtomicU64, Ordering::Relaxed},
    time::{Duration, Instant},
};
#[cfg(not(verus_keep_ghost))]
use ureq::{http::Response, Body};

#[cfg(all(test, not(verus_keep_ghost)))]
const REPO: &str = "the-omega-institute/trureturing";
#[cfg(not(verus_keep_ghost))]
const DEADLINE: &str = "Release operation deadline exhausted";

// One protected compiler reader spans all the polls. Count logical GETs before
// the HTTP quota loop, and only the bytes delivered to the asset consumer.
#[cfg(not(verus_keep_ghost))]
#[derive(Default)]
pub(super) struct CompilerTransport {
    redirects: std::sync::Mutex<std::collections::HashMap<u64, String>>,
    counts: std::sync::Arc<Counts>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Default)]
struct Counts {
    scoped: bool,
    api_get: AtomicU64,
    asset_bytes_read: AtomicU64,
    asset_payload_get: AtomicU64,
    asset_redirect_get: AtomicU64,
}

#[cfg(not(verus_keep_ghost))]
impl CompilerTransport {
    pub(super) fn scoped() -> Self {
        let counts = Counts::new(true);
        Self {
            counts: std::sync::Arc::new(counts),
            ..Self::default()
        }
    }

    pub(super) fn is_scoped(&self) -> bool {
        self.counts.scoped
    }

    pub(super) fn api_get(&self) {
        self.counts.api_get.fetch_add(1, Relaxed);
    }

    // Each Remote keeps its own signed URLs. The worker emits a single
    // transport summary after the last progress line, including on failure.
    pub(super) fn sibling(&self) -> Self {
        Self {
            redirects: Default::default(),
            counts: self.counts.clone(),
        }
    }

    #[cfg(test)]
    pub(super) fn summary(&self) -> Option<String> {
        self.counts.summary()
    }
}

#[cfg(not(verus_keep_ghost))]
impl Counts {
    fn new(scoped: bool) -> Self {
        Self {
            scoped,
            api_get: AtomicU64::new(0),
            asset_bytes_read: AtomicU64::new(0),
            asset_payload_get: AtomicU64::new(0),
            asset_redirect_get: AtomicU64::new(0),
        }
    }

    fn summary(&self) -> Option<String> {
        // The scoped launcher promises a single JSON receipt on stdout.
        if self.scoped {
            return None;
        }
        let fields: Vec<_> = [
            ("api_get", &self.api_get),
            ("asset_bytes_read", &self.asset_bytes_read),
            ("asset_payload_get", &self.asset_payload_get),
            ("asset_redirect_get", &self.asset_redirect_get),
        ]
        .into_iter()
        .filter_map(|(name, count)| {
            let count = count.load(Relaxed);
            (count != 0).then(|| format!("\"{name}\": {count}"))
        })
        .collect();
        (!fields.is_empty()).then(|| format!("Report Release transport {{{}}}", fields.join(", ")))
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for Counts {
    fn drop(&mut self) {
        if let Some(line) = self.summary() {
            // Diagnostics cannot replace the result of the protected read.
            let _ = writeln!(std::io::stdout().lock(), "{line}");
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) struct Asset<'a> {
    pub repo: &'a str,
    pub(super) compiler: Option<&'a CompilerTransport>,
    pub id: u64,
    pub version: &'a str,
    pub name: &'a str,
    pub size: u64,
    pub sha: &'a str,
}

#[cfg(not(verus_keep_ghost))]
pub(super) struct Request<'a> {
    pub(super) url: &'a str,
    pub(super) api: bool,
    pub(super) range: Option<String>,
    pub(super) refresh: bool,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Copy)]
enum Part {
    Whole,
    Header,
    CompilerRange { start: u64, end: u64 },
}

#[cfg(not(verus_keep_ghost))]
impl Part {
    fn bounds(self, size: u64) -> Result<(u64, u64)> {
        if let Self::CompilerRange { start, end } = self {
            return Ok((start, end));
        }
        limit(size, matches!(self, Self::Header))
            .map(|end| (0, end))
            .ok_or_else(|| Failure::invalid("invalid Release asset length"))
    }
}

#[cfg(not(verus_keep_ghost))]
struct Ranges<F> {
    next: F,
    pending: std::io::Cursor<Vec<u8>>,
    failure: Option<Failure>,
}

#[cfg(not(verus_keep_ghost))]
impl<F: FnMut() -> Result<Option<Vec<u8>>>> Read for Ranges<F> {
    fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
        let count = self.pending.read(buf)?;
        if count > 0 || buf.is_empty() {
            return Ok(count);
        }
        match (self.next)() {
            Ok(None) => Ok(0),
            Ok(Some(bytes)) => {
                self.pending = std::io::Cursor::new(bytes);
                self.pending.read(buf)
            }
            Err(error) => {
                // Preserve the exact transport error across the compression layer.
                self.failure = Some(error.clone());
                Err(std::io::Error::other(error))
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
impl Asset<'_> {
    fn with_redirect<T>(&self, read: impl FnOnce(&mut Option<String>) -> Result<T>) -> Result<T> {
        self.validate()?;
        let Some(compiler) = self.compiler else {
            return read(&mut None);
        };
        // The four concurrent manifest readers must never hold the lock over I/O.
        let table = || {
            compiler
                .redirects
                .lock()
                .map_err(|_| Failure::invalid("compiler redirect cache unavailable"))
        };
        let mut signed = table()?.remove(&self.id);
        let result = read(&mut signed);
        // An interrupted download can resume at this location on the next poll.
        if let Some(url) = signed {
            table()?.insert(self.id, url);
        }
        result
    }

    pub(super) fn transfer(
        &self,
        dest: &File,
        deadline: Instant,
        send: impl FnMut(Request<'_>) -> Result<Response<Body>>,
        wait: impl FnMut(Duration),
    ) -> Result<()> {
        self.with_redirect(|signed| {
            write_verified(dest, |file| {
                self.download(file, Part::Whole, deadline, send, wait, signed)
            })
        })
    }

    pub(super) fn header(
        &self,
        deadline: Instant,
        send: impl FnMut(Request<'_>) -> Result<Response<Body>>,
        wait: impl FnMut(Duration),
    ) -> Result<[u8; 75]> {
        self.validate()?;
        let mut bytes = [0; 75];
        self.download(
            &mut bytes.as_mut_slice(),
            Part::Header,
            deadline,
            send,
            wait,
            &mut None,
        )?;
        Ok(bytes)
    }

    pub(super) fn origin(
        &self,
        deadline: Instant,
        mut send: impl FnMut(Request<'_>) -> Result<Response<Body>>,
        mut wait: impl FnMut(Duration),
    ) -> Result<serde_json::Value> {
        self.with_redirect(|signed| {
            let mut start = 0;
            let mut width = 32 * 1024;
            let mut input = Ranges {
                next: || {
                    let Some(end) = range_end(start, width, self.size) else {
                        return Ok(None);
                    };
                    let mut bytes = Vec::with_capacity((end - start) as usize);
                    self.download(
                        &mut bytes,
                        Part::CompilerRange { start, end },
                        deadline,
                        &mut send,
                        &mut wait,
                        signed,
                    )?;
                    start = end;
                    width = (width * 2).min(1024 * 1024);
                    Ok(Some(bytes))
                },
                pending: std::io::Cursor::default(),
                failure: None,
            };
            let decoded = crate::compiler_receipts::runtime::origin(&mut input);
            if let Some(error) = input.failure {
                return Err(error);
            }
            decoded.map_err(|_| Failure::corrupt("invalid physical compiler member manifest"))
        })
    }

    // The source-only compiler reader uses the public endpoint for both
    // old gzip names and assembly manifests, with an authenticated fallback.
    pub(super) fn compiler_header(
        &self,
        deadline: Instant,
        send: impl FnMut(Request<'_>) -> Result<Response<Body>>,
        wait: impl FnMut(Duration),
    ) -> Result<[u8; 75]> {
        self.with_redirect(|signed| {
            let end = limit(self.size, true)
                .ok_or_else(|| Failure::invalid("invalid Release asset length"))?;
            let mut bytes = [0; 75];
            self.download(
                &mut bytes.as_mut_slice(),
                Part::CompilerRange { start: 0, end },
                deadline,
                send,
                wait,
                signed,
            )?;
            Ok(bytes)
        })
    }

    fn validate(&self) -> Result<()> {
        let repo = self.repo;
        if !repo
            .split_once('/')
            .is_some_and(|(org, name)| segment(org) && segment(name))
            || self.id == 0
            || self.size == 0
            || !segment(self.version)
            || !segment(self.name)
            || !crate::policy::report_digest(self.sha.as_bytes())
        {
            return Err(Failure::invalid("invalid Release asset identity"));
        }
        Ok(())
    }

    fn download(
        &self,
        file: &mut impl Write,
        part: Part,
        deadline: Instant,
        mut send: impl FnMut(Request<'_>) -> Result<Response<Body>>,
        mut wait: impl FnMut(Duration),
        signed: &mut Option<String>,
    ) -> Result<()> {
        let repo = self.repo;
        let (mut cursor, end) = part.bounds(self.size)?;
        let public = format!(
            "https://github.com/{repo}/releases/download/{}/{}",
            self.version, self.name
        );
        let api = format!(
            "https://api.github.com/repos/{repo}/releases/assets/{}",
            self.id
        );
        let mut hash = Sha256::new();
        for attempt in 0..5 {
            let mut fallback = false;
            let mut refresh = String::new();
            let failed = loop {
                if Instant::now() >= deadline {
                    return Err(Failure::unavailable(DEADLINE));
                }
                let cdn = signed.is_some();
                // Report header probes require the catalog id. Compiler
                // checkpoints use the source reader's public-first request.
                let use_api = matches!(part, Part::Header) || fallback;
                let endpoint = if use_api { &api } else { &public };
                // The Report publisher refreshes every unsigned redirect
                // request. Never rewrite the CDN's signed query.
                let url = signed.clone().unwrap_or_else(|| {
                    // #837 starts with a plain URL and adds ?retry only
                    // after a signed location has expired.
                    if self.compiler.is_some_and(CompilerTransport::is_scoped) {
                        return format!("{endpoint}{refresh}");
                    }
                    let separator = if refresh.is_empty() { '?' } else { '&' };
                    let nonce = std::time::SystemTime::now()
                        .duration_since(std::time::UNIX_EPOCH)
                        .unwrap_or_default()
                        .as_nanos();
                    format!("{endpoint}{refresh}{separator}report_refresh={nonce}")
                });
                if let Some(compiler) = self.compiler {
                    if cdn {
                        compiler.counts.asset_payload_get.fetch_add(1, Relaxed);
                    } else {
                        compiler.counts.asset_redirect_get.fetch_add(1, Relaxed);
                    }
                }
                let reply = send(Request {
                    url: &url,
                    api: !cdn && use_api,
                    range: (!matches!(part, Part::Whole) || cursor != 0)
                        .then(|| format!("bytes={cursor}-{}", end - 1)),
                    refresh: !cdn && !refresh.is_empty(),
                });
                let status = match &reply {
                    Ok(response) => response.status().as_u16(),
                    Err(f) => match failed_get(
                        f.status,
                        f.interrupted,
                        f.inventory_wait.is_some(),
                        f.quota_deadline,
                        self.compiler.is_some(),
                        !cdn && use_api,
                    ) {
                        FailedGet::Resume => break f.clone(),
                        FailedGet::Route => f.status.ok_or_else(|| f.clone())?,
                        FailedGet::Stop => return Err(f.clone()),
                    },
                };
                match route(status, !cdn && !use_api, cdn, !refresh.is_empty()) {
                    Action::Body => {
                        let result =
                            self.append(reply?, &mut cursor, &mut hash, file, deadline, part);
                        if let Err(f) = result {
                            if f.interrupted && cursor < end {
                                break f;
                            }
                            return Err(f);
                        }
                        if matches!(part, Part::Whole)
                            && format!("{:x}", hash.finalize()) != self.sha
                        {
                            return Err(Failure::corrupt(
                                "Release asset readback differs from metadata",
                            ));
                        }
                        file.flush()?;
                        return Ok(());
                    }
                    Action::Api => fallback = true,
                    Action::Redirect => {
                        let response = reply?;
                        *signed = Some(
                            response
                                .headers()
                                .get("location")
                                .and_then(|v| v.to_str().ok())
                                .filter(|v| signed_address(v))
                                .ok_or_else(|| {
                                    Failure::invalid("unexpected GitHub Release download origin")
                                })?
                                .to_owned(),
                        );
                    }
                    Action::Refresh => {
                        *signed = None;
                        fallback = false;
                        if self.compiler.is_some() {
                            eprintln!(
                                "Refreshing Release asset {} redirect after HTTP {status}",
                                self.id
                            );
                        }
                        refresh = format!("?retry={:032x}", fastrand::u128(..));
                    }
                    Action::Retry => break Failure::http(status),
                    Action::Reject => {
                        // A second denial ends this read and evicts the renewed URL.
                        if cdn && matches!(route(status, false, true, false), Action::Refresh) {
                            *signed = None;
                        }
                        return Err(Failure::http(status));
                    }
                }
            };
            let seconds = retry_seconds(attempt);
            if seconds == 0 {
                return Err(failed);
            }
            let delay = Duration::from_secs(u64::from(seconds));
            if delay >= deadline.saturating_duration_since(Instant::now()) {
                return Err(Failure::unavailable(DEADLINE));
            }
            eprintln!(
                "Retrying Release asset {} at byte {cursor} in {seconds}s",
                self.id
            );
            wait(delay);
        }
        unreachable!("retry_seconds forbids a sixth request")
    }

    fn append(
        &self,
        reply: Response<Body>,
        cursor: &mut u64,
        hash: &mut Sha256,
        out: &mut impl Write,
        deadline: Instant,
        part: Part,
    ) -> Result<()> {
        let (_, end) = part.bounds(self.size)?;
        let header = matches!(part, Part::Header);
        let ranged = !matches!(part, Part::Whole) || *cursor != 0;
        let range = ranged.then(|| format!("bytes {}-{}/{}", *cursor, end - 1, self.size));
        let headers = reply.headers();
        let matches = match (range, headers.get("content-range")) {
            (None, None) => true,
            (Some(expected), Some(actual)) => expected.as_bytes() == actual.as_bytes(),
            _ => false,
        };
        if !valid_range(ranged, reply.status().as_u16(), matches) {
            return Err(Failure::invalid("Release asset range mismatch"));
        }
        if let Some(length) = headers.get("content-length") {
            let s = length.as_bytes();
            if !(1..=18).contains(&s.len())
                || !s.iter().all(u8::is_ascii_digit)
                || length.to_str().ok().and_then(|s| s.parse::<u64>().ok()) != Some(end - *cursor)
            {
                return Err(Failure::invalid("Release asset Content-Length mismatch"));
            }
        }
        let chunked = super::transport::chunked(headers);
        let worker = reply
            .extensions()
            .get::<super::transport::WorkerRead>()
            .is_some();
        let blocks = self.compiler.is_some() || index_blocks(worker, header, self.name.as_bytes());
        let check_end = self.compiler.is_some()
            || (worker && !header)
            || matches!(part, Part::CompilerRange { .. });
        let mut reader = reply.into_body().into_reader();
        // Commit only complete Remote blocks. An interrupted block leaves
        // both the hash and the next Range at its starting offset.
        let mut buf = vec![
            0;
            if blocks {
                (end - *cursor).min(1024 * 1024) as usize
            } else {
                64 * 1024
            }
        ];
        let mut read = |dst: &mut [u8]| {
            if Instant::now() >= deadline {
                return Err(Failure::unavailable(DEADLINE));
            }
            match reader.read(dst).map_err(ureq::Error::from) {
                Ok(n) => Ok(n),
                Err(ureq::Error::Io(e)) if e.kind() == std::io::ErrorKind::UnexpectedEof => {
                    if chunked {
                        Err(Failure::truncated(true))
                    } else {
                        Ok(0)
                    }
                }
                Err(ureq::Error::Protocol(_) | ureq::Error::BodyStalled) => {
                    Err(Failure::truncated(chunked))
                }
                Err(ureq::Error::Io(e)) if e.kind() == std::io::ErrorKind::Interrupted => {
                    Err(Failure::invalid("Release read interrupted"))
                }
                Err(_) => Err(Failure::interrupted()),
            }
        };
        loop {
            let want = if blocks {
                (end - *cursor).min(buf.len() as u64) as usize
            } else {
                buf.len()
            };
            let mut n = 0;
            while n < want {
                let count = read(&mut buf[n..want])?;
                if count == 0 {
                    break;
                }
                n += count;
                if !blocks {
                    // Worker shards and probes resume at each read.
                    break;
                }
            }
            if n == 0 {
                return if *cursor == end {
                    Ok(())
                } else {
                    Err(Failure::truncated(false))
                };
            }
            let next = advance(*cursor, n as u64, end)
                .ok_or_else(|| Failure::invalid("Release asset exceeded requested length"))?;
            // A missing chunk terminator must leave a valid retry range.
            if check_end && next == end && read(&mut [0])? != 0 {
                return Err(Failure::invalid("Release asset exceeded requested length"));
            }
            if let Some(compiler) = self.compiler {
                compiler
                    .counts
                    .asset_bytes_read
                    .fetch_add(n as u64, Relaxed);
            }
            // A partial local write can advance the file without advancing
            // the digest or request cursor. Only the input is resumable.
            out.write_all(&buf[..n])
                .map_err(|_| Failure::unavailable("Release staging write failed"))?;
            if matches!(part, Part::Whole) {
                hash.update(&buf[..n]);
            }
            *cursor = next;
            if check_end && next == end {
                return Ok(());
            }
            if blocks && n < want {
                return Err(Failure::truncated(false));
            }
        }
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;
    use std::fs;
    #[test]
    fn checked_cursor_rejects_overflow_and_overrun() {
        assert_eq!(advance(0, 4, 4), Some(4));
        assert_eq!(advance(4, 1, 4), None);
        assert_eq!(advance(5, 0, 4), None);
        assert_eq!(advance(u64::MAX, 1, u64::MAX), None);
    }

    fn asset(sha: &str) -> Asset<'_> {
        Asset {
            repo: REPO,
            compiler: None,
            id: 123,
            version: "lean-modules-older-report",
            name: "old.tar.gz-report",
            size: 6,
            sha,
        }
    }

    fn bytes(code: u16, data: &'static str) -> Response<Body> {
        Response::builder()
            .status(code)
            .body(Body::builder().data(data))
            .unwrap()
    }

    #[test]
    fn scoped_compilers_use_plain_release_urls_until_a_signed_redirect_expires() {
        let compiler = CompilerTransport::scoped();
        let digest = format!("{:x}", Sha256::digest(b"123456"));
        let current = Asset {
            compiler: Some(&compiler),
            ..asset(&digest)
        };
        let dest = tempfile::tempfile().unwrap();
        let mut count = 0;
        current
            .transfer(
                &dest,
                Instant::now() + Duration::from_secs(300),
                |request| {
                    count += 1;
                    if count == 1 {
                        assert!(!request.api);
                        assert!(!request.url.contains('?'));
                        Ok(bytes(403, "denied"))
                    } else {
                        assert!(request.api);
                        assert!(!request.url.contains('?'));
                        Ok(bytes(200, "123456"))
                    }
                },
                |_| panic!("unexpected retry"),
            )
            .unwrap();
        assert_eq!(count, 2);
        assert!(compiler.summary().is_none());
    }

    #[test]
    fn split_reads_reuse_signed_urls_by_asset_id_and_refresh_only_once() {
        let compiler = CompilerTransport::default();
        let digest = format!("{:x}", Sha256::digest(b"123456"));
        let deadline = Instant::now() + Duration::from_secs(300);
        let first = "https://release-assets.githubusercontent.com/first";
        let next = "https://release-assets.githubusercontent.com/fresh";
        let other = "https://release-assets.githubusercontent.com/other";
        let mut requests = Vec::new();
        let mut read = |id, expected: &[(&str, u16, &str)]| {
            let mut script = expected.iter();
            let current = Asset {
                compiler: Some(&compiler),
                id,
                name: "split-a.json",
                ..asset(&digest)
            };
            let dest = tempfile::tempfile().unwrap();
            let outcome = current.transfer(
                &dest,
                deadline,
                |req| {
                    let &(endpoint, code, location) = script.next().expect("unexpected GET");
                    assert!(!req.api);
                    assert!(req.range.is_none());
                    match endpoint {
                        "public" | "refresh" => {
                            assert!(req.url.starts_with("https://github.com/"));
                            assert_eq!(req.refresh, endpoint == "refresh");
                        }
                        signed => {
                            assert_eq!(req.url, signed);
                            assert!(!req.refresh);
                        }
                    }
                    requests.push((id, code));
                    if code == 302 {
                        Ok(Response::builder()
                            .status(code)
                            .header("location", location)
                            .body(Body::builder().data(""))
                            .unwrap())
                    } else {
                        Ok(bytes(code, "123456"))
                    }
                },
                |_| panic!("unexpected retry"),
            );
            assert!(script.next().is_none());
            outcome
        };
        read(10, &[("public", 302, first), (first, 200, "")]).unwrap();
        read(11, &[("public", 302, other), (other, 200, "")]).unwrap();
        read(10, &[(first, 200, "")]).unwrap();
        read(
            10,
            &[(first, 618, ""), ("refresh", 302, next), (next, 200, "")],
        )
        .unwrap();
        assert_eq!(
            read(
                10,
                &[(next, 403, ""), ("refresh", 302, first), (first, 404, "")]
            )
            .unwrap_err()
            .status,
            Some(404)
        );
        read(10, &[("public", 302, next), (next, 200, "")]).unwrap();
        read(11, &[(other, 200, "")]).unwrap();
        assert_eq!(requests.len(), 14);
    }

    #[test]
    fn compiler_ranges_keep_the_signed_location_after_transient_asset_failure() {
        let compiler = CompilerTransport::default();
        let sha = "f".repeat(64);
        let cdn = "https://release-assets.githubusercontent.com/compiler";
        let deadline = Instant::now() + Duration::from_secs(300);
        for manifest in [true, false] {
            let current = Asset {
                id: if manifest { 1 } else { 2 },
                compiler: Some(&compiler),
                name: if manifest {
                    "compiler-shard-test.tar.gz"
                } else {
                    "legacy.tar.gz"
                },
                size: 128,
                ..asset(&sha)
            };
            let mut calls = 0;
            let mut delays = Vec::new();
            for poll in 0..2 {
                let send = |req: Request<'_>| {
                    calls += 1;
                    assert!(!req.api);
                    assert_eq!(
                        req.range.as_deref(),
                        Some(if manifest {
                            "bytes=0-127"
                        } else {
                            "bytes=0-74"
                        })
                    );
                    if calls == 1 {
                        assert!(req.url.starts_with("https://github.com/"));
                        return Ok(Response::builder()
                            .status(302)
                            .header("location", cdn)
                            .body(Body::builder().data(""))
                            .unwrap());
                    }
                    assert_eq!(req.url, cdn);
                    Err(Failure::http(if poll == 0 { 503 } else { 408 }))
                };
                let wait = |delay: Duration| delays.push(delay.as_secs());
                let failure = if manifest {
                    current.origin(deadline, send, wait).unwrap_err()
                } else {
                    current.compiler_header(deadline, send, wait).unwrap_err()
                };
                assert_eq!(failure.status, Some(if poll == 0 { 503 } else { 408 }));
            }
            assert_eq!(calls, 7);
            assert_eq!(delays, [1, 2, 4, 8]);
        }
    }

    #[test]
    fn compiler_manifest_is_ranged_and_stops_before_the_rest_of_the_shard() {
        use flate2::{write::GzEncoder, Compression};
        use serde_json::json;
        let manifest = json!({
            "B": {"data": "x".repeat(46000)},
            "A": {"compiler_assembly": {"group": "G", "origins": {}}}
        })
        .to_string();
        let mut archive = tar::Builder::new(GzEncoder::new(Vec::new(), Compression::none()));
        let mut header = tar::Header::new_gnu();
        header.set_size(manifest.len() as u64);
        archive
            .append_data(&mut header, "shard-members.json", manifest.as_bytes())
            .unwrap();
        let mut data = archive.into_inner().unwrap().finish().unwrap();
        assert!((32768..98304).contains(&data.len()));
        data.resize(200000, 0);
        let sha = "a".repeat(64);
        let a = Asset {
            size: data.len() as u64,
            ..asset(&sha)
        };
        let mut calls = 0;
        let cdn = "https://release-assets.githubusercontent.com/manifest";
        let found = a
            .origin(
                Instant::now() + Duration::from_secs(60),
                |request| {
                    calls += 1;
                    assert!(!request.api);
                    if calls == 1 {
                        assert!(request.url.starts_with("https://github.com/"));
                        assert_eq!(request.range.as_deref(), Some("bytes=0-32767"));
                        return Ok(Response::builder()
                            .status(302)
                            .header("location", cdn)
                            .body(Body::builder().data(""))
                            .unwrap());
                    }
                    assert_eq!(request.url, cdn);
                    let (start, end) = match calls {
                        2 => (0, 32768),
                        3 => (32768, 98304),
                        _ => panic!("unnecessary range"),
                    };
                    assert_eq!(request.range, Some(format!("bytes={start}-{}", end - 1)));
                    Ok(Response::builder()
                        .status(206)
                        .header(
                            "content-range",
                            format!("bytes {start}-{}/{}", end - 1, data.len()),
                        )
                        .body(Body::builder().data(data[start..end].to_vec()))
                        .unwrap())
                },
                |_| panic!("unexpected retry"),
            )
            .unwrap();
        assert_eq!(calls, 3);
        assert_eq!(
            found,
            json!({"members":["A","B"], "group":"G", "origins":{}})
        );
    }

    #[test]
    fn physical_reads_preserve_http_failure_and_reject_invalid_ranges() {
        let sha = "b".repeat(64);
        let a = asset(&sha);
        let deadline = Instant::now() + Duration::from_secs(60);
        let mut delays = Vec::new();
        let failure = a
            .origin(
                deadline,
                |req| {
                    assert_eq!(req.range.as_deref(), Some("bytes=0-5"));
                    Err(Failure::http(503))
                },
                |delay| delays.push(delay.as_secs()),
            )
            .unwrap_err();
        assert_eq!(delays, [1, 2, 4, 8]);
        assert_eq!(failure.status, Some(503));
        let failure = a
            .origin(
                deadline,
                |_| Ok(bytes(200, "123456")),
                |_| panic!("unexpected retry"),
            )
            .unwrap_err();
        assert_eq!(failure.to_string(), "Release asset range mismatch");
        assert_eq!(range_end(134217727, 1024, u64::MAX), Some(134217728));
        assert_eq!(range_end(134217728, 1024, u64::MAX), None);
        assert_eq!(range_end(5, u64::MAX, 6), Some(6));
    }

    #[test]
    fn legacy_compiler_headers_use_public_ranges_before_the_api() {
        let sha = "d".repeat(64);
        let a = Asset {
            size: 90,
            ..asset(&sha)
        };
        let mut calls = Vec::new();
        let bytes = a
            .compiler_header(
                Instant::now() + Duration::from_secs(60),
                |request| {
                    calls.push(request.api);
                    assert_eq!(request.range.as_deref(), Some("bytes=0-74"));
                    if !request.api {
                        return Err(Failure::http(404));
                    }
                    Ok(Response::builder()
                        .status(206)
                        .header("content-range", "bytes 0-74/90")
                        .body(Body::builder().data(vec![7u8; 75]))
                        .unwrap())
                },
                |_| panic!("unexpected retry"),
            )
            .unwrap();
        assert_eq!(calls, [false, true]);
        assert_eq!(bytes, [7; 75]);
    }

    #[test]
    fn probes_bind_the_catalog_id_on_initial_read_and_after_expiry() {
        let sha = "a".repeat(64);
        let a = Asset {
            size: 99,
            ..asset(&sha)
        };
        let mut calls = 0;
        let cdn = "https://release-assets.githubusercontent.com/selected";
        let bytes = a
            .header(
                Instant::now() + Duration::from_secs(20),
                |req| {
                    calls += 1;
                    assert_eq!(req.range.as_deref(), Some("bytes=0-74"));
                    if matches!(calls, 1 | 3) {
                        assert!(req.api);
                        assert_eq!(
                            req.url.split('?').next().unwrap(),
                            format!("https://api.github.com/repos/{REPO}/releases/assets/123")
                        );
                        assert_eq!(req.refresh, calls == 3);
                        return Ok(Response::builder()
                            .status(302)
                            .header("location", cdn)
                            .body(Body::builder().data(""))
                            .unwrap());
                    }
                    assert!(!req.api && !req.refresh);
                    assert_eq!(req.url, cdn);
                    match calls {
                        2 => Err(Failure::http(618)),
                        4 => Ok(Response::builder()
                            .status(206)
                            .header("content-range", "bytes 0-74/99")
                            .body(Body::builder().data(vec![7u8; 75]))
                            .unwrap()),
                        _ => panic!("unexpected GET"),
                    }
                },
                |_| panic!("unexpected retry"),
            )
            .unwrap();
        assert_eq!(bytes, [7; 75]);
        assert_eq!(calls, 4);
        let removed = a
            .header(
                Instant::now() + Duration::from_secs(20),
                |req| {
                    assert!(req.api);
                    Err(Failure::http(404))
                },
                |_| panic!("unexpected retry"),
            )
            .unwrap_err();
        assert_eq!(removed.status, Some(404));
    }

    #[test]
    fn header_requires_the_exact_range_even_when_the_asset_is_75_bytes() {
        let sha = "a".repeat(64);
        let deadline = Instant::now() + Duration::from_secs(60);
        for (size, status, range, length, actual, ok) in [
            (75, 206, "bytes 0-74/75", 75, 75, true),
            (125, 206, "bytes 0-74/125", 75, 75, true),
            (125, 200, "bytes 0-74/125", 75, 75, false),
            (125, 206, "bytes 0-74/75", 75, 75, false),
            (125, 206, "bytes 1-75/125", 75, 75, false),
            (125, 206, "bytes 0-74/125", 74, 75, false),
            (125, 206, "bytes 0-74/125", 75, 76, false),
        ] {
            let a = Asset {
                size,
                ..asset(&sha)
            };
            let result = a.header(
                deadline,
                |req| {
                    assert_eq!(req.range.as_deref(), Some("bytes=0-74"));
                    Ok(Response::builder()
                        .status(status)
                        .header("Content-Range", range)
                        .header("Content-Length", length)
                        .body(Body::builder().data(vec![1u8; actual]))
                        .unwrap())
                },
                |_| panic!("unexpected retry"),
            );
            assert_eq!(result.is_ok(), ok, "{result:?}");
            if ok {
                assert_eq!(result.unwrap(), [1; 75]);
            }
        }
        let short = Asset {
            size: 74,
            ..asset(&sha)
        };
        assert!(short.header(deadline, |_| panic!(), |_| panic!()).is_err());
    }

    #[test]
    fn interrupted_header_resumes_only_to_the_requested_end() {
        let sha = "f".repeat(64);
        let a = Asset {
            size: 9999,
            ..asset(&sha)
        };
        let mut calls = 0;
        let deadline = Instant::now() + Duration::from_secs(60);
        let bytes = a
            .header(
                deadline,
                |req| {
                    calls += 1;
                    let (start, count) = match calls {
                        1 => (0, 10),
                        2 => (10, 65),
                        _ => panic!("too many calls"),
                    };
                    assert_eq!(req.range, Some(format!("bytes={start}-74")));
                    Ok(Response::builder()
                        .status(206)
                        .header("content-range", format!("bytes {start}-74/9999"))
                        .body(Body::builder().data(vec![calls; count]))
                        .unwrap())
                },
                |t| assert_eq!(t.as_secs(), 1),
            )
            .unwrap();
        assert_eq!(calls, 2);
        assert_eq!(&bytes[..10], &[1; 10]);
        assert_eq!(&bytes[10..], &[2; 65]);
        assert!(a
            .header(Instant::now(), |_| panic!(), |_| panic!())
            .is_err());
    }

    #[test]
    fn a_new_location_is_not_authorized_and_resumption_keeps_the_cursor() {
        let root = tempfile::tempdir().unwrap();
        let path = root.path().join("payload");
        let dest = File::create_new(&path).unwrap();
        let mut calls = 0;
        let mut delays = vec![];
        let sha = format!("{:x}", Sha256::digest(b"123456"));
        let public=format!("https://github.com/{REPO}/releases/download/lean-modules-older-report/old.tar.gz-report");
        let cdn = "https://release-assets.githubusercontent.com/a";
        asset(&sha)
            .transfer(
                &dest,
                Instant::now() + Duration::from_secs(10),
                |req| {
                    calls += 1;
                    assert_eq!(req.api, calls == 2);
                    assert_eq!(req.refresh, calls == 5);
                    assert_eq!(
                        req.range.as_deref(),
                        if calls <= 3 { None } else { Some("bytes=3-5") }
                    );
                    match calls {
                        1 => {
                            assert!(req.url.starts_with(&format!("{public}?report_refresh=")));
                            Err(Failure::http(404))
                        }
                        2 => {
                            assert_eq!(
                                req.url.split_once('?').unwrap().0,
                                format!("https://api.github.com/repos/{REPO}/releases/assets/123")
                            );
                            Ok(Response::builder()
                                .status(302)
                                .header("location", cdn)
                                .body(Body::builder().data(""))
                                .unwrap())
                        }
                        3 => {
                            assert_eq!(req.url, cdn);
                            Ok(bytes(200, "123"))
                        }
                        4 => {
                            assert_eq!(req.url, cdn);
                            Err(Failure::http(618))
                        }
                        5 => {
                            assert!(req.url.starts_with(&format!("{public}?retry=")));
                            Ok(Response::builder()
                                .status(206)
                                .header("content-length", "3")
                                .header("content-range", "bytes 3-5/6")
                                .body(Body::builder().data("456"))
                                .unwrap())
                        }
                        _ => panic!("unexpected GET"),
                    }
                },
                |t| delays.push(t.as_secs()),
            )
            .unwrap();
        assert_eq!(delays, [1]);
        assert_eq!(fs::read(&path).unwrap(), b"123456");
        assert_eq!(fs::read_dir(root.path()).unwrap().count(), 1);
    }

    #[test]
    fn partial_disk_write_never_resumes_at_the_previous_network_offset() {
        use std::io;
        #[derive(Default)]
        struct Disk(Vec<u8>);
        impl Write for Disk {
            fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
                if self.0.is_empty() {
                    self.0.push(buf[0]);
                    return Ok(1);
                }
                Err(io::ErrorKind::TimedOut.into())
            }
            fn flush(&mut self) -> io::Result<()> {
                Ok(())
            }
        }
        let mut out = Disk::default();
        let mut cursor = 0;
        let mut hash = Sha256::new();
        let err = asset("")
            .append(
                bytes(200, "123456"),
                &mut cursor,
                &mut hash,
                &mut out,
                Instant::now() + Duration::from_secs(10),
                Part::Whole,
            )
            .unwrap_err();
        assert_eq!(out.0, b"1");
        assert_eq!(cursor, 0);
        assert!(err.transfer_unavailable);
        assert!(!err.interrupted, "local writes cannot resume: {err:?}");
    }

    #[test]
    fn bad_metadata_or_body_never_installs_a_partial_file() {
        let root = tempfile::tempdir().unwrap();
        let path = root.path().join("payload");
        let dest = File::create_new(&path).unwrap();
        let sha = format!("{:x}", Sha256::digest(b"123456"));
        for (case, attempts) in [
            ("short", 5),
            ("disconnect", 5),
            ("long", 1),
            ("digest", 1),
            ("length", 1),
            ("redirect", 1),
            ("range", 2),
            ("restart", 2),
            ("quota", 1),
        ] {
            let mut calls = 0;
            let mut delays = vec![];
            let res = asset(&sha).transfer(
                &dest,
                Instant::now() + Duration::from_secs(15),
                |req| {
                    calls += 1;
                    Ok(match case {
                        "short" => bytes(200, ""),
                        "disconnect" => return Err(Failure::interrupted()),
                        "long" => bytes(200, "1234567"),
                        "digest" => bytes(200, "12345x"),
                        "length" => Response::builder()
                            .status(200)
                            .header("content-length", 5)
                            .body(Body::builder().data("123456"))
                            .unwrap(),
                        "redirect" => Response::builder()
                            .status(302)
                            .header("location", "https://example.invalid/test")
                            .body(Body::builder().data(""))
                            .unwrap(),
                        "range" | "restart" if calls == 1 => bytes(200, "123"),
                        "range" => {
                            assert_eq!(req.range.unwrap(), "bytes=3-5");
                            Response::builder()
                                .status(206)
                                .header("content-range", "bytes 1-3/6")
                                .body(Body::builder().data("456"))
                                .unwrap()
                        }
                        "restart" => bytes(200, "456"),
                        "quota" => {
                            let mut failure = Failure::http(403);
                            failure.inventory_wait = Some(Duration::MAX);
                            return Err(failure);
                        }
                        _ => unreachable!(),
                    })
                },
                |d| delays.push(d.as_secs()),
            );
            let failure = res.unwrap_err();
            if matches!(case, "short" | "disconnect") {
                assert!(failure.interrupted);
                assert_eq!(failure.corrupt, case == "short");
            }
            assert_eq!(calls, attempts, "{case}");
            assert_eq!(delays, [1, 2, 4, 8][..attempts - 1]);
            assert!(fs::read(&path).unwrap().is_empty());
            assert_eq!(fs::read_dir(root.path()).unwrap().count(), 1);
        }
    }
}
