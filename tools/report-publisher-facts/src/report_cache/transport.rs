#![cfg(not(verus_keep_ghost))]
//! HTTP boundary for the Report cache. Blob requests carry no GitHub headers.
use super::base::{delete_owner_once, OwnerDeleteError};
use super::release::Asset;
use super::{redirect_get, retry_ms, Phase};
use crate::asset_policy::authorize;
use serde_json::{json, Value};
use std::{
    env, fmt,
    io::{self, Read},
    sync::atomic::{AtomicUsize, Ordering::Relaxed},
    thread,
    time::{Duration, Instant, SystemTime},
};
use ureq::{
    http::{Response, Uri},
    Agent, Body, SendBody,
};

pub(super) const REPORT_RELEASE_REPO: &str = "the-omega-institute/trureturing";

#[derive(Clone, Debug)]
pub(super) struct Failure {
    pub status: Option<u16>,
    pub(super) interrupted: bool,
    // An error opening a catalog and a reset while decoding its response
    // can have the same OS error but different caller retry contracts.
    pub(super) before_headers: bool,
    // A failed staging operation or exhausted read budget is a miss only
    // for a consumer that can build the same shard from current inputs.
    pub(super) transfer_unavailable: bool,
    pub corrupt: bool,
    // A malformed chunk or short whole-catalog read escapes the worker's
    // optional read boundary. A ranged asset may resume before failing.
    pub(super) catalog_framing: bool,
    delay: Option<u64>,
    exhausted: bool,
    pub(super) inventory_wait: Option<Duration>,
    pub(super) quota_deadline: bool,
    category: &'static str,
}
impl Failure {
    pub(super) fn observation_error(&self) -> String {
        match (self.status, self.inventory_wait) {
            (Some(403), Some(_))
                if matches!(
                    self.category,
                    "API rate limit exceeded" | "secondary rate limit"
                ) =>
            {
                format!("HTTP 403: {}", self.category)
            }
            // The installed client raises RateLimitTimeout before the last
            // request. Only a final HTTP failure reaches the outer quota loop.
            (_, Some(wait)) if self.quota_deadline => {
                format!(
                    "GitHub rate limit requires {}s beyond the remaining Release budget",
                    wait.as_secs()
                )
            }
            (None, _) if self.interrupted => "GitHub connection interrupted".into(),
            _ => self.to_string(),
        }
    }

    pub(super) fn http(status: u16) -> Self {
        Self {
            status: Some(status),
            ..Self::invalid("service error")
        }
    }
    pub(super) fn invalid(category: &'static str) -> Self {
        Self {
            status: None,
            interrupted: false,
            before_headers: false,
            transfer_unavailable: false,
            corrupt: false,
            catalog_framing: false,
            delay: None,
            exhausted: false,
            inventory_wait: None,
            quota_deadline: false,
            category,
        }
    }
    pub(super) fn unavailable(category: &'static str) -> Self {
        Self {
            transfer_unavailable: true,
            ..Self::invalid(category)
        }
    }
    pub(super) fn corrupt(category: &'static str) -> Self {
        Self {
            corrupt: true,
            ..Self::invalid(category)
        }
    }
    fn framing(category: &'static str) -> Self {
        Self {
            catalog_framing: true,
            ..Self::corrupt(category)
        }
    }
    pub(super) fn inventory_error(&self, page: u64) {
        let quota = if self.exhausted {
            ", x-ratelimit-remaining=0"
        } else {
            ""
        };
        let backoff = if self.delay.is_some() {
            ", retry-after present"
        } else {
            ""
        };
        println!("Report cache protected inventory page {page}{quota}{backoff} failed: {self}");
    }
    pub(super) fn retry_catalog(&self, attempt: u8) -> Option<Duration> {
        super::catalog_delay(
            self.status.unwrap_or_default(),
            self.interrupted,
            self.inventory_wait.is_some(),
            attempt,
        )
        .map(|n| Duration::from_secs(u64::from(n)))
    }

    // Short bodies may resume at the last committed byte. A final EOF
    // is a truncated asset even if every preceding attempt disconnected.
    pub(super) fn truncated(catalog_framing: bool) -> Self {
        Self {
            interrupted: true,
            catalog_framing,
            ..Self::corrupt("truncated Release asset")
        }
    }
    pub(super) fn interrupted() -> Self {
        Self {
            interrupted: true,
            ..Self::invalid("fetch failed")
        }
    }
}
impl fmt::Display for Failure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(code) = self.status {
            write!(f, "HTTP {code}")
        } else {
            f.write_str(self.category)
        }
    }
}
impl std::error::Error for Failure {}
impl From<io::Error> for Failure {
    fn from(e: io::Error) -> Self {
        use io::ErrorKind::*;
        match e.kind() {
            BrokenPipe | ConnectionReset | TimedOut | UnexpectedEof | ConnectionAborted => {
                Self::interrupted()
            }
            Interrupted => Self::invalid("cache I/O interrupted"),
            _ => Self::unavailable("cache I/O failed"),
        }
    }
}
pub(super) type Result<T> = std::result::Result<T, Failure>;

// The caller supplies a private anonymous file. A cache retry or Release
// fallback must start from an empty file, including after a short write.
pub(super) fn write_verified(
    mut file: &std::fs::File,
    write: impl FnOnce(&mut &std::fs::File) -> Result<()>,
) -> Result<()> {
    use std::io::Seek;
    if file.metadata()?.len() != 0 {
        return Err(Failure::invalid("nonempty download destination"));
    }
    file.rewind()?;
    match write(&mut file) {
        Ok(()) => Ok(()),
        Err(error) => {
            // A failed truncation leaves a nonempty file. The guard above
            // will refuse any retry or fallback without masking this error.
            let _ = file.set_len(0);
            Err(error)
        }
    }
}

fn retry_after(value: &str, now: SystemTime) -> Option<u64> {
    if !value.is_empty() && value.bytes().all(|b| b.is_ascii_digit()) {
        return Some(
            value
                .parse::<u64>()
                .unwrap_or(u64::MAX)
                .saturating_mul(1000),
        );
    }
    let delta = httpdate::parse_http_date(value)
        .ok()?
        .duration_since(now)
        .unwrap_or_default();
    Some(delta.as_millis().try_into().unwrap_or(u64::MAX))
}

pub(super) trait Remote: Sync {
    fn page(&self, prefix: &str, page: u64) -> Result<Value>;
    fn rpc(&self, method: &'static str, args: Value) -> Result<Value>;
    fn get(&self, url: &str) -> Result<Box<dyn Read>>;
    fn put(&self, url: &str, size: u64, data: &mut dyn Read) -> Result<()>;
    fn remaining(&self) -> Duration {
        Duration::MAX
    }
    fn wait(&self, delay: u64) {
        thread::sleep(Duration::from_millis(delay))
    }
}

// A module lookup and its signed GET share the SDK retry window. Restart
// at lookup after a transient GET failure. No retry diagnostics on stdout:
// the owner is reading one JSON result per line.
pub(super) fn module_request<T>(
    remote: &impl Remote,
    mut request: impl FnMut() -> Result<T>,
) -> Result<T> {
    let start = Instant::now();
    let mut backoff = 1000;
    loop {
        let err = match request() {
            Ok(value) => return Ok(value),
            Err(e) => e,
        };
        let remaining = Duration::from_secs(75)
            .saturating_sub(start.elapsed())
            .min(remote.remaining());
        let Some(delay) = super::module_wait(
            err.status.unwrap_or_default(),
            err.interrupted,
            err.delay,
            backoff,
            fastrand::u64(0..2000),
            remaining.as_millis() as u64,
        ) else {
            return Err(err);
        };
        eprintln!("Retrying Actions Cache module read in {delay}ms");
        remote.wait(delay);
        backoff = (backoff * 2).min(16_000);
    }
}

pub(super) fn retry<R: Remote, T>(
    remote: &R,
    phase: Phase,
    mut operation: impl FnMut() -> Result<T>,
) -> Result<T> {
    for attempt in 0..=4 {
        let err = match operation() {
            Ok(v) => return Ok(v),
            Err(failure) => failure,
        };
        let Some(minimum) = retry_ms(
            phase,
            attempt,
            err.status.unwrap_or(0),
            err.interrupted,
            err.delay,
        ) else {
            return Err(err);
        };
        let delay = minimum + fastrand::u64(0..1000);
        println!(
            "Report Actions Cache {phase} received {err}, retry {}/4 in {delay}ms",
            attempt + 1
        );
        remote.wait(delay);
    }
    unreachable!("the last attempt always returns")
}

impl fmt::Display for Phase {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Phase::Lookup => "lookup",
            Phase::Reserve => "reserve",
            Phase::Upload => "upload",
            Phase::Finalize => "finalize",
            Phase::Download => "download",
        })
    }
}

// Do not expose a signed URL through a parser, connection or status diagnostic.
pub(super) fn https(raw: &str) -> Result<Uri> {
    let invalid = Failure::invalid("Invalid cache transport URL");
    let uri = raw.parse::<Uri>().map_err(|_| invalid.clone())?;
    if uri.scheme_str() != Some("https")
        || uri.host().is_none_or(str::is_empty)
        || uri.authority().is_some_and(|v| v.as_str().contains('@'))
    {
        return Err(invalid);
    }
    Ok(uri)
}

const REQUEST_TIMEOUT: Duration = Duration::from_secs(45);

fn redirect_destination(current: &Uri, location: &str) -> Result<Uri> {
    let invalid = |_| Failure::invalid("Invalid cache redirect");
    let base = current.to_string();
    let absolute = fluent_uri::Uri::parse(base.as_str()).map_err(invalid)?;
    let destination = fluent_uri::UriRef::parse(location)
        .map_err(invalid)?
        .resolve_against(&absolute)
        .map_err(|_| Failure::invalid("Invalid cache redirect"))?;
    https(destination.strip_fragment().as_str())
}

// Keep one deadline across every hop. RPC and upload never enter this path.
fn follow_get<T>(
    mut uri: Uri,
    mut authorized: bool,
    mut issue: impl FnMut(Uri, bool, Duration) -> Result<Response<T>>,
) -> Result<Response<T>> {
    let start = Instant::now();
    for followed in 0..=20 {
        let remaining = REQUEST_TIMEOUT.saturating_sub(start.elapsed());
        if remaining.is_zero() {
            return Err(Failure::interrupted());
        }
        let response = issue(uri.clone(), authorized, remaining)?;
        if !response.status().is_redirection() {
            return Ok(response);
        }
        let Some(location) = response.headers().get("location") else {
            return Ok(response);
        };
        let dest = redirect_destination(
            &uri,
            location
                .to_str()
                .map_err(|_| Failure::invalid("Invalid cache redirect"))?,
        )?;
        let same = uri
            .host()
            .unwrap()
            .eq_ignore_ascii_case(dest.host().unwrap())
            && uri.port_u16().unwrap_or(443) == dest.port_u16().unwrap_or(443);
        let Some(keep) = redirect_get(response.status().as_u16(), followed, authorized, same)
        else {
            return Ok(response);
        };
        authorized = keep;
        uri = dest;
    }
    unreachable!("redirect_get limits each GET to twenty redirects")
}

fn checked<T>(response: Response<T>) -> Result<T> {
    if !response.status().is_success() {
        let delay = response
            .headers()
            .get("retry-after")
            .and_then(|v| v.to_str().ok())
            .and_then(|h| retry_after(h, SystemTime::now()));
        return Err(Failure {
            status: Some(response.status().as_u16()),
            exhausted: response
                .headers()
                .get("x-ratelimit-remaining")
                .is_some_and(|v| v == "0"),
            delay,
            ..Failure::invalid("cache response failed")
        });
    }
    Ok(response.into_body())
}

// Only stale connections consume the catalog retry budget. Other
// transport failures reach the caller without marking metadata as absent.
// A bad status line or invalid headers fail while opening the catalog.
// Framing errors after headers are handled separately by inherited_catalog.
pub(super) fn catalog_error(error: ureq::Error) -> Failure {
    match error {
        ureq::Error::Io(e) if e.kind() == io::ErrorKind::UnexpectedEof => Failure::interrupted(),
        ureq::Error::Io(e) if e.kind() == io::ErrorKind::Interrupted => {
            Failure::invalid("Release read interrupted")
        }
        ureq::Error::Io(_)
        | ureq::Error::Timeout(_)
        | ureq::Error::ConnectionFailed
        | ureq::Error::Protocol(_)
        | ureq::Error::LargeResponseHeader(_, _)
        | ureq::Error::HostNotFound => Failure::unavailable("GitHub connection interrupted"),
        _ => Failure::invalid("GitHub connection interrupted"),
    }
}

fn decode_with(
    reply: Response<Body>,
    worker: bool,
    error: impl FnOnce(io::Error) -> Failure,
) -> Result<Value> {
    let mut bytes = Vec::new();
    let framed = worker && chunked(reply.headers());
    let mut reader = checked(reply)?.into_reader();
    if framed {
        super::asset_transport::read_chunked(reader, &mut bytes, None)
    } else {
        reader.read_to_end(&mut bytes).map(|_| ())
    }
    .map_err(error)?;
    serde_json::from_slice(&bytes).map_err(|_| Failure::invalid("invalid cache response"))
}

fn decoded(reply: Response<Body>) -> Result<Value> {
    decode_with(reply, false, Failure::from)
}

// A partial catalog body after a successful response is distinct from
// a stale connection before the server sent any response headers.
pub(super) fn inherited_catalog(reply: Response<Body>) -> Result<Value> {
    decode_with(reply, true, |err| match ureq::Error::from(err) {
        ureq::Error::Protocol(_) | ureq::Error::BodyStalled => {
            Failure::framing("invalid Release catalog framing")
        }
        ureq::Error::Io(e) if e.kind() == io::ErrorKind::UnexpectedEof => {
            Failure::framing("truncated Release catalog")
        }
        other => catalog_error(other),
    })
}

fn listing_page(reply: Response<Body>) -> Result<Value> {
    let mut bytes = Vec::new();
    // An incomplete page after headers is not a stale pooled connection.
    checked(reply)?
        .into_reader()
        .read_to_end(&mut bytes)
        .map_err(|_| Failure::invalid("incomplete Report inventory page"))?;
    super::listing::decode_page(&bytes)
}

pub(super) fn compiler_inventory(
    page: u64,
    remaining: impl Fn() -> Duration,
    get: impl FnMut(&str, Duration) -> Result<Response<Body>>,
    wait: impl FnMut(Duration),
) -> Result<Vec<Value>> {
    let url = format!(
            "https://api.github.com/repos/the-omega-institute/trureturing/actions/caches?ref=refs%2Fheads%2Fdev&key=lean-compiler-unit-v1-&sort=created_at&direction=desc&per_page=100&page={page}"
        );
    let label = format!("Compiler unit inventory page {page}");
    let mut data = release_get(&label, &url, remaining, get, wait)?;
    let Some(Value::Array(rows)) = data.get_mut("actions_caches") else {
        return Err(Failure::invalid("invalid compiler inventory response"));
    };
    Ok(std::mem::take(rows))
}

// Compare and inventory share the Release client's quota and elapsed budget.
// Neither uses the short Actions Cache timeout or follows a redirect.
fn release_get(
    label: &str,
    url: &str,
    remaining: impl Fn() -> Duration,
    get: impl FnMut(&str, Duration) -> Result<Response<Body>>,
    wait: impl FnMut(Duration),
) -> Result<Value> {
    decoded(release_response(
        label,
        url,
        Endpoint::Api,
        remaining,
        get,
        wait,
    )?)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Endpoint {
    Api,
    WorkerCatalog,
    WorkerAsset,
    WorkerBlob,
    Blob,
    Listing,
}

pub(super) fn chunked(headers: &ureq::http::HeaderMap) -> bool {
    headers
        .get("transfer-encoding")
        .is_some_and(|value| value.as_bytes().eq_ignore_ascii_case(b"chunked"))
}

fn release_response(
    label: &str,
    url: &str,
    endpoint: Endpoint,
    remaining: impl Fn() -> Duration,
    mut get: impl FnMut(&str, Duration) -> Result<Response<Body>>,
    mut wait: impl FnMut(Duration),
) -> Result<Response<Body>> {
    let budget = || Failure {
        inventory_wait: Some(Duration::MAX),
        ..Failure::unavailable("Release read deadline exhausted")
    };
    for attempt in 0..8 {
        let budget_left = remaining();
        let timeout = match endpoint {
            Endpoint::WorkerCatalog | Endpoint::WorkerAsset | Endpoint::WorkerBlob
                if budget_left != Duration::MAX =>
            {
                budget_left
            }
            _ => budget_left.min(Duration::from_secs(120)),
        };
        if timeout.is_zero() {
            return Err(budget());
        }
        let reply = get(url, timeout)?;
        let code = reply.status().as_u16();
        if reply.status().is_success() || (code == 302 && endpoint != Endpoint::WorkerCatalog) {
            return Ok(reply);
        }
        let (parts, body) = reply.into_parts();
        let mut headers = std::collections::BTreeMap::new();
        for k in [
            "retry-after",
            "date",
            "x-ratelimit-remaining",
            "x-ratelimit-reset",
        ] {
            if let Some(s) = parts.headers.get(k).and_then(|v| v.to_str().ok()) {
                headers.insert(k.to_owned(), s.to_owned());
            }
        }
        // An interrupted error body must not discard a delay we already know.
        let delay_for = |message: &str| {
            crate::catalog_rate::runtime::retry_delay(code, &headers, message, attempt)
                .map_err(|_| Failure::invalid("invalid GitHub rate limit header"))
        };
        let mut message = Vec::new();
        let framed = matches!(endpoint, Endpoint::WorkerCatalog | Endpoint::WorkerAsset);
        let mut suggested = if framed { None } else { delay_for("")? };
        let mut category = "Release retry budget exhausted";
        if framed
            || (!matches!(endpoint, Endpoint::Blob | Endpoint::WorkerBlob)
                && code == 403
                && (suggested.is_none() || attempt == 7))
        {
            // Authenticated worker reads consume at most 8192 diagnostic bytes.
            // A bounded fixed-length read can finish early, but an invalid
            // chunk cannot be treated as a missing or retryable publication.
            let chunks = chunked(&parts.headers);
            let outcome = if framed && chunks {
                super::asset_transport::read_chunked(body.into_reader(), &mut message, Some(8192))
            } else {
                body.into_reader()
                    .take(8192)
                    .read_to_end(&mut message)
                    .map(|_| ())
            };
            if let Err(err) = outcome {
                if framed {
                    match ureq::Error::from(err) {
                        ureq::Error::Protocol(_) | ureq::Error::BodyStalled if chunks => {
                            return Err(Failure::framing("invalid Release error framing"))
                        }
                        ureq::Error::Io(e) if e.kind() == io::ErrorKind::UnexpectedEof => {
                            if chunks {
                                return Err(Failure::framing("incomplete Release error chunk"));
                            }
                        }
                        other => return Err(catalog_error(other)),
                    }
                }
            }
            let message = String::from_utf8_lossy(&message);
            if suggested.is_none() {
                suggested = delay_for(&message)?;
            }
            if attempt == 7 {
                let lower = message.to_ascii_lowercase();
                if lower.contains("api rate limit exceeded") {
                    category = "API rate limit exceeded";
                } else if lower.contains("secondary rate limit") {
                    category = "secondary rate limit";
                }
            }
        }
        let Some(seconds) = suggested else {
            return Err(Failure {
                status: Some(code),
                ..Failure::invalid("GitHub Release read unavailable")
            });
        };
        let delay = Duration::from_secs(seconds);
        if !super::inventory::retry_quota(attempt, delay.as_nanos(), remaining().as_nanos()) {
            if attempt < 7 && endpoint == Endpoint::Listing {
                eprintln!("Report cache listing stopped at HTTP {code}. Required delay of {seconds}s would exhaust the operation budget.");
            }
            return Err(Failure {
                status: Some(code),
                quota_deadline: attempt < 7,
                inventory_wait: Some(delay),
                ..Failure::invalid(category)
            });
        }
        eprintln!("{label} received HTTP {code}. Retrying in {seconds}s.");
        wait(delay);
    }
    unreachable!("the eighth request cannot retry")
}

// The ordinary worker uses whole-block reads for its index.
#[derive(Clone, Copy)]
pub(super) struct WorkerRead;

pub(super) struct Http {
    agent: Agent,
    deadline: Option<Instant>,
    requests: [AtomicUsize; 4],
    framed_catalog: bool,
}
impl Http {
    #[cfg(test)]
    pub(super) fn test_reader(agent: Agent) -> Self {
        Self {
            agent,
            framed_catalog: true,
            ..Self::bounded(Instant::now() + Duration::from_secs(300))
        }
    }

    pub(super) fn worker_reads(&self) -> bool {
        self.framed_catalog
    }

    pub(super) fn preserve_resets(&mut self) {
        self.agent = super::asset_transport::reader(&self.agent);
        self.framed_catalog = true;
    }

    pub(super) fn release_asset(
        &self,
        asset: &Asset<'_>,
        dest: &std::fs::File,
        deadline: Instant,
        credential: &str,
    ) -> Result<()> {
        asset.transfer(
            dest,
            deadline,
            |req| self.asset_request(req, deadline, credential),
            thread::sleep,
        )
    }

    pub(super) fn release_header(
        &self,
        asset: &Asset<'_>,
        deadline: Instant,
        credential: &str,
    ) -> Result<[u8; 75]> {
        asset.header(
            deadline,
            |req| self.asset_request(req, deadline, credential),
            thread::sleep,
        )
    }

    pub(super) fn asset_request(
        &self,
        req: super::release::Request<'_>,
        deadline: Instant,
        credential: &str,
    ) -> Result<Response<Body>> {
        self.asset_request_with_wait(req, deadline, credential, thread::sleep)
    }

    pub(super) fn asset_request_with_wait(
        &self,
        req: super::release::Request<'_>,
        deadline: Instant,
        credential: &str,
        wait: impl FnMut(Duration),
    ) -> Result<Response<Body>> {
        release_response(
            "Module Release asset",
            req.url,
            if req.api && self.worker_reads() {
                Endpoint::WorkerAsset
            } else if self.worker_reads() {
                Endpoint::WorkerBlob
            } else if req.api {
                Endpoint::Api
            } else {
                Endpoint::Blob
            },
            || deadline.saturating_duration_since(Instant::now()),
            |url, timeout| {
                let mut get = self
                    .agent
                    .get(url)
                    .config()
                    .timeout_connect(Some(timeout.min(Duration::from_secs(120))))
                    .timeout_global(Some(timeout))
                    .build();
                if req.api {
                    if !authorize(
                        req.api,
                        url.starts_with("https://api.github.com/"),
                        credential.len() > 7,
                    ) {
                        return Err(Failure::invalid("invalid Release API request"));
                    }
                    get = get
                        .header("Authorization", credential)
                        .header("Accept", "application/octet-stream");
                }
                if req.refresh {
                    get = get.header("Cache-Control", "no-cache");
                }
                if let Some(range) = &req.range {
                    get = get.header("Range", range);
                }
                get.call().map_err(|_| Failure {
                    before_headers: true,
                    ..Failure::interrupted()
                })
            },
            wait,
        )
        .map(|mut reply| {
            if self.worker_reads() {
                reply.extensions_mut().insert(WorkerRead);
            }
            reply
        })
        .map_err(|error| {
            // A broken diagnostic body interrupts this asset attempt. A
            // quota delay that cannot fit the budget is still terminal.
            if error.catalog_framing {
                Failure::truncated(true)
            } else if error.transfer_unavailable && error.inventory_wait.is_none() {
                Failure::interrupted()
            } else {
                error
            }
        })
    }

    // The compiler index comes from the Release reader. Its retry and timeout
    // policy differs from the Report action's own inventory.
    pub(super) fn compiler_page(&self, page: u64, deadline: Instant) -> Result<Vec<Value>> {
        compiler_inventory(
            page,
            || deadline.saturating_duration_since(Instant::now()),
            self.release_reader()?,
            thread::sleep,
        )
    }
    pub(super) fn report_comparison(
        &self,
        latest: &str,
        target: &str,
        deadline: Instant,
    ) -> Result<Value> {
        let url = format!("https://api.github.com/repos/the-omega-institute/trureturing/compare/{latest}...{target}?per_page=1");
        release_get(
            "Report catalog ancestry",
            &url,
            || deadline.saturating_duration_since(Instant::now()),
            self.release_reader()?,
            thread::sleep,
        )
    }
    fn release_reader(&self) -> Result<impl Fn(&str, Duration) -> Result<Response<Body>> + '_> {
        let auth = auth("GH_TOKEN")?;
        Ok(move |url: &str, timeout| {
            self.agent
                .get(url)
                .config()
                .timeout_global(Some(timeout))
                .build()
                .header("Accept", "application/vnd.github+json")
                .header("Authorization", &auth)
                .call()
                .map_err(|_| Failure::interrupted())
        })
    }
    pub(super) fn new() -> Self {
        let agent = Agent::config_builder()
            .https_only(true)
            .max_redirects(0)
            .http_status_as_error(false)
            .timeout_global(Some(REQUEST_TIMEOUT))
            .build()
            .new_agent();
        Self {
            agent,
            deadline: None,
            requests: Default::default(),
            framed_catalog: false,
        }
    }
    pub(super) fn bounded(deadline: Instant) -> Self {
        Self {
            deadline: Some(deadline),
            ..Self::new()
        }
    }

    fn timeout(&self, limit: Duration) -> Result<Duration> {
        let time = self.deadline.map_or(limit, |d| {
            d.saturating_duration_since(Instant::now()).min(limit)
        });
        if time.is_zero() {
            return Err(Failure::unavailable("Release operation deadline exhausted"));
        }
        Ok(time)
    }

    // All destinations are fixed here. A signed blob URL must never receive
    // the publisher credential. A lost response is reconciled by the caller.
    pub(super) fn create_report_volume(&self, credential: &str, page: &Value) -> Result<Value> {
        let bytes = page.to_string();
        decoded(release_response(
            "Create Report Release",
            "https://api.github.com/repos/the-omega-institute/trureturing/releases",
            Endpoint::Api,
            || self.remaining(),
            |url, timeout| {
                self.agent
                    .post(url)
                    .config()
                    .timeout_global(Some(timeout))
                    .build()
                    .header("Authorization", credential)
                    .content_type("application/json")
                    .send(bytes.as_bytes())
                    .map_err(|_| Failure {
                        interrupted: true,
                        ..Failure::invalid("Report Release creation failed")
                    })
            },
            thread::sleep,
        )?)
    }

    pub(super) fn upload_report(
        &self,
        credential: &str,
        id: u64,
        name: &str,
        bytes: u64,
        file: &mut std::fs::File,
    ) -> Result<Value> {
        if !crate::asset_policy::segment(name) || id == 0 {
            return Err(Failure::invalid("invalid Report upload address"));
        }
        let url=format!("https://uploads.github.com/repos/the-omega-institute/trureturing/releases/{id}/assets?name={name}");
        use std::io::Seek;
        decoded(release_response(
            "Upload Report asset",
            &url,
            Endpoint::Api,
            || self.remaining(),
            |url, timeout| {
                file.rewind()?;
                self.agent
                    .post(url)
                    .config()
                    .timeout_global(Some(timeout))
                    .build()
                    .header("Authorization", credential)
                    .content_type("application/octet-stream")
                    .header("Content-Length", bytes.to_string())
                    .send(SendBody::from_reader(&mut *file))
                    .map_err(|_| Failure {
                        interrupted: true,
                        ..Failure::invalid("Report asset upload failed")
                    })
            },
            thread::sleep,
        )?)
    }

    // The owner publisher has checked the name, starter state and zero size.
    pub(super) fn remove_empty_owner(&self, credential: &str, id: u64) -> Result<()> {
        delete_owner_once(id, |id| {
            let timeout = self.timeout(Duration::from_secs(120))?;
            let url =
                format!("https://api.github.com/repos/{REPORT_RELEASE_REPO}/releases/assets/{id}");
            self.agent
                .delete(&url)
                .config()
                .max_redirects(0)
                .http_status_as_error(false)
                .timeout_global(Some(timeout))
                .build()
                .header("Accept", "application/vnd.github+json")
                .header("Authorization", credential)
                .call()
                .map(|reply| reply.status().as_u16())
                .map_err(|_| Failure::invalid("Report owner deletion request failed"))
        })
        .map_err(|error| match error {
            OwnerDeleteError::InvalidId => Failure::invalid("invalid Report owner asset ID"),
            OwnerDeleteError::Status(code) => Failure::http(code),
            OwnerDeleteError::Transport(error) => error,
        })
    }

    pub(super) fn worker_parent(&self, run: u64, credential: &str) -> Result<Value> {
        // The worker reads this HTTP response directly, including any error body.
        self.catalog(
            &format!("https://api.github.com/repos/{REPORT_RELEASE_REPO}/actions/runs/{run}"),
            credential,
            Endpoint::WorkerCatalog,
        )
    }

    pub(super) fn catalog(&self, url: &str, credential: &str, endpoint: Endpoint) -> Result<Value> {
        let reply = release_response(
            if endpoint == Endpoint::Listing {
                "Report cache listing"
            } else {
                "Module Release"
            },
            url,
            endpoint,
            || self.remaining(),
            |url, timeout| {
                self.agent
                    .get(url)
                    .config()
                    .timeout_connect(Some(timeout.min(Duration::from_secs(120))))
                    .timeout_global(Some(timeout))
                    .build()
                    .header("Accept", "application/vnd.github+json")
                    .header("Authorization", credential)
                    .call()
                    .map_err(|error| Failure {
                        before_headers: true,
                        ..catalog_error(error)
                    })
            },
            thread::sleep,
        )?;
        match endpoint {
            Endpoint::Listing => listing_page(reply),
            Endpoint::WorkerCatalog => inherited_catalog(reply),
            _ => decoded(reply),
        }
    }

    fn read(&self, url: &str, inventory: bool) -> Result<Response<Body>> {
        follow_get(https(url)?, inventory, |uri, authorized, remaining| {
            let mut request = self
                .agent
                .get(uri)
                .config()
                .timeout_global(Some(self.timeout(remaining)?))
                .build();
            if inventory {
                request = request.header("Accept", "application/vnd.github+json");
            }
            if authorized {
                request = request.header("Authorization", auth("GH_TOKEN")?);
            }
            request.call().map_err(|_| Failure::interrupted())
        })
    }
    pub(super) fn summary(&self) {
        let [api, rpc, download, upload] = self.requests.each_ref().map(|n| n.load(Relaxed));
        if api + rpc + download + upload > 0 {
            println!(
                "Report cache transport {}",
                json!({"githubApi":api,"cacheRpc":rpc,
            "blobDownload":download,"blobUpload":upload})
            );
        }
    }
}
fn auth(name: &str) -> Result<String> {
    let value =
        env::var(name).map_err(|_| Failure::invalid("missing cache service credentials"))?;
    Ok(format!("Bearer {value}"))
}
impl Remote for Http {
    fn remaining(&self) -> Duration {
        self.deadline.map_or(Duration::MAX, |d| {
            d.saturating_duration_since(Instant::now())
        })
    }
    fn page(&self, prefix: &str, page: u64) -> Result<Value> {
        // Prefixes have already passed the family and digest parser.
        self.requests[0].fetch_add(1, Relaxed);
        let url=format!("https://api.github.com/repos/the-omega-institute/trureturing/actions/caches?ref=refs%2Fheads%2Fdev&key={prefix}&per_page=100&sort=created_at&direction=desc&page={page}");
        decoded(self.read(&url, true)?)
    }
    fn rpc(&self, method: &'static str, args: Value) -> Result<Value> {
        let base = env::var("ACTIONS_RESULTS_URL")
            .map_err(|_| Failure::invalid("missing cache service endpoint"))?;
        let uri = https(&base)?;
        let dest = format!(
            "https://{}/twirp/github.actions.results.api.v1.CacheService/{method}",
            uri.authority().unwrap()
        );
        self.requests[1].fetch_add(1, Relaxed);
        decoded(
            self.agent
                .post(&dest)
                .config()
                .timeout_global(Some(self.timeout(REQUEST_TIMEOUT)?))
                .build()
                .header("Authorization", auth("ACTIONS_RUNTIME_TOKEN")?)
                .content_type("application/json")
                .send(args.to_string().as_bytes())
                .map_err(|_| Failure::interrupted())?,
        )
    }
    fn get(&self, url: &str) -> Result<Box<dyn Read>> {
        self.requests[2].fetch_add(1, Relaxed);
        Ok(Box::new(checked(self.read(url, false)?)?.into_reader()))
    }
    fn put(&self, url: &str, size: u64, data: &mut dyn Read) -> Result<()> {
        let uri = https(url)?;
        self.requests[3].fetch_add(1, Relaxed);
        checked(
            self.agent
                .put(uri)
                .header("x-ms-blob-type", "BlockBlob")
                .header("x-ms-version", "2023-11-03")
                .header("x-ms-date", httpdate::fmt_http_date(SystemTime::now()))
                .content_type("application/octet-stream")
                .header("Content-Length", size.to_string())
                .send(SendBody::from_reader(data))
                .map_err(|_| Failure::interrupted())?,
        )?;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn owner_deletion_sends_once_and_requires_acknowledgment() {
        use std::sync::Arc;
        use ureq::{http::Request, middleware::MiddlewareNext};

        for status in [
            None,
            Some(202),
            Some(204),
            Some(302),
            Some(404),
            Some(429),
            Some(503),
        ] {
            let calls = Arc::new(AtomicUsize::new(0));
            let observed = Arc::clone(&calls);
            let mut http = Http::bounded(Instant::now() + Duration::from_secs(120));
            http.agent = Agent::config_builder()
                .middleware(move |request: Request<SendBody>, _: MiddlewareNext<'_>| {
                    assert_eq!(observed.fetch_add(1, Relaxed), 0);
                    assert_eq!(request.method(), "DELETE");
                    assert_eq!(
                        request.uri(),
                        "https://api.github.com/repos/the-omega-institute/trureturing/releases/assets/42"
                    );
                    assert_eq!(request.headers()["Authorization"], "Bearer test-token");
                    let code = status.ok_or(ureq::Error::ConnectionFailed)?;
                    Ok(Response::builder()
                        .status(code)
                        .header("Location", "https://example.invalid/")
                        .header("Retry-After", "1")
                        .body(Body::builder().data(""))
                        .unwrap())
                })
                .build()
                .new_agent();
            assert!(http.remove_empty_owner("Bearer test-token", 0).is_err());
            let result = http.remove_empty_owner("Bearer test-token", 42);
            assert_eq!(calls.load(Relaxed), 1);
            if status == Some(204) {
                assert!(result.is_ok());
            } else {
                assert_eq!(result.unwrap_err().status, status);
            }
            http.deadline = Some(Instant::now());
            assert!(http.remove_empty_owner("Bearer test-token", 42).is_err());
            assert_eq!(calls.load(Relaxed), 1);
        }
    }

    #[test]
    fn compiler_inventory_retries_quota_without_restarting_the_deadline() {
        let remaining = std::cell::Cell::new(121);
        let mut count = 0;
        let rows=compiler_inventory(3,||Duration::from_secs(remaining.get()),|url,timeout|{
            assert_eq!(url,"https://api.github.com/repos/the-omega-institute/trureturing/actions/caches?ref=refs%2Fheads%2Fdev&key=lean-compiler-unit-v1-&sort=created_at&direction=desc&per_page=100&page=3");
            count+=1;
            match count {
                1=>{
                    assert_eq!(timeout,Duration::from_secs(120));
                    Ok(Response::builder().status(403).header("Retry-After","4").body(Body::builder().data("")).unwrap())
                }
                2=>{
                    assert_eq!(timeout,Duration::from_secs(117));
                    Ok(Response::new(Body::builder().data(r#"{"actions_caches":[1]}"#)))
                }
                _=>panic!("unexpected retry"),
            }
        },|delay|remaining.set(remaining.get()-delay.as_secs())).unwrap();
        assert_eq!(rows, vec![json!(1)]);
        assert_eq!(count, 2);
    }

    #[test]
    fn compiler_inventory_never_follows_redirects_and_bounds_throttled_requests() {
        for (status, body, budget, tries) in [
            (302, "", 1000, 1),
            (403, "denied", 1000, 1),
            (403, "rate limit", 60, 1),
            (429, "", 1000, 8),
            (503, "", 1000, 1),
        ] {
            let mut calls = 0;
            let mut waits = 0;
            let err = compiler_inventory(
                1,
                || Duration::from_secs(budget),
                |_, _| {
                    calls += 1;
                    Ok(Response::builder()
                        .status(status)
                        .body(Body::builder().data(body))
                        .unwrap())
                },
                |_| waits += 1,
            )
            .unwrap_err();
            assert_eq!((calls, waits), (tries, tries - 1));
            assert_eq!(err.status, Some(status));
        }
        assert!(compiler_inventory(1, || Duration::ZERO, |_, _| panic!(), |_| panic!()).is_err());
    }

    #[test]
    fn retry_rewinds_an_empty_download_and_never_truncates_a_completed_one() {
        use std::io::{Seek, Write};
        let mut dest = tempfile::tempfile().unwrap();
        let error = write_verified(&dest, |out| {
            out.write_all(b"partial")?;
            Err(Failure::interrupted())
        })
        .unwrap_err();
        assert!(error.interrupted);
        assert_eq!(dest.metadata().unwrap().len(), 0);
        write_verified(&dest, |out| {
            out.write_all(b"retry")?;
            Ok(())
        })
        .unwrap();
        assert!(write_verified(&dest, |_| panic!("overwrite")).is_err());
        dest.rewind().unwrap();
        let mut data = Vec::new();
        dest.read_to_end(&mut data).unwrap();
        assert_eq!(data, b"retry");
    }

    #[test]
    fn listing_decodes_the_original_integer_lexeme() {
        let page = listing_page(Response::new(
            Body::builder().data(r#"{"actions_caches":[{"size_in_bytes":18446744073709551617}]}"#),
        ))
        .unwrap();
        assert_eq!(
            page["actions_caches"][0]["size_in_bytes"],
            "18446744073709551617"
        );
    }

    #[test]
    fn observation_errors_keep_only_the_observation_signal() {
        for (status, body, expected, requests) in [
            (
                403,
                "API rate limit exceeded for secret",
                "HTTP 403: API rate limit exceeded",
                8,
            ),
            (
                403,
                "Secondary rate limit secret",
                "HTTP 403: secondary rate limit",
                8,
            ),
            (403, "denied secret", "HTTP 403", 1),
            (429, "secret", "HTTP 429", 8),
            (503, "secret", "HTTP 503", 1),
        ] {
            let mut calls = 0;
            let failure = release_response(
                "listing",
                "",
                Endpoint::Listing,
                || Duration::from_secs(600),
                |_, _| {
                    calls += 1;
                    let mut reply = Response::builder().status(status);
                    if status == 403 && requests == 8 {
                        reply = reply.header("Retry-After", "1");
                    }
                    Ok(reply.body(Body::builder().data(body)).unwrap())
                },
                |_| {},
            )
            .unwrap_err();
            assert_eq!(failure.observation_error(), expected);
            assert_eq!(calls, requests);
        }
        assert_eq!(
            Failure::interrupted().observation_error(),
            "GitHub connection interrupted"
        );
    }

    #[test]
    fn listing_quota_wait_must_fit_strictly_inside_the_deadline() {
        let error = release_response(
            "listing",
            "",
            Endpoint::Listing,
            || Duration::from_secs(5),
            |_, _| {
                Ok(Response::builder()
                    .status(429)
                    .header("Retry-After", "5")
                    .body(Body::builder().data("secret"))
                    .unwrap())
            },
            |_| panic!("unexpected quota retry"),
        )
        .unwrap_err();
        assert_eq!(error.status, Some(429));
        assert_eq!(
            error.observation_error(),
            "GitHub rate limit requires 5s beyond the remaining Release budget"
        );
        assert!(error.retry_catalog(0).is_none());
        assert_eq!(
            crate::observation::response(&json!(["read", error.observation_error(), "", 0])),
            Some(json!("propagate"))
        );
        assert_eq!(
            crate::observation::response(&json!([
                "read",
                Failure::http(429).observation_error(),
                "",
                0
            ])),
            Some(json!("quota"))
        );
    }

    #[test]
    fn truncated_denial_keeps_the_status_and_never_retries_a_catalog() {
        struct Cut;
        impl Read for Cut {
            fn read(&mut self, _: &mut [u8]) -> io::Result<usize> {
                Err(io::ErrorKind::UnexpectedEof.into())
            }
        }
        let error = release_get(
            "catalog",
            "",
            || Duration::from_secs(600),
            |_, _| {
                Ok(Response::builder()
                    .status(403)
                    .body(Body::builder().reader(Cut))
                    .unwrap())
            },
            |_| panic!("denial must not wait"),
        )
        .unwrap_err();
        assert_eq!(error.status, Some(403));
        assert!(error.retry_catalog(0).is_none());
    }

    #[test]
    fn only_api_denials_use_the_body_and_quota_can_outlast_one_attempt() {
        for authenticated in [false, true] {
            let mut waits = vec![];
            let mut calls = 0;
            let err = release_response(
                "release",
                "",
                if authenticated {
                    Endpoint::Api
                } else {
                    Endpoint::Blob
                },
                || Duration::from_secs(600),
                |_, timeout| {
                    assert_eq!(timeout, Duration::from_secs(120));
                    calls += 1;
                    let response = Response::builder().status(403);
                    Ok(match calls {
                        1 => response
                            .header("Retry-After", "150")
                            .body(Body::builder().data(""))
                            .unwrap(),
                        2 => response.body(Body::builder().data("rate limit")).unwrap(),
                        _ => response.body(Body::builder().data("denied")).unwrap(),
                    })
                },
                |d| waits.push(d.as_secs()),
            )
            .unwrap_err();
            assert_eq!(err.status, Some(403));
            assert_eq!(
                waits,
                if authenticated {
                    vec![150, 120]
                } else {
                    vec![150]
                }
            );
        }
        for status in [500, 502, 503, 504] {
            let error = Failure::http(status);
            assert_eq!(
                (0..5)
                    .filter_map(|i| error.retry_catalog(i))
                    .map(|d| d.as_secs())
                    .collect::<Vec<_>>(),
                [1, 2, 4]
            );
        }
        assert_eq!(
            Failure::interrupted().retry_catalog(0),
            Some(Duration::from_secs(1))
        );
        assert!(Failure::http(404).retry_catalog(0).is_none());
    }

    fn redirect(status: u16, location: &str) -> Response<&'static str> {
        Response::builder()
            .status(status)
            .header("Location", location)
            .body("")
            .unwrap()
    }
    #[test]
    fn signed_download_and_readback_retain_the_final_bytes_and_deadline() {
        for status in [301, 302, 303, 307, 308] {
            let start = https("https://blob.invalid/download?sig=first").unwrap();
            let mut calls = Vec::new();
            let mut deadline = REQUEST_TIMEOUT;
            let response = follow_get(start, false, |uri, with_auth, remaining| {
                assert!(!with_auth);
                assert!(remaining <= deadline);
                deadline = remaining;
                calls.push(uri.to_string());
                Ok(match calls.len() {
                    1 => redirect(status, "https://cdn.invalid/dir/blob?sig=next%2Fvalue"),
                    2 => redirect(status, "../file?sig=final%2Bvalue#section"),
                    3 => Response::new("payload"),
                    _ => panic!("unexpected GET"),
                })
            })
            .unwrap();
            assert_eq!(checked(response).unwrap(), "payload");
            assert_eq!(
                calls,
                [
                    "https://blob.invalid/download?sig=first",
                    "https://cdn.invalid/dir/blob?sig=next%2Fvalue",
                    "https://cdn.invalid/file?sig=final%2Bvalue"
                ]
            );
        }
    }
    #[test]
    fn inventory_authorization_cannot_return_after_an_origin_change() {
        for next in ["//new.invalid/x", "https://api.invalid:444/x"] {
            let mut auth = Vec::new();
            let initial = https("https://api.invalid/a").unwrap();
            let response = follow_get(initial, true, |_, allowed, _| {
                auth.push(allowed);
                Ok(match auth.len() {
                    1 => redirect(302, "https://API.invalid:443/b"),
                    2 => redirect(307, next),
                    3 => redirect(301, "https://api.invalid/c"),
                    4 => Response::new("data"),
                    _ => panic!("unexpected GET"),
                })
            })
            .unwrap();
            assert_eq!(auth, [true, true, false, false]);
            assert_eq!(checked(response).unwrap(), "data");
        }
    }
    #[test]
    fn unsafe_or_excessive_redirects_stop_before_the_next_request() {
        let initial = https("https://blob.invalid/x").unwrap();
        for target in [
            "http://other.invalid/x",
            "https://u:p@other.invalid/?sig=hidden",
        ] {
            let mut calls = 0;
            let failure = follow_get(initial.clone(), false, |_, _, _| {
                calls += 1;
                Ok(redirect(307, target))
            })
            .unwrap_err();
            assert_eq!(calls, 1);
            assert!(!failure.to_string().contains("hidden"));
        }
        let mut calls = 0;
        let looped = follow_get(initial, false, |_, _, _| {
            calls += 1;
            Ok(redirect(302, "/loop"))
        })
        .unwrap();
        assert_eq!(calls, 21);
        assert_eq!(checked(looped).unwrap_err().status, Some(302));
        // The upload and RPC paths check the initial response directly.
        assert_eq!(
            checked(redirect(307, "/write")).unwrap_err().status,
            Some(307)
        );
        assert_eq!(Http::new().agent.config().max_redirects(), 0);
    }
    #[test]
    fn delay_seconds_and_dates() {
        let now = SystemTime::UNIX_EPOCH + Duration::from_secs(600);
        assert_eq!(retry_after("0", now), Some(0));
        assert_eq!(retry_after("120", now), Some(120_000));
        assert_eq!(retry_after("121", now), Some(121_000));
        assert_eq!(
            retry_after("Thu, 01 Jan 1970 00:10:05 GMT", now),
            Some(5000)
        );
        assert_eq!(retry_after("Thu, 01 Jan 1970 00:00:05 GMT", now), Some(0));
        assert_eq!(retry_after("invalid", now), None);
    }
    #[test]
    fn rejects_non_https_and_local_credentials_without_logging_query() {
        for input in [
            "http://cache.invalid/w?sig=private",
            "https://name@cache.invalid/?sig=private",
            "https://a:b@cache.invalid",
            "/relative",
        ] {
            assert_eq!(
                https(input).unwrap_err().to_string(),
                "Invalid cache transport URL"
            );
        }
        assert!(https("https://cache.invalid/blob?sig=private").is_ok());
    }
}
