#![cfg(not(verus_keep_ghost))]
//! HTTP boundary for the Report cache. Blob requests carry no GitHub headers.
use super::{retry_ms, Phase};
use serde_json::{json, Value};
use std::{
    env, fmt,
    io::{self, Read},
    sync::atomic::{AtomicUsize, Ordering::Relaxed},
    thread,
    time::{Duration, SystemTime},
};
use ureq::{
    http::{Response, Uri},
    Agent, Body, SendBody,
};

#[derive(Clone, Debug)]
pub(super) struct Failure {
    pub status: Option<u16>,
    interrupted: bool,
    delay: Option<u64>,
    exhausted: bool,
    category: &'static str,
}
impl Failure {
    #[cfg(test)]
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
            delay: None,
            exhausted: false,
            category,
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
    fn interrupted() -> Self {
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
            _ => Self::invalid("cache I/O failed"),
        }
    }
}
pub(super) type Result<T> = std::result::Result<T, Failure>;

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
    fn wait(&self, delay: u64) {
        thread::sleep(Duration::from_millis(delay))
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

fn checked(reply: std::result::Result<Response<Body>, ureq::Error>) -> Result<Body> {
    let response = reply.map_err(|_| Failure::interrupted())?;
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

fn decoded(reply: std::result::Result<Response<Body>, ureq::Error>) -> Result<Value> {
    let mut bytes = Vec::new();
    checked(reply)?.into_reader().read_to_end(&mut bytes)?;
    serde_json::from_slice(&bytes).map_err(|_| Failure::invalid("invalid cache response"))
}

pub(super) struct Http {
    agent: Agent,
    requests: [AtomicUsize; 4],
}
impl Http {
    pub(super) fn new() -> Self {
        let agent = Agent::config_builder()
            .https_only(true)
            .max_redirects(0)
            .http_status_as_error(false)
            .timeout_global(Some(Duration::from_secs(45)))
            .build()
            .new_agent();
        Self {
            agent,
            requests: Default::default(),
        }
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
    fn page(&self, prefix: &str, page: u64) -> Result<Value> {
        // Prefixes have already passed the family and digest parser.
        self.requests[0].fetch_add(1, Relaxed);
        let url=format!("https://api.github.com/repos/the-omega-institute/trureturing/actions/caches?ref=refs%2Fheads%2Fdev&key={prefix}&per_page=100&sort=created_at&direction=desc&page={page}");
        decoded(
            self.agent
                .get(&url)
                .header("Authorization", auth("GH_TOKEN")?)
                .header("Accept", "application/vnd.github+json")
                .call(),
        )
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
                .header("Authorization", auth("ACTIONS_RUNTIME_TOKEN")?)
                .content_type("application/json")
                .send(args.to_string().as_bytes()),
        )
    }
    fn get(&self, url: &str) -> Result<Box<dyn Read>> {
        let uri = https(url)?;
        self.requests[2].fetch_add(1, Relaxed);
        Ok(Box::new(checked(self.agent.get(uri).call())?.into_reader()))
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
                .send(SendBody::from_reader(data)),
        )?;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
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
