#![cfg(not(verus_keep_ghost))]
//! Drive the pinned ureq body decoder and Release resumption without a socket.
use super::{
    asset_transport::PreserveReset,
    base::{Checkpoints, Reader},
    release::{Asset, CompilerTransport},
    transport::{Endpoint, Failure, Http, REPORT_RELEASE_REPO},
};
use sha2::{Digest, Sha256};
use std::{
    collections::VecDeque,
    io::{self, ErrorKind},
    sync::{Arc, Mutex},
    time::{Duration, Instant},
};
use ureq::{
    config::Config,
    http::Uri,
    unversioned::{
        resolver::{ResolvedSocketAddrs, Resolver},
        transport::{Buffers, ConnectionDetails, Connector, LazyBuffers, NextTimeout, Transport},
    },
    Agent, Error,
};

#[derive(Clone, Copy, Debug)]
enum Ending {
    Eof,
    Disconnect(ErrorKind),
    InvalidChunkSize,
    TruncatedChunk,
    PartialSize,
    PartialTrailer,
    MissingTerminator,
    CleanShort,
    Complete,
    AtReadLimit,
    BadStatusLine,
}

#[derive(Clone, Debug)]
struct FakeConnector {
    replies: Arc<Mutex<VecDeque<FakeTransport>>>,
}

// The authenticated fallback must keep its real HTTPS origin. Resolve it
// locally without consulting DNS, then consume only scripted responses.
impl Resolver for FakeConnector {
    fn resolve(&self, _: &Uri, _: &Config, _: NextTimeout) -> Result<ResolvedSocketAddrs, Error> {
        let mut addrs = self.empty();
        addrs.push(([127, 0, 0, 1], 443).into());
        Ok(addrs)
    }
}

impl Connector for FakeConnector {
    type Out = Box<dyn Transport>;

    fn connect(
        &self,
        details: &ConnectionDetails<'_>,
        _: Option<()>,
    ) -> Result<Option<Self::Out>, Error> {
        let mut stream = self
            .replies
            .lock()
            .unwrap()
            .pop_front()
            .expect("unexpected HTTP retry");
        if let Some(expected) = &stream.expected {
            assert_eq!(details.uri.path_and_query().unwrap().as_str(), expected);
        }
        if details.uri.path() == "/progress"
            || details.uri.path() == "/repos/the-omega-institute/trureturing/actions/runs/71"
        {
            assert!(details.config.timeouts().global.unwrap() > Duration::from_secs(120));
        }
        stream.tls = details.needs_tls();
        Ok(Some(Box::new(stream)))
    }
}

#[derive(Debug)]
struct FakeTransport {
    expected: Option<String>,
    buffers: LazyBuffers,
    reply: Option<String>,
    ending: Ending,
    tls: bool,
}

const PARTIAL: &str = "206 Partial Content\r\nContent-Range: bytes 3-5/6";

fn response(status: &str, prefix: &str, ending: Ending) -> FakeTransport {
    let reply = match ending {
        Ending::Complete => format!(
            "HTTP/1.1 {status}\r\nContent-Length: {}\r\n\r\n{prefix}",
            prefix.len()
        ),
        Ending::AtReadLimit => format!(
            "HTTP/1.1 {status}\r\nContent-Length: 8193\r\n\r\n{}",
            "x".repeat(8192)
        ),
        Ending::PartialTrailer => format!(
            "HTTP/1.1 {status}\r\nTransfer-Encoding: chunked\r\n\r\n{:x}\r\n{prefix}\r\n0\r\nX-Test: v",prefix.len()),
        Ending::PartialSize => {
            format!("HTTP/1.1 {status}\r\nTransfer-Encoding: chunked\r\n\r\n3\r")
        }
        Ending::BadStatusLine => "HTTP/1.1200 OK\r\nContent-Length: 2\r\n\r\n{}".to_owned(),
        Ending::InvalidChunkSize
        | Ending::TruncatedChunk
        | Ending::MissingTerminator
        | Ending::CleanShort => {
            let chunk = match ending {
                Ending::TruncatedChunk => format!("6\r\n{prefix}"),
                _ if prefix.is_empty() => String::new(),
                _ => format!("{:x}\r\n{prefix}\r\n", prefix.len()),
            };
            let last = if matches!(ending, Ending::CleanShort) {
                "0\r\n\r\n"
            } else {
                ""
            };
            format!("HTTP/1.1 {status}\r\nTransfer-Encoding: chunked\r\n\r\n{chunk}{last}")
        }
        Ending::Eof | Ending::Disconnect(_) => {
            let length = if status == PARTIAL { 3 } else { 6 };
            format!("HTTP/1.1 {status}\r\nContent-Length: {length}\r\n\r\n{prefix}")
        }
    };
    FakeTransport {
        expected: None,
        buffers: LazyBuffers::new(32 * 1024, 4096),
        reply: Some(reply),
        ending,
        tls: false,
    }
}

impl Transport for FakeTransport {
    fn buffers(&mut self) -> &mut dyn Buffers {
        &mut self.buffers
    }

    fn transmit_output(&mut self, _: usize, _: NextTimeout) -> Result<(), Error> {
        Ok(())
    }

    fn await_input(&mut self, timeout: NextTimeout) -> Result<bool, Error> {
        assert!(*timeout.after <= Duration::from_secs(120));
        // Deliver the fault on a separate read so ureq has already exposed the prefix.
        let reply = self.reply.take();
        let data = match reply.as_deref() {
            Some(response) => response.as_bytes(),
            None => match self.ending {
                Ending::Eof
                | Ending::BadStatusLine
                | Ending::TruncatedChunk
                | Ending::MissingTerminator
                | Ending::CleanShort
                | Ending::PartialSize
                | Ending::PartialTrailer
                | Ending::Complete => return Ok(false),
                Ending::AtReadLimit => panic!("read past the 8192-byte error body limit"),
                Ending::Disconnect(kind) => return Err(Error::Io(io::Error::from(kind))),
                Ending::InvalidChunkSize => b"Z\r\n",
            },
        };
        self.buffers.input_append_buf()[..data.len()].copy_from_slice(data);
        self.buffers.input_appended(data.len());
        Ok(true)
    }

    fn is_open(&mut self) -> bool {
        self.reply.is_some()
    }

    fn is_tls(&self) -> bool {
        self.tls
    }
}

fn response_agent(replies: impl IntoIterator<Item = FakeTransport>) -> Agent {
    let connector = FakeConnector {
        replies: Arc::new(Mutex::new(replies.into_iter().collect())),
    };
    agent(connector)
}

pub(super) fn scripted(
    replies: impl IntoIterator<Item = (String, &'static str, serde_json::Value)>,
) -> (Reader, impl FnOnce()) {
    let replies = replies
        .into_iter()
        .map(|(path, status, payload)| {
            let mut stream = response(status, &payload.to_string(), Ending::Complete);
            stream.expected = Some(format!("/repos/{REPORT_RELEASE_REPO}/{path}"));
            stream
        })
        .collect();
    let replies = Arc::new(Mutex::new(replies));
    let http = Http::test_reader(agent(FakeConnector {
        replies: Arc::clone(&replies),
    }));
    (Reader::test_physical(http), move || {
        assert!(
            replies.lock().unwrap().is_empty(),
            "unconsumed compiler requests"
        )
    })
}

fn agent(connector: FakeConnector) -> Agent {
    Agent::with_parts(
        Agent::config_builder()
            .proxy(None)
            .max_redirects(0)
            .http_status_as_error(false)
            .build(),
        connector.clone().chain(PreserveReset),
        connector,
    )
}

#[test]
fn malformed_catalog_status_fails_before_body_decoding() {
    let error = response_agent([response("200 OK", "", Ending::BadStatusLine)])
        .get("http://127.0.0.1/")
        .call()
        .unwrap_err();
    assert!(matches!(error, Error::Protocol(_)), "{error:?}");
    let error = super::transport::catalog_error(error);
    assert!(error.transfer_unavailable && !error.interrupted && !error.corrupt);
}

#[test]
fn inherited_catalog_rejects_invalid_framing_but_allows_socket_fallback() {
    for ending in [
        Ending::Eof,
        Ending::Disconnect(ErrorKind::ConnectionReset),
        Ending::Disconnect(ErrorKind::ConnectionAborted),
        Ending::InvalidChunkSize,
    ] {
        let reply = response_agent([response("200 OK", "123", ending)])
            .get("http://127.0.0.1/")
            .call()
            .unwrap();
        let error = super::transport::inherited_catalog(reply).unwrap_err();
        let disconnected = matches!(ending, Ending::Disconnect(_));
        assert_eq!(error.corrupt, !disconnected, "{ending:?}: {error:?}");
        assert_eq!(error.catalog_framing, !disconnected, "{ending:?}");
        assert_eq!(error.retry_catalog(0), None, "{ending:?}");
        assert_eq!(
            error.transfer_unavailable, disconnected,
            "{ending:?}: {error:?}"
        );
        assert!(!error.interrupted, "{ending:?}: {error:?}");
    }
}

const RELEASE: &str = "releases/tags/lean-modules-older-report";

fn catalog_failure(path: &str, endpoint: Endpoint, status: u16, ending: Ending) -> Failure {
    let http = Http::test_reader(response_agent([response(
        &format!("{status} Test"),
        "123",
        ending,
    )]));
    http.catalog(
        &format!("http://127.0.0.1/{path}"),
        "Bearer offline-fixture",
        endpoint,
    )
    .unwrap_err()
}

#[test]
fn inherited_discovery_only_reports_interruptions_before_headers() {
    use super::warm_session::observation;
    let opening = catalog_failure(RELEASE, Endpoint::WorkerCatalog, 200, Ending::BadStatusLine);
    assert_eq!(
        observation(b"coordinate", Err(opening.into())).unwrap(),
        serde_json::json!(["read-error", "GitHub connection interrupted"])
    );
    for status in [200, 408, 503] {
        for kind in [ErrorKind::ConnectionReset, ErrorKind::TimedOut] {
            let body = catalog_failure(
                RELEASE,
                Endpoint::WorkerCatalog,
                status,
                Ending::Disconnect(kind),
            );
            assert!(observation(b"coordinate", Err(body.into())).is_err());
        }
    }
}

#[test]
fn worker_catalog_reads_framing_before_treating_errors_as_misses_or_retries() {
    for status in [302, 404, 503, 403] {
        for ending in [Ending::InvalidChunkSize, Ending::TruncatedChunk] {
            let e = catalog_failure(RELEASE, Endpoint::WorkerCatalog, status, ending);
            assert!(e.catalog_framing, "{status} {ending:?}: {e:?}");
            assert_ne!(e.status, Some(404), "{status} {ending:?}: {e:?}");
            assert_eq!(e.retry_catalog(0), None, "{status} {ending:?}: {e:?}");
        }
    }
}

#[test]
fn worker_catalog_keeps_not_found_within_the_error_body_budget() {
    // The last response promises one more byte than the diagnostic reader may consume.
    for ending in [Ending::Complete, Ending::Eof, Ending::AtReadLimit] {
        let e = catalog_failure(RELEASE, Endpoint::WorkerCatalog, 404, ending);
        assert_eq!(e.status, Some(404), "{ending:?}: {e:?}");
        assert!(!e.catalog_framing, "{ending:?}: {e:?}");
        assert_eq!(e.retry_catalog(0), None, "{ending:?}: {e:?}");
    }
}

#[test]
fn only_worker_release_metadata_requires_complete_response_framing() {
    for ending in [
        Ending::InvalidChunkSize,
        Ending::TruncatedChunk,
        Ending::Eof,
    ] {
        for path in [
            "branches/dev",
            "git/ref/heads/lean-modules-published-report",
        ] {
            let e = catalog_failure(path, Endpoint::Api, 200, ending);
            assert!(!e.catalog_framing, "{path} {ending:?}: {e:?}");
        }
        let e = catalog_failure(RELEASE, Endpoint::WorkerCatalog, 200, ending);
        assert!(e.catalog_framing, "{ending:?}: {e:?}");
        assert_eq!(e.retry_catalog(0), None, "{ending:?}: {e:?}");
    }
}

fn asset<'a>(name: &'a str, digest: &'a str) -> Asset<'a> {
    Asset {
        repo: REPORT_RELEASE_REPO,
        compiler: None,
        id: 123,
        version: "lean-modules-older-report",
        name,
        size: 6,
        sha: digest,
    }
}

#[test]
fn current_reuse_rejects_truncated_volume_lists_without_a_compiler_reader() {
    for ending in [Ending::Eof, Ending::TruncatedChunk] {
        let mut reader = Reader::test_worker(Http::test_reader(response_agent([response(
            "200 OK", "[]", ending,
        )])));
        reader.reuse_catalogs();
        let error = reader.volumes("lean-modules-pinned-report").unwrap_err();
        assert!(error.downcast_ref::<Failure>().unwrap().catalog_framing);
        assert!(super::reuse_restore::fatal(&*error));
        assert_eq!(reader.compiler_summary(), None);
    }
    let mut reader = Reader::test_worker(Http::test_reader(response_agent([response(
        "200 OK",
        "[]",
        Ending::Complete,
    )])));
    reader.reuse_catalogs();
    assert_eq!(
        reader.volumes("lean-modules-pinned-report").unwrap(),
        serde_json::json!([])
    );
}

#[test]
fn physical_matching_refs_check_error_framing_without_a_tag_retry() {
    for (ending, framed) in [(Ending::TruncatedChunk, true), (Ending::Complete, false)] {
        let reader = Reader::test_physical(Http::test_reader(response_agent([response(
            "503 Service Unavailable",
            "abc",
            ending,
        )])));
        assert_eq!(reader.compiler_summary(), None);
        let error = reader.volumes("lean-modules-pinned").unwrap_err();
        let failure = error.downcast_ref::<Failure>().unwrap();
        assert_eq!(failure.catalog_framing, framed);
        assert_eq!(failure.status, (!framed).then_some(503));
        assert_eq!(super::compiler_error(error.as_ref()).0, !framed);
        assert_eq!(
            reader.compiler_summary().as_deref(),
            Some(r#"Report Release transport {"api_get": 1}"#),
        );
    }
}

const SIGNED: &str = "302 Found\r\nLocation: https://release-assets.githubusercontent.com/content";

#[test]
fn physical_reads_count_api_calls_redirects_cached_payloads_and_delivered_bytes() {
    let tag = "lean-modules-pinned";
    let content = r#"{"n":1}"#;
    let reader = Reader::test_physical(Http::test_reader(response_agent([
        response("200 OK", "[]", Ending::Complete),
        response(
            "200 OK",
            r#"{"id":7,"tag_name":"lean-modules-pinned","draft":false,"prerelease":false,"assets":[]}"#,
            Ending::Complete,
        ),
        response(SIGNED, "", Ending::Complete),
        response("200 OK", content, Ending::Complete),
        response("200 OK", content, Ending::Complete),
    ])));
    assert_eq!(reader.volumes(tag).unwrap(), serde_json::json!([]));
    assert!(reader.compiler_assets(tag).unwrap().is_empty());
    let name = "split-a.json";
    let row = serde_json::json!({
        "name":name, "state":"uploaded", "id":123, "size":content.len(),
        "digest":format!("sha256:{:x}", Sha256::digest(content.as_bytes())),
    });
    for _ in 0..2 {
        assert_eq!(reader.compiler_split(tag, name, &row).unwrap()["n"], 1);
    }
    assert_eq!(
        reader.compiler_summary().as_deref(),
        Some(
            r#"Report Release transport {"api_get": 2, "asset_bytes_read": 14, "asset_payload_get": 2, "asset_redirect_get": 1}"#
        ),
    );
}

#[test]
fn physical_eighth_quota_denial_switches_origin_without_counting_quota_retries() {
    let digest = format!("{:x}", Sha256::digest(b"123456"));
    for signed in [false, true] {
        let compiler = CompilerTransport::default();
        let checkpoint = Asset {
            compiler: Some(&compiler),
            ..asset("split-a.json", &digest)
        };
        let redirect = || response(SIGNED, "", Ending::Complete);
        let mut replies = Vec::new();
        if signed {
            replies.push(redirect());
        }
        replies.extend(
            (0..8).map(|_| response("403 Forbidden\r\nRetry-After: 1", "", Ending::Complete)),
        );
        if signed {
            replies.push(redirect());
        }
        replies.push(response("200 OK", "123456", Ending::Complete));
        let http = Http::test_reader(response_agent(replies));
        let deadline = Instant::now() + Duration::from_secs(300);
        let mut requests = Vec::new();
        let mut waits = Vec::new();
        checkpoint
            .transfer(
                &tempfile::tempfile().unwrap(),
                deadline,
                |req| {
                    requests.push((
                        req.api,
                        req.refresh,
                        req.url.contains("githubusercontent.com"),
                    ));
                    http.asset_request_with_wait(req, deadline, "Bearer offline-fixture", |delay| {
                        waits.push(delay.as_secs())
                    })
                },
                |_| panic!("unexpected outer retry"),
            )
            .unwrap();
        assert_eq!(waits, [1; 7]);
        if signed {
            assert_eq!(
                requests,
                [
                    (false, false, false),
                    (false, false, true),
                    (false, true, false),
                    (false, false, true),
                ]
            );
            assert_eq!(
                compiler.summary().as_deref(),
                Some(
                    r#"Report Release transport {"asset_bytes_read": 6, "asset_payload_get": 2, "asset_redirect_get": 2}"#
                ),
            );
        } else {
            assert_eq!(requests, [(false, false, false), (true, false, false)]);
            assert_eq!(
                compiler.summary().as_deref(),
                Some(
                    r#"Report Release transport {"asset_bytes_read": 6, "asset_redirect_get": 2}"#
                ),
            );
        }
    }
}

#[test]
fn physical_quota_deadline_and_invalid_headers_do_not_switch_origin_or_refresh() {
    let digest = "d".repeat(64);
    for (signed, after) in [
        (false, "1000"),
        (true, "1000"),
        (false, "bad"),
        (true, "bad"),
    ] {
        let compiler = CompilerTransport::default();
        let checkpoint = Asset {
            compiler: Some(&compiler),
            ..asset("split-a.json", &digest)
        };
        let mut replies = Vec::new();
        if signed {
            replies.push(response(SIGNED, "", Ending::Complete));
        }
        replies.push(response(
            &format!("403 Forbidden\r\nRetry-After: {after}"),
            "",
            Ending::Complete,
        ));
        let http = Http::test_reader(response_agent(replies));
        let deadline = Instant::now() + Duration::from_secs(300);
        let failure = checkpoint
            .transfer(
                &tempfile::tempfile().unwrap(),
                deadline,
                |req| {
                    http.asset_request_with_wait(req, deadline, "Bearer offline-fixture", |_| {
                        panic!("unexpected quota wait")
                    })
                },
                |_| panic!("unexpected outer retry"),
            )
            .unwrap_err();
        assert_eq!(failure.status, (after == "1000").then_some(403));
        assert_eq!(failure.quota_deadline, after == "1000");
        if after == "bad" {
            assert_eq!(failure.to_string(), "invalid GitHub rate limit header");
        }
    }
}

#[test]
fn physical_manifest_exhausted_short_body_cannot_restart_discovery() {
    let sha = "d".repeat(64);
    let first = "206 Partial Content\r\nContent-Range: bytes 0-5/6";
    let deadline = Instant::now() + Duration::from_secs(300);
    for ending in [Ending::CleanShort, Ending::Eof] {
        let compiler = CompilerTransport::default();
        let checkpoint = Asset {
            compiler: Some(&compiler),
            ..asset("compiler-shard-test.tar.gz", &sha)
        };
        let replies = std::iter::once(response(first, "123", ending))
            .chain((0..4).map(|_| response(PARTIAL, "", ending)));
        let http = Http::test_reader(response_agent(replies));
        let mut ranges = Vec::new();
        let mut delays = Vec::new();
        let failure = checkpoint
            .origin(
                deadline,
                |req| {
                    ranges.push(req.range.clone().unwrap());
                    http.asset_request(req, deadline, "Bearer offline-fixture")
                },
                |delay| delays.push(delay.as_secs()),
            )
            .unwrap_err();
        assert_eq!(
            ranges,
            [
                "bytes=0-5",
                "bytes=3-5",
                "bytes=3-5",
                "bytes=3-5",
                "bytes=3-5"
            ]
        );
        assert_eq!(delays, [1, 2, 4, 8]);
        assert_eq!(
            compiler.summary().as_deref(),
            Some(r#"Report Release transport {"asset_bytes_read": 3, "asset_redirect_get": 5}"#),
        );
        assert_eq!(
            super::compiler_error(&failure),
            (false, "truncated Release asset".to_owned())
        );
    }
}

#[test]
fn physical_requests_only_signal_connection_interruptions_before_headers() {
    let digest = "a".repeat(64);
    let deadline = Instant::now() + Duration::from_secs(300);
    for (ending, retry) in [
        (Ending::BadStatusLine, true),
        (Ending::Disconnect(ErrorKind::ConnectionReset), false),
    ] {
        let http = Http::test_reader(response_agent((0..5).map(|_| {
            response(
                "206 Partial Content\r\nContent-Range: bytes 0-5/6",
                "",
                ending,
            )
        })));
        let mut delays = Vec::new();
        let failure = asset("compiler-shard-test.tar.gz", &digest)
            .origin(
                deadline,
                |req| http.asset_request(req, deadline, "Bearer offline-fixture"),
                |delay| delays.push(delay.as_secs()),
            )
            .unwrap_err();
        assert_eq!(delays, [1, 2, 4, 8]);
        let (resume, message) = super::compiler_error(&failure);
        assert_eq!(resume, retry, "{ending:?}");
        if resume {
            assert_eq!(message, "GitHub connection interrupted");
        }
    }
}

fn exhausted_transfer(name: &str, ending: Ending, committed: u64) -> Failure {
    let digest = format!("{:x}", Sha256::digest(b"123456"));
    // All retries must resume exactly at the last committed byte.
    let replies = (0..5).map(|attempt| {
        if attempt == 0 || committed == 0 {
            response("200 OK", "123", ending)
        } else {
            response(PARTIAL, "", ending)
        }
    });
    let http = Http::test_reader(response_agent(replies));
    let dest = tempfile::tempfile().unwrap();
    let deadline = Instant::now() + Duration::from_secs(60);
    let mut calls = 0;
    let mut waits = 0;
    let error = asset(name, &digest)
        .transfer(
            &dest,
            deadline,
            |request| {
                let range = (calls > 0 && committed > 0).then_some("bytes=3-5");
                assert_eq!(request.range.as_deref(), range, "{ending:?}");
                calls += 1;
                http.asset_request(request, deadline, "Bearer offline-fixture")
            },
            |_| {
                assert_eq!(dest.metadata().unwrap().len(), committed, "{ending:?}");
                waits += 1;
            },
        )
        .unwrap_err();
    assert_eq!((calls, waits), (5, 4), "{ending:?}: {error:?}");
    assert_eq!(dest.metadata().unwrap().len(), 0, "{ending:?}");
    error
}

#[test]
fn release_retries_preserve_socket_failures_and_reject_incomplete_framing() {
    for (ending, committed, corrupt) in [
        (Ending::Eof, 3, true),
        (Ending::Disconnect(ErrorKind::ConnectionReset), 3, false),
        (Ending::Disconnect(ErrorKind::ConnectionAborted), 3, false),
        (Ending::InvalidChunkSize, 3, true),
    ] {
        let error = exhausted_transfer("old.tar.gz-report", ending, committed);
        assert!(error.interrupted, "{ending:?}: {error:?}");
        assert_eq!(error.corrupt, corrupt, "{ending:?}: {error:?}");
    }
}

#[test]
fn index_retries_distinguish_chunk_errors_from_short_reads() {
    for (ending, committed, hard) in [
        (Ending::InvalidChunkSize, 0, true),
        (Ending::TruncatedChunk, 0, true),
        (Ending::Eof, 3, false),
        (Ending::CleanShort, 3, false),
        (Ending::Disconnect(ErrorKind::ConnectionReset), 0, false),
        (Ending::Disconnect(ErrorKind::ConnectionAborted), 0, false),
    ] {
        let e = exhausted_transfer("index.json", ending, committed);
        assert_eq!(e.catalog_framing, hard, "{ending:?}: {e:?}");
    }
}

fn recover_index(replies: impl IntoIterator<Item = FakeTransport>, expected_api: &[bool]) {
    use std::os::unix::fs::FileExt;
    let http = Http::test_reader(response_agent(replies));
    let digest = format!("{:x}", Sha256::digest(b"123456"));
    let dest = tempfile::tempfile().unwrap();
    let deadline = Instant::now() + Duration::from_secs(60);
    let mut requests = Vec::new();
    let mut waits = 0;
    asset("index.json", &digest)
        .transfer(
            &dest,
            deadline,
            |request| {
                assert_eq!(request.range, None);
                requests.push(request.api);
                let reply = http.asset_request(request, deadline, "Bearer offline-fixture");
                if let Err(e) = &reply {
                    if requests.len() == 1 {
                        assert_eq!(e.status, Some(404));
                    } else {
                        assert!(e.interrupted, "{e:?}");
                    }
                }
                reply
            },
            |_| {
                assert_eq!(dest.metadata().unwrap().len(), 0);
                waits += 1;
            },
        )
        .unwrap();
    assert_eq!(requests.as_slice(), expected_api);
    assert_eq!(waits, 1);
    assert_eq!(dest.metadata().unwrap().len(), 6);
    let mut payload = [0; 6];
    dest.read_exact_at(&mut payload, 0).unwrap();
    assert_eq!(&payload, b"123456");
}

#[test]
fn full_index_payload_requires_a_valid_final_chunk_before_commit() {
    // Even a matching SHA-256 and all six data bytes cannot commit an
    // unterminated chunked response. The retry must not send bytes=6-5.
    for ending in [Ending::InvalidChunkSize, Ending::MissingTerminator] {
        recover_index(
            [
                response("200 OK", "123456", ending),
                response("200 OK", "123456", Ending::Complete),
            ],
            &[false, false],
        );
    }
}

#[test]
fn authenticated_asset_retries_a_broken_error_body_while_metadata_fails_immediately() {
    for ending in [Ending::InvalidChunkSize, Ending::TruncatedChunk] {
        let failure = catalog_failure(RELEASE, Endpoint::WorkerCatalog, 404, ending);
        assert!(
            failure.catalog_framing && !failure.interrupted,
            "{failure:?}"
        );
        assert_eq!(failure.retry_catalog(0), None);
        recover_index(
            [
                // A public miss sends this request to the authenticated asset API.
                response("404 Not Found", "", Ending::Complete),
                response("503 Service Unavailable", "123", ending),
                response("200 OK", "123456", Ending::Complete),
            ],
            &[false, true, false],
        );
    }
}

#[test]
fn worker_catalog_stops_at_the_last_diagnostic_byte() {
    for size in [8191, 8192] {
        let mut reply = response("404 Not Found", "", Ending::AtReadLimit);
        reply.reply = Some(format!(
            "HTTP/1.1 404 Not Found\r\nTransfer-Encoding: chunked\r\n\r\n{size:x}\r\n{}XX\r\n",
            "x".repeat(size)
        ));
        let http = Http::test_reader(response_agent([reply]));
        let error = http
            .catalog(
                &format!("http://127.0.0.1/{RELEASE}"),
                "Bearer offline-fixture",
                Endpoint::WorkerCatalog,
            )
            .unwrap_err();
        assert_eq!(error.catalog_framing, size < 8192, "{size}: {error:?}");
        assert_eq!(error.status == Some(404), size == 8192);
    }
}

#[test]
fn authenticated_error_socket_retries_without_a_partial_commit() {
    for kind in [
        ErrorKind::ConnectionReset,
        ErrorKind::ConnectionAborted,
        ErrorKind::TimedOut,
    ] {
        recover_index(
            [
                response("404 Not Found", "", Ending::Complete),
                response("503 Service Unavailable", "123", Ending::Disconnect(kind)),
                response("200 OK", "123456", Ending::Complete),
            ],
            &[false, true, false],
        );
    }
}

#[test]
fn bounded_diagnostic_allows_a_long_trailer_after_a_short_message() {
    let mut reply = response("404 Not Found", "", Ending::AtReadLimit);
    reply.reply = Some(format!(
        "HTTP/1.1 404 Not Found\r\nTransfer-Encoding: chunked\r\n\r\n1fff\r\n{}\r\n0\r\nDigest: {}\r\n\r\n",
        "x".repeat(8191), "a".repeat(9216)
    ));
    let http = Http::test_reader(response_agent([reply]));
    let e = http
        .catalog(
            &format!("http://127.0.0.1/{RELEASE}"),
            "Bearer offline-fixture",
            Endpoint::WorkerCatalog,
        )
        .unwrap_err();
    assert_eq!(e.status, Some(404), "{e:?}");
}

#[test]
fn header_probe_resumes_at_streamed_prefix_after_chunk_loss() {
    let first = "206 Partial Content\r\nContent-Range: bytes 0-74/128";
    let rest = "206 Partial Content\r\nContent-Range: bytes 37-74/128";
    let http = Http::test_reader(response_agent([
        response(first, &"a".repeat(37), Ending::MissingTerminator),
        response(rest, &"b".repeat(38), Ending::Complete),
    ]));
    let deadline = Instant::now() + Duration::from_secs(300);
    let mut ranges = Vec::new();
    let header = Asset {
        size: 128,
        ..asset("prior.tar.gz-report", &"a".repeat(64))
    }
    .header(
        deadline,
        |req| {
            ranges.push(req.range.clone().unwrap());
            http.asset_request(req, deadline, "Bearer offline-fixture")
        },
        |_| {},
    )
    .unwrap();
    assert_eq!(ranges, ["bytes=0-74", "bytes=37-74"]);
    assert_eq!(&header[..37], &[b'a'; 37]);
    assert_eq!(&header[37..], &[b'b'; 38]);
}

#[test]
fn parent_observation_rejects_truncated_rate_limits_before_retry() {
    let http = Http::test_reader(response_agent([response(
        "429 Too Many Requests\r\nRetry-After: 1",
        "abc",
        Ending::TruncatedChunk,
    )]));
    let error = http
        .worker_parent(71, "Bearer offline-fixture")
        .unwrap_err();
    assert!(error.catalog_framing, "{error:?}");
    assert_eq!(error.retry_catalog(0), None);
}

#[test]
fn ongoing_progress_outlives_one_idle_interval() {
    let http = Http::test_reader(response_agent([response("200 OK", "{}", Ending::Complete)]));
    assert!(http
        .catalog(
            "http://127.0.0.1/progress",
            "Bearer offline-fixture",
            Endpoint::WorkerCatalog
        )
        .is_ok());
}

#[test]
fn incomplete_size_line_is_a_framing_failure() {
    for status in [200, 404] {
        let e = catalog_failure(
            RELEASE,
            Endpoint::WorkerCatalog,
            status,
            Ending::PartialSize,
        );
        assert!(e.catalog_framing, "{status}: {e:?}");
    }
}

#[test]
fn index_cannot_fall_back_after_repeated_incomplete_size_lines() {
    let e = exhausted_transfer("index.json", Ending::PartialSize, 0);
    assert!(e.catalog_framing, "{e:?}");
}

#[test]
fn inherited_asset_resumes_streamed_prefix_after_socket_reset() {
    let http = Http::test_reader(response_agent([
        response(
            "200 OK",
            "123",
            Ending::Disconnect(ErrorKind::ConnectionReset),
        ),
        response(PARTIAL, "456", Ending::Complete),
    ]));
    let digest = format!("{:x}", Sha256::digest(b"123456"));
    let dest = tempfile::tempfile().unwrap();
    let deadline = Instant::now() + Duration::from_secs(60);
    let mut ranges = Vec::new();
    asset("old.tar.gz-report", &digest)
        .transfer(
            &dest,
            deadline,
            |req| {
                ranges.push(req.range.clone());
                http.asset_request(req, deadline, "Bearer offline-fixture")
            },
            |_| assert_eq!(dest.metadata().unwrap().len(), 3),
        )
        .unwrap();
    assert_eq!(ranges, [None, Some("bytes=3-5".to_owned())]);
    assert_eq!(dest.metadata().unwrap().len(), 6);
}

#[test]
fn a_truncated_trailer_after_the_zero_chunk_does_not_invalidate_the_body() {
    recover_index(
        [
            response("200 OK", "123456", Ending::MissingTerminator),
            response("200 OK", "123456", Ending::PartialTrailer),
        ],
        &[false, false],
    );
    let error = catalog_failure(
        RELEASE,
        Endpoint::WorkerCatalog,
        404,
        Ending::PartialTrailer,
    );
    assert_eq!(error.status, Some(404), "{error:?}");
    let reply = response_agent([response("200 OK", "123", Ending::PartialTrailer)])
        .get("http://127.0.0.1/")
        .call()
        .unwrap();
    assert_eq!(super::transport::inherited_catalog(reply).unwrap(), 123);
}

#[test]
fn inherited_shard_checks_the_last_chunk_before_committing_its_final_bytes() {
    let http = Http::test_reader(response_agent([
        response("200 OK", "123456", Ending::MissingTerminator),
        response("200 OK", "123456", Ending::PartialTrailer),
    ]));
    let digest = format!("{:x}", Sha256::digest(b"123456"));
    let dest = tempfile::tempfile().unwrap();
    let deadline = Instant::now() + Duration::from_secs(60);
    let mut calls = 0;
    asset("old.tar.gz-report", &digest)
        .transfer(
            &dest,
            deadline,
            |req| {
                calls += 1;
                assert_eq!(req.range, None);
                http.asset_request(req, deadline, "Bearer offline-fixture")
            },
            |_| assert_eq!(dest.metadata().unwrap().len(), 0),
        )
        .unwrap();
    assert_eq!(calls, 2);
    assert_eq!(dest.metadata().unwrap().len(), 6);
}

#[test]
fn trailer_limits_match_for_tls_and_normal_eof() {
    for body in [1, 8191] {
        for line in [65535, 65536, 65537, 131072] {
            for suffix in ["", "\n", "\r\n"] {
                for end in [Ending::Eof, Ending::Disconnect(ErrorKind::UnexpectedEof)] {
                    let mut reply = response("404 Not Found", "", end);
                    reply.buffers = LazyBuffers::new(256 * 1024, 4096);
                    let trailer = "y".repeat(line - 3 - suffix.len());
                    reply.reply = Some(format!(
                        "HTTP/1.1 404 Not Found\r\nTransfer-Encoding: chunked\r\n\r\n{body:x}\r\n{}\r\n0\r\nX: {trailer}{suffix}",
                        "x".repeat(body),
                    ));
                    let http = Http::test_reader(response_agent([reply]));
                    let error = http
                        .catalog(
                            &format!("http://127.0.0.1/{RELEASE}"),
                            "Bearer offline-fixture",
                            Endpoint::WorkerCatalog,
                        )
                        .unwrap_err();
                    let case = format!("{body}/{line}/{suffix:?}/{end:?}: {error:?}");
                    assert_eq!(error.catalog_framing, line > 65536, "{case}");
                    assert_eq!(error.status == Some(404), line <= 65536, "{case}");
                }
            }
        }
    }
}

#[test]
fn worker_catalog_limits_each_trailer_line_separately() {
    for code in [200, 404] {
        for end in [Ending::Eof, Ending::Disconnect(ErrorKind::UnexpectedEof)] {
            for (trailer, valid) in [
                ("x".repeat(65537), false),
                (format!("{}\r\n\r\n", "x".repeat(65535)), false),
                (format!("{}\r\n\r\n", "x".repeat(65534)), true),
                (
                    format!("{}\n{}\n\r\n", "x".repeat(40000), "y".repeat(40000)),
                    true,
                ),
                (
                    format!("{}\n{}\n", "x".repeat(40000), "y".repeat(40000)),
                    true,
                ),
            ] {
                let mut reply = response("200 OK", "", end);
                reply.buffers = LazyBuffers::new(256 * 1024, 4096);
                reply.reply = Some(format!(
                    "HTTP/1.1 {code} Reply\r\nTransfer-Encoding: chunked\r\n\r\n3\r\n123\r\n0\r\n{trailer}"
                ));
                let http = Http::test_reader(response_agent([reply]));
                let result = http.catalog(
                    &format!("http://127.0.0.1/{RELEASE}"),
                    "Bearer offline-fixture",
                    Endpoint::WorkerCatalog,
                );
                if !valid {
                    assert!(result.unwrap_err().catalog_framing);
                } else if code == 200 {
                    assert_eq!(result.unwrap(), 123);
                } else {
                    assert_eq!(result.unwrap_err().status, Some(404));
                }
            }
        }
    }
}

#[test]
fn worker_chunk_extensions_are_not_sizes_or_trailers() {
    for code in [200, 404] {
        for (chunks, valid) in [
            ("3\r\n123\r\n+0\r\n\r\n".to_owned(), true),
            ("+3;trace=ok\r\n123\r\n0\r\n\r\n".to_owned(), true),
            ("3\r\n123\r\n+\r\n\r\n".to_owned(), false),
            ("3\r\n123\r\né\r\n\r\n".to_owned(), false),
            (
                "3;trace=0123456789abcdef\r\n123\r\n0;sig=0123456789abcdef\r\n\r\n".to_owned(),
                true,
            ),
            (
                format!("3\r\n123\r\n{}\n0\r\n\r\n", "z".repeat(65535)),
                false,
            ),
            (format!("3;{}\r\n123\r\n0\r\n\r\n", "x".repeat(65532)), true),
            (
                format!("3;{}\r\n123\r\n0\r\n\r\n", "x".repeat(65533)),
                false,
            ),
        ] {
            let mut reply = response("200 OK", "", Ending::Eof);
            reply.buffers = LazyBuffers::new(128 * 1024, 4096);
            reply.reply = Some(format!(
                "HTTP/1.1 {code} Reply\r\nTransfer-Encoding: chunked\r\n\r\n{chunks}"
            ));
            let http = Http::test_reader(response_agent([reply]));
            let result = http.catalog(
                &format!("http://127.0.0.1/{RELEASE}"),
                "Bearer offline-fixture",
                Endpoint::WorkerCatalog,
            );
            if !valid {
                assert!(result.unwrap_err().catalog_framing);
            } else if code == 200 {
                assert_eq!(result.unwrap(), 123);
            } else {
                assert_eq!(result.unwrap_err().status, Some(404));
            }
        }
    }
}
