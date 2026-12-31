#![cfg(not(verus_keep_ghost))]
//! Drive the pinned ureq body decoder and Release resumption without a socket.
use super::{asset_transport::PreserveReset, release::Asset, transport::REPORT_RELEASE_REPO};
use sha2::{Digest, Sha256};
use std::{
    io::{self, ErrorKind},
    sync::atomic::{AtomicBool, Ordering},
    time::{Duration, Instant},
};
use ureq::{
    unversioned::{
        resolver::DefaultResolver,
        transport::{Buffers, ConnectionDetails, Connector, LazyBuffers, NextTimeout, Transport},
    },
    Agent, Error,
};

#[derive(Clone, Copy, Debug)]
enum Ending {
    Eof,
    Disconnect(ErrorKind),
    InvalidChunkSize,
    BadStatusLine,
}

#[derive(Debug)]
struct FakeConnector {
    started: AtomicBool,
    ending: Ending,
}

impl Connector for FakeConnector {
    type Out = Box<dyn Transport>;

    fn connect(
        &self,
        _: &ConnectionDetails<'_>,
        _: Option<()>,
    ) -> Result<Option<Self::Out>, Error> {
        // Only the first response supplies bytes. Each retry starts at the same offset.
        let resumed = self.started.swap(true, Ordering::Relaxed);
        let (status, length, prefix) = if resumed {
            ("206 Partial Content\r\nContent-Range: bytes 3-5/6", 3, "")
        } else {
            ("200 OK", 6, "123")
        };
        let reply = match self.ending {
            Ending::BadStatusLine => "HTTP/1.1200 OK\r\nContent-Length: 2\r\n\r\n{}".to_owned(),
            Ending::InvalidChunkSize => {
                let chunk = if resumed { "" } else { "3\r\n123\r\n" };
                format!("HTTP/1.1 {status}\r\nTransfer-Encoding: chunked\r\n\r\n{chunk}")
            }
            _ => format!("HTTP/1.1 {status}\r\nContent-Length: {length}\r\n\r\n{prefix}"),
        };
        Ok(Some(Box::new(FakeTransport {
            buffers: LazyBuffers::new(4096, 4096),
            reply: Some(reply),
            ending: self.ending,
        })))
    }
}

#[derive(Debug)]
struct FakeTransport {
    buffers: LazyBuffers,
    reply: Option<String>,
    ending: Ending,
}

impl Transport for FakeTransport {
    fn buffers(&mut self) -> &mut dyn Buffers {
        &mut self.buffers
    }

    fn transmit_output(&mut self, _: usize, _: NextTimeout) -> Result<(), Error> {
        Ok(())
    }

    fn await_input(&mut self, _: NextTimeout) -> Result<bool, Error> {
        // Deliver the fault on a separate read so ureq has already exposed the prefix.
        let reply = self.reply.take();
        let data = match reply.as_deref() {
            Some(response) => response.as_bytes(),
            None => match self.ending {
                Ending::Eof | Ending::BadStatusLine => return Ok(false),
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
}

fn response_agent(ending: Ending) -> Agent {
    let connector = FakeConnector {
        started: AtomicBool::new(false),
        ending,
    };
    Agent::with_parts(
        Agent::config_builder().proxy(None).build(),
        connector.chain(PreserveReset),
        DefaultResolver::default(),
    )
}

#[test]
fn malformed_catalog_status_fails_before_body_decoding() {
    let error = response_agent(Ending::BadStatusLine)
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
        let reply = response_agent(ending)
            .get("http://127.0.0.1/")
            .call()
            .unwrap();
        let error = super::transport::inherited_catalog(reply).unwrap_err();
        let disconnected = matches!(ending, Ending::Disconnect(_));
        assert_eq!(error.corrupt, !disconnected, "{ending:?}: {error:?}");
        assert_eq!(
            error.transfer_unavailable, disconnected,
            "{ending:?}: {error:?}"
        );
        assert!(!error.interrupted, "{ending:?}: {error:?}");
    }
}

#[test]
fn release_retries_preserve_socket_failures_and_reject_incomplete_framing() {
    let digest = format!("{:x}", Sha256::digest(b"123456"));
    let asset = Asset {
        repo: REPORT_RELEASE_REPO,
        id: 123,
        version: "lean-modules-older-report",
        name: "old.tar.gz-report",
        size: 6,
        sha: &digest,
    };
    for (ending, corrupt) in [
        (Ending::Eof, true),
        (Ending::Disconnect(ErrorKind::ConnectionReset), false),
        (Ending::Disconnect(ErrorKind::ConnectionAborted), false),
        (Ending::InvalidChunkSize, true),
    ] {
        let agent = response_agent(ending);
        let dest = tempfile::tempfile().unwrap();
        let mut calls = 0;
        let mut waits = 0;
        let error = asset
            .transfer(
                &dest,
                Instant::now() + Duration::from_secs(60),
                |request| {
                    let range = (calls > 0).then_some("bytes=3-5");
                    assert_eq!(request.range.as_deref(), range, "{ending:?}");
                    calls += 1;
                    let mut get = agent.get("http://127.0.0.1/");
                    if let Some(value) = range {
                        get = get.header("Range", value);
                    }
                    Ok(get.call().unwrap())
                },
                |_| {
                    assert_eq!(dest.metadata().unwrap().len(), 3, "{ending:?}");
                    waits += 1;
                },
            )
            .unwrap_err();
        assert_eq!((calls, waits), (5, 4), "{ending:?}: {error:?}");
        assert!(error.interrupted, "{ending:?}: {error:?}");
        assert_eq!(error.corrupt, corrupt, "{ending:?}: {error:?}");
        assert_eq!(dest.metadata().unwrap().len(), 0, "{ending:?}");
    }
}
