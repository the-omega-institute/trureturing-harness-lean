//! Preserve a broken socket across ureq's response framing. A reset can
//! leave a group for a rebuild. A complete response with too few bytes
//! must still fail after the last range request.
#![cfg(not(verus_keep_ghost))]

use std::{
    cell::Cell,
    io::{self, Read},
};
use ureq::{
    unversioned::{
        resolver::DefaultResolver,
        transport::{
            Buffers, ConnectionDetails, Connector, DefaultConnector, LazyBuffers, NextTimeout,
            Transport,
        },
    },
    Agent, Error,
};

pub(super) fn reader(agent: &Agent) -> Agent {
    Agent::with_parts(
        agent.config().clone(),
        DefaultConnector::new().chain(PreserveReset),
        DefaultResolver::default(),
    )
}

#[derive(Debug)]
pub(super) struct PreserveReset;

impl Connector<Box<dyn Transport>> for PreserveReset {
    type Out = Stream;

    fn connect(
        &self,
        _: &ConnectionDetails<'_>,
        connection: Option<Box<dyn Transport>>,
    ) -> Result<Option<Stream>, Error> {
        Ok(connection.map(|inner| Stream(inner, None, Chunk::Size)))
    }
}

#[derive(Debug)]
pub(super) struct Stream(Box<dyn Transport>, Option<LazyBuffers>, Chunk);

// The worker counts the terminating CRLF toward the trailer line limit.
const LINE_LIMIT: usize = 65_536;

thread_local! {
    static CHUNK_WINDOW: Cell<bool> = const { Cell::new(false) };
}

// ureq may consume a complete trailer before requesting more input.
// Bound the raw window from the start of each chunked worker response.
// Diagnostics stop without checking framing beyond the final payload byte.
pub(super) fn read_chunked(
    reader: impl Read,
    dest: &mut Vec<u8>,
    limit: Option<u64>,
) -> io::Result<()> {
    struct Boundary(bool);
    impl Drop for Boundary {
        fn drop(&mut self) {
            CHUNK_WINDOW.set(self.0);
        }
    }
    let _guard = Boundary(CHUNK_WINDOW.replace(true));
    reader.take(limit.unwrap_or(u64::MAX)).read_to_end(dest)?;
    Ok(())
}

impl Transport for Stream {
    fn buffers(&mut self) -> &mut dyn Buffers {
        if CHUNK_WINDOW.get() {
            return self
                .1
                .get_or_insert_with(|| LazyBuffers::new(LINE_LIMIT, 1));
        }
        self.0.buffers()
    }

    fn transmit_output(&mut self, amount: usize, timeout: NextTimeout) -> Result<(), Error> {
        self.0.transmit_output(amount, timeout)
    }

    fn await_input(&mut self, timeout: NextTimeout) -> Result<bool, Error> {
        // A read with no space cannot distinguish a full buffer from EOF.
        let buffer = self.buffers();
        if !CHUNK_WINDOW.get()
            && (buffer.input_append_buf().is_empty()
                || (buffer.input().len() > LINE_LIMIT
                    && buffer
                        .input()
                        .split_inclusive(|byte| *byte == b'\n')
                        .any(|line| line.len() > LINE_LIMIT)))
        {
            return Err(Error::BodyStalled);
        }
        let progress = self.fill(timeout)?;
        // With a partial line still buffered, Ok(false) would turn a FIN
        // into BodyStalled. Report EOF to ureq so its chunk decoder can
        // accept a trailer only after it consumed the terminal zero chunk.
        if !progress && !self.buffers().input().is_empty() {
            return Err(Error::Io(io::ErrorKind::UnexpectedEof.into()));
        }
        Ok(progress)
    }

    fn is_open(&mut self) -> bool {
        self.1.is_none() && self.0.is_open()
    }

    fn is_tls(&self) -> bool {
        self.0.is_tls()
    }
}

#[derive(Debug)]
enum Chunk {
    Size,
    Payload(usize),
    Delimiter(usize),
    Trailers,
}

impl Stream {
    fn fill(&mut self, timeout: NextTimeout) -> Result<bool, Error> {
        if !CHUNK_WINDOW.get() {
            return self.receive(timeout);
        }
        let start = std::time::Instant::now();
        let mut line = Vec::new();
        loop {
            if self.0.buffers().input().is_empty() {
                let mut next = timeout;
                next.after = (*timeout.after).saturating_sub(start.elapsed()).into();
                if next.after.is_zero() {
                    return Err(Error::Timeout(timeout.reason));
                }
                self.receive(next)?;
            }
            let input = self.0.buffers();
            let src = input.input();
            if src.is_empty() {
                return Ok(false);
            }
            let window = self
                .1
                .get_or_insert_with(|| LazyBuffers::new(LINE_LIMIT, 1));
            match self.2 {
                Chunk::Payload(left) | Chunk::Delimiter(left) => {
                    // Leave the delimiter for the next read. A bounded
                    // diagnostic may end exactly at the last payload byte.
                    let slot = window.input_append_buf();
                    let n = src.len().min(left).min(slot.len());
                    if n == 0 {
                        return Err(Error::BodyStalled);
                    }
                    slot[..n].copy_from_slice(&src[..n]);
                    input.input_consume(n);
                    window.input_appended(n);
                    self.2 = match self.2 {
                        Chunk::Payload(_) if n == left => Chunk::Delimiter(2),
                        Chunk::Payload(_) => Chunk::Payload(left - n),
                        _ if n == left => Chunk::Size,
                        _ => Chunk::Delimiter(left - n),
                    };
                    return Ok(true);
                }
                Chunk::Size | Chunk::Trailers => {
                    let n = src
                        .iter()
                        .position(|b| *b == b'\n')
                        .map_or(src.len(), |i| i + 1);
                    if !super::worker_baseline::line_fits(line.len(), n) {
                        return Err(Error::BodyStalled);
                    }
                    line.extend_from_slice(&src[..n]);
                    input.input_consume(n);
                    if !line.ends_with(b"\n") {
                        continue;
                    }
                    let header = match self.2 {
                        Chunk::Trailers => {
                            if line != b"\r\n" && line != b"\n" {
                                line.clear();
                                continue;
                            }
                            "\r\n".to_owned()
                        }
                        _ => {
                            // The pinned decoder counts extensions toward
                            // its 20-byte size field. Only forward the size.
                            let digits = line.split(|b| *b == b';').next().unwrap().trim_ascii();
                            if digits.is_empty() || !digits.iter().all(u8::is_ascii_hexdigit) {
                                return Err(Error::BodyStalled);
                            }
                            let size =
                                usize::from_str_radix(std::str::from_utf8(digits).unwrap(), 16)
                                    .map_err(|_| Error::BodyStalled)?;
                            self.2 = if size == 0 {
                                Chunk::Trailers
                            } else {
                                Chunk::Payload(size)
                            };
                            format!("{size:x}\r\n")
                        }
                    };
                    let slot = window
                        .input_append_buf()
                        .get_mut(..header.len())
                        .ok_or(Error::BodyStalled)?;
                    slot.copy_from_slice(header.as_bytes());
                    window.input_appended(header.len());
                    return Ok(true);
                }
            }
        }
    }

    fn receive(&mut self, mut timeout: NextTimeout) -> Result<bool, Error> {
        // The operation deadline spans the whole transfer. A progressing
        // stream gets a fresh two-minute idle limit on each socket read.
        timeout.after = (*timeout.after)
            .min(std::time::Duration::from_secs(120))
            .into();
        match self.0.await_input(timeout) {
            // ureq treats both kinds as a normal close, losing the cause.
            // Retain the original error until the body reader observes it.
            Err(Error::Io(e))
                if matches!(
                    e.kind(),
                    io::ErrorKind::ConnectionReset | io::ErrorKind::ConnectionAborted
                ) =>
            {
                Err(Error::Io(io::Error::other(e)))
            }
            other => other,
        }
    }
}
