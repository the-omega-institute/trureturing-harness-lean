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
        Ok(connection.map(|inner| Stream(inner, None)))
    }
}

#[derive(Debug)]
pub(super) struct Stream(Box<dyn Transport>, Option<LazyBuffers>);

// The worker counts the terminating CRLF toward the trailer line limit.
const LINE_LIMIT: usize = 65_536;

thread_local! {
    static CHUNK_WINDOW: Cell<Option<usize>> = const { Cell::new(None) };
}

// ureq may consume a complete trailer before requesting more input.
// Bound the raw window from the start of each chunked worker response.
// Diagnostics stop without checking framing beyond the final payload byte.
pub(super) fn read_chunked(
    reader: impl Read,
    dest: &mut Vec<u8>,
    limit: Option<u64>,
) -> io::Result<()> {
    struct Boundary(Option<usize>);
    impl Drop for Boundary {
        fn drop(&mut self) {
            CHUNK_WINDOW.set(self.0);
        }
    }
    let step = if limit.is_some() { 1 } else { LINE_LIMIT };
    let _guard = Boundary(CHUNK_WINDOW.replace(Some(step)));
    reader.take(limit.unwrap_or(u64::MAX)).read_to_end(dest)?;
    Ok(())
}

impl Transport for Stream {
    fn buffers(&mut self) -> &mut dyn Buffers {
        if CHUNK_WINDOW.get().is_some() {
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
        if CHUNK_WINDOW.get().is_none()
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

impl Stream {
    fn fill(&mut self, timeout: NextTimeout) -> Result<bool, Error> {
        if let Some(step) = CHUNK_WINDOW.get() {
            if self.0.buffers().input().is_empty() {
                self.receive(timeout)?;
            }
            let input = self.0.buffers();
            if input.input().is_empty() {
                return Ok(false);
            }
            let window = self
                .1
                .get_or_insert_with(|| LazyBuffers::new(LINE_LIMIT, 1));
            // ureq limits chunk size lines to 20 bytes. If the decoder
            // still needs a longer line it is processing a trailer.
            let step = if window.input().len() > 24 {
                LINE_LIMIT
            } else {
                step
            };
            // A full window still waiting for CRLF can contain multiple
            // complete LF-only trailer lines. The original reader discards
            // those independently. Retain the incomplete suffix.
            if window.input().len() == LINE_LIMIT {
                if let Some(lf) = window.input().iter().rposition(|b| *b == b'\n') {
                    window.input_consume(lf + 1);
                }
            }
            let slot = window.input_append_buf();
            let n = input.input().len().min(step).min(slot.len());
            if n == 0 {
                // The inner buffer has another byte beyond the line limit.
                return Err(Error::BodyStalled);
            }
            slot[..n].copy_from_slice(&input.input()[..n]);
            input.input_consume(n);
            window.input_appended(n);
            return Ok(true);
        }
        self.receive(timeout)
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
