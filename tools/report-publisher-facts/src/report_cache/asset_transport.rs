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
    static LAST_BYTE: Cell<bool> = const { Cell::new(false) };
}

// ureq can validate a buffered chunk delimiter before returning the last
// byte. The worker only reads 8192 diagnostic bytes, so the delimiter
// beyond that boundary must not change a 404 or a quota decision.
pub(super) fn diagnostic(mut reader: impl Read, dest: &mut Vec<u8>) -> io::Result<()> {
    if reader.by_ref().take(8191).read_to_end(dest)? == 8191 {
        struct Boundary;
        impl Drop for Boundary {
            fn drop(&mut self) {
                LAST_BYTE.set(false);
            }
        }
        let _guard = Boundary;
        LAST_BYTE.set(true);
        reader.take(1).read_to_end(dest)?;
    }
    Ok(())
}

impl Transport for Stream {
    fn buffers(&mut self) -> &mut dyn Buffers {
        if LAST_BYTE.get() {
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
        if (!LAST_BYTE.get() && buffer.input_append_buf().is_empty())
            || (buffer.input().len() > LINE_LIMIT
                && buffer
                    .input()
                    .split_inclusive(|byte| *byte == b'\n')
                    .any(|line| line.len() > LINE_LIMIT))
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
        if LAST_BYTE.get() {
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
            let step = if window.input().len() > 24 { 4096 } else { 1 };
            let slot = window.input_append_buf();
            let n = input.input().len().min(step).min(slot.len());
            if n == 0 {
                // The inner buffer has another byte, so this is an overrun, not EOF.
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
