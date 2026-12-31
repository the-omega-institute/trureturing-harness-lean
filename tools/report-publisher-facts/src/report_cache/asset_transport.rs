//! Preserve a broken socket across ureq's response framing. A reset can
//! leave a group for a rebuild. A complete response with too few bytes
//! must still fail after the last range request.
#![cfg(not(verus_keep_ghost))]

use std::io;
use ureq::{
    unversioned::{
        resolver::DefaultResolver,
        transport::{
            Buffers, ConnectionDetails, Connector, DefaultConnector, NextTimeout, Transport,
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
        Ok(connection.map(Stream))
    }
}

#[derive(Debug)]
pub(super) struct Stream(Box<dyn Transport>);

impl Transport for Stream {
    fn buffers(&mut self) -> &mut dyn Buffers {
        self.0.buffers()
    }

    fn transmit_output(&mut self, amount: usize, timeout: NextTimeout) -> Result<(), Error> {
        self.0.transmit_output(amount, timeout)
    }

    fn await_input(&mut self, timeout: NextTimeout) -> Result<bool, Error> {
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

    fn is_open(&mut self) -> bool {
        self.0.is_open()
    }

    fn is_tls(&self) -> bool {
        self.0.is_tls()
    }
}
