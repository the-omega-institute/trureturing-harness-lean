//! Reap an owned child before the caller inspects any interrupted output.
#![cfg(not(verus_keep_ghost))]
use std::{
    io,
    process::{Child, ExitStatus},
    thread,
    time::{Duration, Instant},
};

pub(crate) struct Managed(pub Child);

impl Drop for Managed {
    fn drop(&mut self) {
        if !matches!(self.0.try_wait(), Ok(Some(_))) {
            let _ = self.0.kill();
            let _ = self.0.wait();
        }
    }
}

impl Managed {
    pub fn wait_for(mut self, seconds: u64) -> io::Result<Option<ExitStatus>> {
        let deadline = Instant::now() + Duration::from_secs(seconds);
        let mut interval = Duration::from_millis(1);
        loop {
            if let Some(status) = self.0.try_wait()? {
                return Ok(Some(status));
            }
            let now = Instant::now();
            if now >= deadline {
                return Ok(None);
            }
            thread::sleep(interval.min(deadline - now));
            interval = (interval * 2).min(Duration::from_millis(20));
        }
    }
}
