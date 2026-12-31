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
    pub fn wait_for(self, seconds: u64) -> io::Result<Option<ExitStatus>> {
        self.wait_until(Instant::now() + Duration::from_secs(seconds))
    }

    pub fn wait_until(self, deadline: Instant) -> io::Result<Option<ExitStatus>> {
        self.wait_checked(deadline, || Ok(()))
    }

    pub(crate) fn wait_checked(
        mut self,
        deadline: Instant,
        check: impl Fn() -> io::Result<()>,
    ) -> io::Result<Option<ExitStatus>> {
        let mut interval = Duration::from_millis(1);
        loop {
            check()?;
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
