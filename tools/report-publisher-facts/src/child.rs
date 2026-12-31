//! Reap an owned child before the caller inspects any interrupted output.
#![cfg(not(verus_keep_ghost))]
use std::{
    io,
    os::unix::process::CommandExt,
    process::{Child, Command, ExitStatus},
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
    // Keep build diagnostics streaming. A cancellation addressed only to the
    // worker must also stop Lake's helpers before we reap their group leader.
    pub(crate) fn group_status(
        command: &mut Command,
        check: impl Fn() -> io::Result<()>,
    ) -> io::Result<ExitStatus> {
        use rustix::process::{kill_process_group, Pid, Signal};
        check()?;
        let child = Self(command.process_group(0).spawn()?);
        let group = Pid::from_child(&child.0);
        let status = child.wait(None, || {
            // The callback runs only while this process still owns the PID.
            if let Err(error) = check() {
                let _ = kill_process_group(group, Signal::KILL);
                return Err(error);
            }
            Ok(())
        })?;
        check()?;
        status.ok_or_else(|| io::Error::other("unexpected Report build timeout"))
    }

    pub fn wait_for(self, seconds: u64) -> io::Result<Option<ExitStatus>> {
        self.wait_until(Instant::now() + Duration::from_secs(seconds))
    }

    pub fn wait_until(self, deadline: Instant) -> io::Result<Option<ExitStatus>> {
        self.wait_checked(deadline, || Ok(()))
    }

    pub(crate) fn wait_checked(
        self,
        deadline: Instant,
        check: impl Fn() -> io::Result<()>,
    ) -> io::Result<Option<ExitStatus>> {
        self.wait(Some(deadline), check)
    }

    fn wait(
        mut self,
        deadline: Option<Instant>,
        check: impl Fn() -> io::Result<()>,
    ) -> io::Result<Option<ExitStatus>> {
        let mut interval = Duration::from_millis(1);
        loop {
            check()?;
            if let Some(status) = self.0.try_wait()? {
                return Ok(Some(status));
            }
            let delay = match deadline {
                Some(end) => interval.min(end.saturating_duration_since(Instant::now())),
                None => interval,
            };
            if delay.is_zero() {
                return Ok(None);
            }
            thread::sleep(delay);
            interval = (interval * 2).min(Duration::from_millis(20));
        }
    }
}
