//! Reap an owned child before the caller inspects any interrupted output.
#![cfg(not(verus_keep_ghost))]
use std::{
    io,
    process::{Child, Command, ExitStatus},
    thread,
    time::{Duration, Instant},
};

#[path = "../../compiled-judge-runtime/src/child_group.rs"]
mod child_group;

// Group ownership failures must stop the worker. An ordinary Lake
// failure, including a signal sent only to Lake, is still recoverable.
#[derive(Debug)]
pub(crate) struct GroupCleanup(io::Error);

impl std::fmt::Display for GroupCleanup {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "could not finish the Report build process group: {}",
            self.0
        )
    }
}

impl std::error::Error for GroupCleanup {}

pub(crate) struct Managed(pub Child);

impl Drop for Managed {
    fn drop(&mut self) {
        if !matches!(self.0.try_wait(), Ok(Some(_))) {
            let _ = self.0.kill();
            let _ = self.0.wait();
        }
    }
}

// Keep build diagnostics streaming. A worker cancellation can arrive
// concurrently with a successful exit while a helper is still running.
pub(crate) fn group_status(
    command: &mut Command,
    check: impl Fn() -> io::Result<()>,
) -> Result<ExitStatus, Box<dyn std::error::Error>> {
    use child_group::{finish_group, group_exited, spawn_group};
    check()?;
    let mut child = spawn_group(command)?;
    let observed = loop {
        if let Err(error) = check() {
            break Err(error);
        }
        match group_exited(&child) {
            Ok(false) => thread::sleep(Duration::from_millis(10)),
            Ok(true) => break Ok(()),
            // Never signal a group by a PID we no longer own.
            Err(e) if e.raw_os_error() == Some(libc::ECHILD) => return Err(GroupCleanup(e).into()),
            Err(e) => break Err(e),
        }
    };
    // WNOWAIT keeps the group leader reserved until all helpers have
    // been signalled, including when only the leader has already exited.
    let status = finish_group(&mut child).map_err(GroupCleanup)?;
    observed?;
    check()?;
    Ok(status)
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
