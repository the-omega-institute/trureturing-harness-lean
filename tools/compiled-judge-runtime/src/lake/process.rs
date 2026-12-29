//! Child processes used only by Report admission.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> (drained && !failed),
))]
fn can_finish(drained: bool, failed: bool) -> bool {
    drained && !failed
}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
pub(super) use crate::interrupt::signal_exit;
#[cfg(not(verus_keep_ghost))]
use std::io::{Read, Write};
#[cfg(not(verus_keep_ghost))]
use std::process::{Child, Output};
#[cfg(not(verus_keep_ghost))]
use std::time::{Duration, Instant};

#[cfg(not(verus_keep_ghost))]
pub(super) enum Check<'a> {
    Manifest(&'a [u8]),
    Workspace(&'a str),
    Inventory(&'a str),
    Archive,
}

#[cfg(not(verus_keep_ghost))]
impl Check<'_> {
    fn cancelled(&self) -> bool {
        // ValidateSnapshot has no cancellation token. Preserve its verdict
        // even if the parent has recorded a signal during validation.
        !matches!(self, Self::Manifest(_)) && signal_exit().is_some()
    }

    fn limit(&self) -> (usize, &'static str) {
        match self {
            Self::Manifest(_) => (64 * 1024, "process output exceeded 65536 bytes"),
            Self::Inventory(_) | Self::Workspace(_) => {
                (64 * 1024 * 1024, "Reg workspace output exceeds 64 MiB")
            }
            Self::Archive => (64 * 1024 * 1024, "process output exceeded 67108864 bytes"),
        }
    }
}

// The validators share the foreground process group with the reader. Kill
// only the validator's tree on cancellation, timeout or a failed pipe.
#[cfg(target_os = "macos")]
#[cfg(not(verus_keep_ghost))]
fn children(parent: i32) -> Vec<i32> {
    const PROC_PPID_ONLY: u32 = 6; // Darwin libproc.h
    let mut pids = vec![0i32; 32];
    loop {
        let capacity = std::mem::size_of_val(pids.as_slice()) as i32;
        // SAFETY: PROC_PPID_ONLY writes at most capacity bytes of PIDs.
        let bytes = unsafe {
            libc::proc_listpids(
                PROC_PPID_ONLY,
                parent as u32,
                pids.as_mut_ptr().cast(),
                capacity,
            )
        };
        if bytes < capacity {
            pids.truncate(bytes.max(0) as usize / std::mem::size_of::<i32>());
            return pids;
        }
        pids.resize(pids.len() * 2, 0);
    }
}

#[cfg(target_os = "macos")]
#[cfg(not(verus_keep_ghost))]
fn parent_of(pid: i32) -> Option<i32> {
    let mut info = std::mem::MaybeUninit::<libc::proc_bsdinfo>::uninit();
    let size = std::mem::size_of_val(&info) as i32;
    // SAFETY: PROC_PIDTBSDINFO fills one proc_bsdinfo on a full return.
    unsafe {
        let n = libc::proc_pidinfo(
            pid,
            libc::PROC_PIDTBSDINFO,
            0,
            info.as_mut_ptr().cast(),
            size,
        );
        (n == size).then(|| info.assume_init().pbi_ppid as i32)
    }
}

#[cfg(target_os = "linux")]
#[cfg(not(verus_keep_ghost))]
fn children(parent: i32) -> Vec<i32> {
    let mut pids = Vec::new();
    // Each thread has a separate list of children.
    if let Ok(tasks) = fs::read_dir(format!("/proc/{parent}/task")) {
        for task in tasks.flatten() {
            if let Ok(list) = fs::read_to_string(task.path().join("children")) {
                pids.extend(
                    list.split_ascii_whitespace()
                        .filter_map(|s| s.parse::<i32>().ok()),
                );
            }
        }
    }
    pids
}

#[cfg(target_os = "linux")]
#[cfg(not(verus_keep_ghost))]
fn parent_of(pid: i32) -> Option<i32> {
    let status = fs::read(format!("/proc/{pid}/status")).ok()?;
    let value = status
        .split(|b| *b == b'\n')
        .find_map(|line| line.strip_prefix(b"PPid:"))?;
    std::str::from_utf8(value).ok()?.trim().parse().ok()
}

#[cfg(any(target_os = "macos", target_os = "linux"))]
#[cfg(not(verus_keep_ghost))]
fn stop_tree(root: i32) {
    // Suspend parents before enumerating their children. Recheck each edge
    // before signalling a descendant, and keep parents alive until last.
    let mut tree = vec![(root, None)];
    let mut index = 0;
    while index < tree.len() {
        let (pid, parent) = tree[index];
        index += 1;
        if parent.is_some() && parent_of(pid) != parent {
            continue;
        }
        // SAFETY: the root is an unreaped direct child. Other PIDs are
        // positive, verified children of a process already in this tree.
        if unsafe { libc::kill(pid, libc::SIGSTOP) } != 0 {
            continue;
        }
        for child in children(pid) {
            if child > 1 && parent_of(child) == Some(pid) {
                tree.push((child, Some(pid)));
            }
        }
    }
    for (pid, parent) in tree.into_iter().rev() {
        if parent.is_some() && parent_of(pid) == parent {
            // SAFETY: this is still a child of the suspended parent.
            unsafe { libc::kill(pid, libc::SIGKILL) };
        }
    }
}

#[cfg(not(verus_keep_ghost))]
fn stop_remaining(group: i32) -> io::Result<()> {
    // The direct command may exit before a descendant that closed its pipes.
    // This group was created for the scoped invocation, never for the caller.
    if group <= 1 || group == unsafe { libc::getpgrp() } {
        return Err(io::Error::other("invalid scoped process group"));
    }
    // Our group leader has been reaped. Do not signal a recycled PID.
    // SAFETY: getpgid performs a read-only process lookup.
    if unsafe { libc::getpgid(group) } >= 0 {
        return Err(io::Error::other("scoped command group still has a leader"));
    }
    if io::Error::last_os_error().raw_os_error() != Some(libc::ESRCH) {
        return Err(io::Error::other("unknown scoped command group owner"));
    }
    // SAFETY: only the dedicated command group receives the hard stop.
    if unsafe { libc::killpg(group, libc::SIGKILL) } != 0 {
        let e = io::Error::last_os_error();
        match e.raw_os_error() {
            Some(libc::ESRCH) => return Ok(()),
            // Darwin can report EPERM while the timer's SIGKILL is already
            // tearing down the group. Only observed disappearance is success.
            Some(libc::EPERM) => (),
            _ => return Err(e),
        }
    }
    let until = Instant::now() + Duration::from_secs(5);
    loop {
        // SAFETY: signal zero checks the group without sending another signal.
        if unsafe { libc::killpg(group, 0) } != 0 {
            let e = io::Error::last_os_error();
            match e.raw_os_error() {
                Some(libc::ESRCH) => return Ok(()),
                Some(libc::EPERM) if Instant::now() < until => (),
                _ => return Err(e),
            }
        }
        if Instant::now() >= until {
            return Err(io::Error::other("scoped command group did not stop"));
        }
        std::thread::sleep(Duration::from_millis(5));
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) struct Validator {
    child: Child,
    reaped: bool,
    scoped_group: bool,
}

#[cfg(not(verus_keep_ghost))]
impl Validator {
    pub(super) fn for_command(child: Child, scoped_group: bool) -> Self {
        Self {
            child,
            reaped: false,
            scoped_group,
        }
    }

    // Keep group ownership in the same guard that reaps the leader. Even an
    // early return before either pipe reader starts must settle both.
    fn finish_group(&mut self) -> io::Result<()> {
        if self.reaped && std::mem::take(&mut self.scoped_group) {
            stop_remaining(self.child.id() as i32)?;
        }
        Ok(())
    }

    pub(super) fn status(&mut self) -> io::Result<Option<ExitStatus>> {
        let status = self.child.try_wait();
        self.reaped = match &status {
            Ok(exit) => exit.is_some(),
            Err(e) => e.raw_os_error() == Some(libc::ECHILD),
        };
        self.finish_group()?;
        status
    }

    pub(super) fn settle(&mut self) -> io::Result<()> {
        if !self.reaped && self.status()?.is_none() {
            #[cfg(any(target_os = "macos", target_os = "linux"))]
            stop_tree(self.child.id() as i32);
            self.child.kill()?;
            self.child.wait()?;
            self.reaped = true;
        }
        self.finish_group()
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for Validator {
    fn drop(&mut self) {
        let _ = self.settle();
    }
}

#[cfg(not(verus_keep_ghost))]
fn pipe(fd: i32, events: i16) -> io::Result<libc::pollfd> {
    if fd >= 0 {
        // SAFETY: the caller owns this pipe end throughout polling.
        unsafe {
            let flags = libc::fcntl(fd, libc::F_GETFL);
            if flags < 0 || libc::fcntl(fd, libc::F_SETFL, flags | libc::O_NONBLOCK) < 0 {
                return Err(io::Error::last_os_error());
            }
        }
    }
    Ok(libc::pollfd {
        fd,
        events,
        revents: 0,
    })
}

#[cfg(not(verus_keep_ghost))]
fn read_pipe(
    poll: &mut libc::pollfd,
    stream: &mut impl Read,
    bytes: &mut Vec<u8>,
    (limit, message): (usize, &'static str),
) -> io::Result<()> {
    if poll.revents != 0 {
        let mut buffer = [0; 8192];
        match stream.read(&mut buffer) {
            Ok(0) => poll.fd = -1,
            Ok(n) if n > limit - bytes.len() => return Err(io::Error::other(message)),
            Ok(n) => bytes.write_all(&buffer[..n])?,
            Err(e) if retry(&e) => (),
            Err(e) => return Err(e),
        }
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn retry(e: &io::Error) -> bool {
    matches!(
        e.kind(),
        io::ErrorKind::Interrupted | io::ErrorKind::WouldBlock
    )
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn run(cmd: &mut Command, check: Check<'_>) -> io::Result<Output> {
    let budget = (!matches!(check, Check::Archive)).then_some(Duration::from_secs(300));
    run_for(cmd, check, budget)
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn run_for(
    cmd: &mut Command,
    check: Check<'_>,
    budget: impl Into<Option<Duration>>,
) -> io::Result<Output> {
    let budget = budget.into();
    let interrupted = || io::Error::new(io::ErrorKind::Interrupted, "Report admission interrupted");
    if check.cancelled() {
        return Err(interrupted());
    }
    let (program, mut input, stdin) = match check {
        Check::Manifest(bytes) => ("Reg manifest verifier", bytes, Stdio::piped()),
        Check::Workspace(name) | Check::Inventory(name) => (name, &[][..], Stdio::null()),
        Check::Archive => ("/bin/bash", &[][..], Stdio::inherit()),
    };
    // The prebuilt reader owns a temporary workspace until every Lake
    // descendant is gone. Ordinary validators share the caller's group.
    let inventory = matches!(check, Check::Inventory(_));
    if inventory {
        use std::os::unix::process::CommandExt;
        cmd.process_group(0);
    }
    let child = cmd
        .stdin(stdin)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    let mut validator = Validator::for_command(child, inventory);
    let mut deadline = budget.map(|duration| Instant::now() + duration);
    let mut settling = false;
    let mut stdin = validator.child.stdin.take().filter(|_| !input.is_empty());
    let mut stdout = validator.child.stdout.take().unwrap();
    let mut stderr = validator.child.stderr.take().unwrap();
    let mut pipes = [
        pipe(stdin.as_ref().map_or(-1, AsRawFd::as_raw_fd), libc::POLLOUT)?,
        pipe(stdout.as_raw_fd(), libc::POLLIN)?,
        pipe(stderr.as_raw_fd(), libc::POLLIN)?,
    ];
    let (mut out, mut err) = (Vec::new(), Vec::new());
    let mut failure = None;
    loop {
        let drained = pipes.iter().all(|p| p.fd < 0);
        // A completed verdict may already be available when the foreground
        // group is interrupted. The caller still owns the signal exit code.
        // A descendant can keep either pipe open after the inventory exits.
        // Settle the group now, then drain the bytes it already wrote.
        if inventory && !drained && !validator.reaped {
            validator.status()?;
        }
        if can_finish(drained, failure.is_some()) {
            if let Some(status) = validator.status()? {
                return Ok(Output {
                    status,
                    stdout: out,
                    stderr: err,
                });
            }
        }
        let expired = deadline.is_some_and(|end| Instant::now() >= end);
        if failure.is_none() && (check.cancelled() || expired) {
            failure = Some(if check.cancelled() {
                interrupted()
            } else if !drained && matches!(check, Check::Manifest(_)) {
                let timeout = std::sync::mpsc::RecvTimeoutError::Timeout;
                io::Error::other(format!("{program}: {timeout}"))
            } else {
                io::Error::new(io::ErrorKind::TimedOut, format!("{program} timed out"))
            });
            if matches!(check, Check::Archive) && validator.status()?.is_none() {
                // InterruptArchive gives the direct fetcher time to roll back
                // while both pipes continue draining before the hard stop.
                // SAFETY: this PID belongs to our unreaped direct child.
                settling = unsafe { libc::kill(validator.child.id() as i32, libc::SIGTERM) } == 0;
            }
            if !settling {
                validator.settle()?;
            }
            deadline = Some(Instant::now() + Duration::from_secs(5));
        }
        if settling && (expired || validator.status()?.is_some()) {
            validator.settle()?;
            settling = false;
            // Keep draining inherited pipes after the direct child has exited.
            deadline = Some(Instant::now() + Duration::from_secs(5));
        }
        if !settling && (drained || deadline.is_some_and(|end| Instant::now() >= end)) {
            if let Some(error) = failure.take() {
                return Err(error);
            }
        }
        let remaining = deadline.map_or(Duration::from_millis(5), |end| {
            end.saturating_duration_since(Instant::now())
        });
        // A bounded poll also observes signals delivered to another thread.
        // No reader or writer thread can outlive the admission lock.
        let wait = remaining.as_millis().clamp(1, 5) as i32;
        // SAFETY: all three entries are initialized, with -1 disabling closed pipes.
        if unsafe { libc::poll(pipes.as_mut_ptr(), pipes.len() as _, wait) } < 0 {
            let error = io::Error::last_os_error();
            if error.kind() != io::ErrorKind::Interrupted {
                return Err(error);
            }
            // EINTR can coincide with EOF. Probe the nonblocking streams once
            // before arbitrating cancellation against a completed verdict.
            for pipe in &mut pipes {
                pipe.revents = if pipe.fd >= 0 { pipe.events } else { 0 };
            }
        }
        // Keep the original verdict if another stream fails during cleanup.
        for (index, result) in [
            (
                1,
                read_pipe(&mut pipes[1], &mut stdout, &mut out, check.limit()),
            ),
            (
                2,
                read_pipe(&mut pipes[2], &mut stderr, &mut err, check.limit()),
            ),
        ] {
            if let Err(error) = result {
                pipes[index].fd = -1;
                if failure.is_none() {
                    failure = Some(error);
                    validator.settle()?;
                    deadline = Some(Instant::now() + Duration::from_secs(5));
                }
            }
        }
        if pipes[0].revents != 0 {
            match stdin
                .as_mut()
                .unwrap()
                .write(&input[..input.len().min(8192)])
            {
                Ok(0) => return Err(io::ErrorKind::WriteZero.into()),
                Ok(n) => input = &input[n..],
                Err(e) if e.kind() == io::ErrorKind::BrokenPipe => input = &[],
                Err(e) if retry(&e) => (),
                Err(e) => return Err(e),
            }
            if input.is_empty() {
                stdin = None;
                pipes[0].fd = -1;
            }
        }
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;
    use std::os::unix::process::CommandExt;

    #[test]
    fn early_reader_error_still_stops_the_scoped_group() -> io::Result<()> {
        const STEP: &str = "MOCK_WRITER_DESCENDANT";
        let mut mock = Command::new(env::current_exe()?);
        mock.args([
            "--exact",
            "lake::process::tests::early_reader_error_still_stops_the_scoped_group",
        ])
        .stdout(Stdio::null())
        .stderr(Stdio::null());
        match env::var(STEP).as_deref() {
            Ok("leader") => {
                // The mock group leader exits before the readers can start.
                drop(mock.env(STEP, "child").spawn()?);
                return Ok(());
            }
            Ok("child") => {
                std::thread::sleep(Duration::from_secs(3));
                return Ok(());
            }
            _ => {}
        }
        let mut owner =
            Validator::for_command(mock.env(STEP, "leader").process_group(0).spawn()?, true);
        let group = owner.child.id() as i32;
        assert!(owner.child.wait()?.success());
        // SAFETY: signal zero checks existence without delivering a signal.
        assert_eq!(unsafe { libc::killpg(group, 0) }, 0);
        drop(owner);
        // SAFETY: only probe the group created by this test.
        assert_eq!(unsafe { libc::killpg(group, 0) }, -1);
        assert_eq!(io::Error::last_os_error().raw_os_error(), Some(libc::ESRCH));
        Ok(())
    }
}
