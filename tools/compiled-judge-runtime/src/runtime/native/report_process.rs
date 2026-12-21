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
use std::io::{Read, Write};
#[cfg(not(verus_keep_ghost))]
use std::process::{Child, Output};
#[cfg(not(verus_keep_ghost))]
use std::sync::atomic::{AtomicI32, Ordering};
#[cfg(not(verus_keep_ghost))]
use std::time::{Duration, Instant};

#[cfg(not(verus_keep_ghost))]
const INACTIVE: i32 = -1;
#[cfg(not(verus_keep_ghost))]
static SIGNAL: AtomicI32 = AtomicI32::new(INACTIVE);

#[cfg(not(verus_keep_ghost))]
extern "C" fn record(signal: libc::c_int) {
    // Only a lock-free atomic operation is safe here. The waiter owns the child.
    let _ = SIGNAL.compare_exchange(0, signal, Ordering::Relaxed, Ordering::Relaxed);
}

#[cfg(not(verus_keep_ghost))]
fn code(signal: i32) -> Option<u8> {
    (signal > 0).then_some((128 + signal) as u8)
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn signal_exit() -> Option<u8> {
    code(SIGNAL.load(Ordering::Relaxed))
}

#[must_use]
#[cfg(not(verus_keep_ghost))]
pub(super) struct Scope {
    previous: Vec<(i32, libc::sigaction)>,
}

/// The CLI owns the process dispositions only during Report admission.
#[cfg(not(verus_keep_ghost))]
pub(super) fn start() -> io::Result<Scope> {
    let mut scope = Scope {
        previous: Vec::with_capacity(2),
    };
    if SIGNAL
        .compare_exchange(INACTIVE, 0, Ordering::AcqRel, Ordering::Relaxed)
        .is_err()
    {
        return Err(io::Error::other("Report signal scope already active"));
    }
    // SAFETY: sigaction is a C record. Both platforms accept a one-argument
    // handler without SA_SIGINFO. The mask is initialized before installation.
    unsafe {
        let mut action: libc::sigaction = std::mem::zeroed();
        action.sa_sigaction = record as *const () as libc::sighandler_t;
        action.sa_flags = libc::SA_RESTART;
        libc::sigemptyset(&mut action.sa_mask);
        libc::sigaddset(&mut action.sa_mask, libc::SIGINT);
        libc::sigaddset(&mut action.sa_mask, libc::SIGTERM);
        for signal in [libc::SIGTERM, libc::SIGINT] {
            let mut previous = std::mem::zeroed();
            if libc::sigaction(signal, &action, &mut previous) != 0 {
                let error = io::Error::last_os_error();
                scope.restore();
                return Err(error);
            }
            scope.previous.push((signal, previous));
        }
    }
    Ok(scope)
}

#[cfg(not(verus_keep_ghost))]
impl Scope {
    #[cfg(test)]
    pub(super) fn exit_code(&self) -> Option<u8> {
        signal_exit()
    }

    fn restore(&mut self) -> Option<u8> {
        for (signal, previous) in self.previous.drain(..).rev() {
            // SAFETY: each saved disposition came from this signal's sigaction.
            unsafe { libc::sigaction(signal, &previous, std::ptr::null_mut()) };
        }
        code(SIGNAL.swap(INACTIVE, Ordering::AcqRel))
    }

    /// Give this code priority over both success and failure at the CLI boundary.
    pub(super) fn finish(mut self) -> Option<u8> {
        self.restore()
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for Scope {
    fn drop(&mut self) {
        if !self.previous.is_empty() {
            self.restore();
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) enum Check<'a> {
    Manifest(&'a [u8]),
    Workspace(&'a str),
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
            Self::Workspace(_) => (64 * 1024 * 1024, "Reg workspace output exceeds 64 MiB"),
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
pub(super) struct Validator {
    child: Child,
    reaped: bool,
}

#[cfg(not(verus_keep_ghost))]
impl Validator {
    pub(super) fn new(child: Child) -> Self {
        Self {
            child,
            reaped: false,
        }
    }

    pub(super) fn status(&mut self) -> io::Result<Option<ExitStatus>> {
        let status = self.child.try_wait();
        self.reaped = match &status {
            Ok(exit) => exit.is_some(),
            Err(e) => e.raw_os_error() == Some(libc::ECHILD),
        };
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
        Ok(())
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
    bytes: &mut report_observation::Tee<Vec<u8>>,
    (limit, message): (usize, &'static str),
) -> io::Result<()> {
    if poll.revents != 0 {
        let mut buffer = [0; 8192];
        match stream.read(&mut buffer) {
            Ok(0) => poll.fd = -1,
            Ok(n) if n > limit - bytes.stream.len() => return Err(io::Error::other(message)),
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
    // ValidateSnapshot runs outside ProductionWorktreeProcessRunner.
    let mut observation = match check {
        Check::Manifest(_) => report_observation::Observation::default(),
        _ => report_observation::Observation::current(),
    };
    observation.start(cmd);
    let result = capture(cmd, check, budget.into(), &mut observation);
    observation.finish(
        cmd,
        result.as_ref().map(|output| exit_status(output.status)),
    );
    result
}

#[cfg(not(verus_keep_ghost))]
fn capture(
    cmd: &mut Command,
    check: Check<'_>,
    budget: Option<Duration>,
    observation: &mut report_observation::Observation,
) -> io::Result<Output> {
    let interrupted = || io::Error::new(io::ErrorKind::Interrupted, "Report admission interrupted");
    if check.cancelled() {
        return Err(interrupted());
    }
    let (program, mut input, stdin) = match check {
        Check::Manifest(bytes) => ("Reg manifest verifier", bytes, Stdio::piped()),
        Check::Workspace(name) => (name, &[][..], Stdio::null()),
        Check::Archive => ("/bin/bash", &[][..], Stdio::inherit()),
    };
    let child = cmd
        .stdin(stdin)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    let mut validator = Validator::new(child);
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
    let (mut out, mut err) = observation.streams(Vec::new(), Vec::new());
    let mut failure = None;
    loop {
        let drained = pipes.iter().all(|p| p.fd < 0);
        // A completed verdict may already be available when the foreground
        // group is interrupted. The caller still owns the signal exit code.
        if can_finish(drained, failure.is_some()) {
            if let Some(status) = validator.status()? {
                return Ok(Output {
                    status,
                    stdout: out.stream,
                    stderr: err.stream,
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

#[cfg(test)]
mod tests {
    use super::*;

    fn shell(script: &str) -> Command {
        let mut cmd = Command::new("/bin/sh");
        cmd.args(["-c", script]);
        cmd
    }

    #[test]
    fn manifest_pumps_both_outputs_before_stdin_and_preserves_early_exit() -> Result<()> {
        let input = vec![b'x'; 512 * 1024];
        let mut cmd = shell("head -c 65536 /dev/zero; head -c 65536 /dev/zero >&2; cat >/dev/null");
        let output = run_for(&mut cmd, Check::Manifest(&input), Duration::from_secs(5))?;
        assert!(output.status.success());
        assert_eq!(output.stdout.len(), 65536);
        assert_eq!(output.stderr.len(), 65536);
        let mut cmd = shell("exec 0<&-; echo REG-MANIFEST-EARLY >&2; exit 7");
        let output = run_for(&mut cmd, Check::Manifest(&input), Duration::from_secs(5))?;
        assert_eq!(output.status.code(), Some(7));
        assert_eq!(output.stderr, b"REG-MANIFEST-EARLY\n");
        Ok(())
    }

    #[test]
    fn either_pipe_can_exceed_its_limit_while_the_other_is_open() {
        for fd in ["1", "2"] {
            let mut cmd = shell(&format!("head -c 65537 /dev/zero >&{fd}; sleep 8"));
            let result = run_for(&mut cmd, Check::Manifest(b""), Duration::from_secs(4));
            assert_eq!(
                result.unwrap_err().to_string(),
                "process output exceeded 65536 bytes"
            );
        }
        assert_eq!(Check::Workspace("env").limit().0, 64 * 1024 * 1024);
    }

    #[test]
    fn inherited_pipe_and_closed_pipes_both_respect_deadline() -> Result<()> {
        let mut cmd = shell("(sleep 0.05; printf late) & exit 7");
        let output = run_for(&mut cmd, Check::Workspace("env"), Duration::from_secs(4))?;
        assert_eq!(output.status.code(), Some(7));
        assert_eq!(output.stdout, b"late");
        for script in ["sleep 0.4 & exit 0", "exec >/dev/null 2>&1; exec sleep 8"] {
            let result = run_for(
                &mut shell(script),
                Check::Workspace("env"),
                Duration::from_millis(150),
            );
            let error = result.unwrap_err();
            assert_eq!(error.kind(), io::ErrorKind::TimedOut);
            assert_eq!(error.to_string(), "env timed out");
        }
        let mut cmd = shell("exec sleep 8");
        let timeout = run_for(&mut cmd, Check::Manifest(b""), Duration::from_millis(150));
        assert_eq!(
            timeout.unwrap_err().to_string(),
            format!(
                "Reg manifest verifier: {}",
                std::sync::mpsc::RecvTimeoutError::Timeout
            )
        );
        let mut cmd = shell("exec >/dev/null 2>&1; exec sleep 8");
        let timeout = run_for(&mut cmd, Check::Manifest(b""), Duration::from_millis(500));
        assert_eq!(
            timeout.unwrap_err().to_string(),
            "Reg manifest verifier timed out"
        );
        Ok(())
    }

    #[test]
    fn timeout_distinguishes_live_tree_from_inherited_writer() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        for (last, survives) in [("wait", false), ("exit 0", true)] {
            let mut cmd = shell(&format!("(sleep 0.65; : > {survives}; echo late) & {last}"));
            cmd.current_dir(tmp.path());
            let timeout = run_for(
                &mut cmd,
                Check::Workspace("env"),
                Duration::from_millis(250),
            );
            assert_eq!(timeout.unwrap_err().kind(), io::ErrorKind::TimedOut);
        }
        assert!(!tmp.path().join("false").exists());
        assert!(tmp.path().join("true").exists());
        let result = run_for(
            &mut shell("printf restored"),
            Check::Workspace("env"),
            Duration::from_secs(2),
        )?;
        assert_eq!(result.stdout, b"restored");
        Ok(())
    }

    #[test]
    fn report_signal_scope_and_child_cleanup() -> Result<()> {
        // Keep dispositions and all test signals in a dedicated process.
        const PROBE: &str = "REPORT_PROCESS_TEST_CHILD";
        if env::var_os(PROBE).is_none() {
            let name = concat!(module_path!(), "::report_signal_scope_and_child_cleanup");
            let (_, name) = name.split_once("::").unwrap();
            let output = Command::new(env::current_exe()?)
                .args(["--exact", name, "--nocapture"])
                .env(PROBE, "1")
                .process_group(0)
                .output()?;
            assert!(output.status.success(), "{output:?}");
            assert!(String::from_utf8_lossy(&output.stdout).contains("1 passed"));
            return Ok(());
        }
        // SAFETY: never send a signal to the test runner's process group.
        assert_eq!(unsafe { libc::getpgrp() }, std::process::id() as i32);
        for (name, signal, expected) in [("INT", libc::SIGINT, 130), ("TERM", libc::SIGTERM, 143)] {
            for check in [Check::Manifest(b"snapshot"), Check::Workspace("env")] {
                let scope = start()?;
                let mut cmd = shell(&format!("kill -{name} 0; exit 7"));
                let workspace = matches!(check, Check::Workspace(_));
                let result = run_for(&mut cmd, check, Duration::from_secs(3));
                assert_eq!(scope.finish(), Some(expected));
                match result {
                    Ok(output) => assert_eq!(output.status.signal(), Some(signal)),
                    Err(error) if workspace => assert_eq!(error.kind(), io::ErrorKind::Interrupted),
                    Err(error) => return Err(error.into()),
                }
            }
        }
        // SAFETY: only this isolated test process changes its own dispositions.
        unsafe {
            libc::signal(libc::SIGINT, libc::SIG_IGN);
            libc::signal(libc::SIGTERM, libc::SIG_IGN);
        }
        for (first, second, expected) in [("INT", libc::SIGTERM, 130), ("TERM", libc::SIGINT, 143)]
        {
            let scope = start()?;
            assert!(start().is_err());
            assert_eq!(scope.exit_code(), None);
            let tmp = tempfile::tempdir()?;
            // Track inherited descriptors, even if init has not reaped a zombie.
            let (mut watch, held) = std::os::unix::net::UnixStream::pair()?;
            watch.set_read_timeout(Some(Duration::from_secs(2)))?;
            // SAFETY: only the isolated fixture inherits this owned endpoint.
            assert_eq!(
                unsafe { libc::fcntl(held.as_raw_fd(), libc::F_SETFD, 0) },
                0
            );
            let mut cmd = shell(&format!("sleep 8 & kill -{first} \"$PPID\"; wait"));
            let result = run_for(&mut cmd, Check::Workspace("env"), Duration::from_secs(4));
            assert_eq!(result.unwrap_err().kind(), io::ErrorKind::Interrupted);
            drop(held);
            assert_eq!(watch.read(&mut [0])?, 0, "background process survived");
            // SAFETY: raise targets this thread in the isolated test.
            unsafe { libc::raise(second) };
            assert_eq!(scope.exit_code(), Some(expected));
            let mut next = shell(": > started");
            next.current_dir(tmp.path());
            assert_eq!(
                run(&mut next, Check::Workspace("env")).unwrap_err().kind(),
                io::ErrorKind::Interrupted
            );
            assert!(!tmp.path().join("started").exists());
            assert_eq!(scope.finish(), Some(expected));
        }
        let scope = start()?;
        let tmp = tempfile::tempdir()?;
        let mut cmd = shell(
            r#"owner=$PPID
               (sleep 0.1; kill -TERM "$owner"; sleep 0.1; : > drained) &
               exit 0"#,
        );
        cmd.current_dir(tmp.path());
        let result = run_for(&mut cmd, Check::Workspace("env"), Duration::from_secs(4));
        assert_eq!(result.unwrap_err().kind(), io::ErrorKind::Interrupted);
        assert!(tmp.path().join("drained").is_file());
        assert_eq!(scope.finish(), Some(143));
        let scope = start()?;
        let mut cmd = shell("kill -TERM \"$PPID\"; echo verdict >&2; exit 7");
        let output = run_for(
            &mut cmd,
            Check::Manifest(b"snapshot"),
            Duration::from_secs(4),
        )?;
        assert_eq!(output.status.code(), Some(7));
        assert_eq!(output.stderr, b"verdict\n");
        assert_eq!(scope.exit_code(), Some(143));
        drop(scope);
        // SAFETY: the scope must have restored both ignored dispositions.
        unsafe {
            libc::raise(libc::SIGINT);
            libc::raise(libc::SIGTERM);
        }
        assert_eq!(start()?.finish(), None);
        Ok(())
    }
}
