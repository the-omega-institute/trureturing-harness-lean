//! The FULL_BUILD writer inherits the admitted workspace and environment.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(code => ensures
    signal.is_none() ==> code == 2,
    signal.is_some() ==> code == signal.unwrap(),
))]
fn command_failure(signal: Option<u8>) -> u8 {
    signal.unwrap_or(2)
}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use std::io::{Read, Write};
#[cfg(not(verus_keep_ghost))]
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
#[cfg(not(verus_keep_ghost))]
use std::sync::mpsc;
#[cfg(not(verus_keep_ghost))]
use std::time::{Duration, Instant};

/// Keep Admission alive through this call. The enclosing signal scope owns the
/// final exit override and the single LEAN_CACHE_INTERRUPTED diagnostic.
#[cfg(not(verus_keep_ghost))]
pub(super) fn run(
    admission: &admission::Admission,
    argv: &[OsString],
    receipt: &[u8],
    budget: Duration,
) -> u8 {
    let (mut out, mut err) = (Console(io::stdout()), Console(io::stderr()));
    let result = (|| {
        out.write_all(receipt)?;
        out.flush()?;
        let mut cmd = invocation(admission.root(), argv)?;
        admission.protect(&mut cmd);
        execute(
            &mut cmd,
            budget,
            &mut out,
            &mut err,
            false,
            &AtomicBool::new(false),
        )
    })();
    match result {
        Ok(code) => code,
        Err(error) => {
            if error.kind() != io::ErrorKind::Interrupted {
                let _ = writeln!(io::stderr(), "{error}");
            }
            command_failure(process::signal_exit())
        }
    }
}

#[cfg(not(verus_keep_ghost))]
fn invocation(root: &Path, argv: &[OsString]) -> io::Result<Command> {
    // Managed entrypoint arguments are UTF-8 strings, including replacement
    // characters for undecodable bytes. Never re-parse the command in a shell.
    let mut args = argv.iter().map(|arg| arg.to_string_lossy());
    let program = args
        .next()
        .ok_or_else(|| io::Error::other("missing writer command"))?;
    let mut cmd = Command::new(program.as_ref());
    cmd.current_dir(root);
    for arg in args {
        cmd.arg(arg.as_ref());
    }
    Ok(cmd)
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn fetch(cmd: &mut Command, budget: Duration) -> io::Result<u8> {
    let stop = AtomicBool::new(false);
    execute(
        cmd,
        budget,
        &mut Console(Forward(io::stdout(), &stop, None)),
        &mut Console(Forward(io::stderr(), &stop, None)),
        true,
        &stop,
    )
}

// Never set O_NONBLOCK on a descriptor shared with the invoking job. Serialize
// the readiness check and the write in case stdout and stderr share a pipe.
// The Linux and Darwin job pipes report write readiness at PIPE_BUF.
// Stay within its portable lower bound, even for a partially full pipe.
#[cfg(not(verus_keep_ghost))]
struct Forward<'a, F>(F, &'a AtomicBool, Option<Instant>);

#[cfg(not(verus_keep_ghost))]
impl<F: std::os::fd::AsFd> Write for Forward<'_, F> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        static WRITER: std::sync::Mutex<()> = std::sync::Mutex::new(());
        let mut fd = libc::pollfd {
            fd: self.0.as_fd().as_raw_fd(),
            events: libc::POLLOUT,
            revents: 0,
        };
        loop {
            {
                let _writer = WRITER.lock().unwrap_or_else(|e| e.into_inner());
                // SAFETY: the descriptor remains borrowed across both polls and write.
                match unsafe { libc::poll(&mut fd, 1, 0) } {
                    -1 => return Err(io::Error::last_os_error()),
                    0 => (),
                    _ => match rustix::io::write(&self.0, &bytes[..bytes.len().min(512)]) {
                        Err(rustix::io::Errno::AGAIN) => (),
                        result => return Ok(result?),
                    },
                }
            }
            if self.1.load(Ordering::Relaxed) || process::signal_exit().is_some() {
                return Err(io::ErrorKind::WouldBlock.into());
            }
            if self.2.is_some_and(|end| Instant::now() >= end) {
                return Err(io::Error::new(
                    io::ErrorKind::TimedOut,
                    "receipt output timed out",
                ));
            }
            // SAFETY: wait without the writer mutex. Recheck under it before writing.
            if unsafe { libc::poll(&mut fd, 1, 20) } < 0 {
                return Err(io::Error::last_os_error());
            }
        }
    }
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn emit(stream: impl std::os::fd::AsFd, bytes: &[u8]) -> io::Result<()> {
    Forward(
        stream,
        &AtomicBool::new(false),
        Some(Instant::now() + dependencies::fetch_budget()),
    )
    .write_all(bytes)
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn diagnostic(message: std::fmt::Arguments<'_>) {
    // Cleanup is complete or an error has already been selected. A saturated
    // stderr must not prevent a timeout or signal from reaching the caller.
    let _ = writeln!(
        Forward(io::stderr(), &AtomicBool::new(true), None),
        "{message}"
    );
}

#[cfg(not(verus_keep_ghost))]
fn execute(
    cmd: &mut Command,
    budget: Duration,
    out: &mut (impl Write + Send),
    err: &mut (impl Write + Send),
    grouped: bool,
    stop: &AtomicBool,
) -> io::Result<u8> {
    let interrupted = || io::Error::new(io::ErrorKind::Interrupted, "Report writer interrupted");
    if process::signal_exit().is_some() {
        return Err(interrupted());
    }
    cmd.stdin(Stdio::inherit())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut child = if grouped {
        spawn_group(cmd)
    } else {
        cmd.spawn()
    }
    .map_err(|e| io::Error::new(e.kind(), launch_message(cmd, &e)))?;
    let deadline = Instant::now() + budget;
    let stdout = child.stdout.take().expect("piped stdout");
    let stderr = child.stderr.take().expect("piped stderr");
    let mut process = process::Validator::new(child, grouped);
    let counts = [AtomicUsize::new(0), AtomicUsize::new(0)];
    let (tx, rx) = mpsc::channel();

    // Keep cancellation independent of blocked consumers. A reader never
    // outlives the writer lock, including after the direct child has exited.
    std::thread::scope(|scope| {
        let result = (|| {
            std::thread::Builder::new().spawn_scoped(scope, || {
                let _ = tx.send((0, copy_pipe(stdout, out, &counts[0], stop)));
            })?;
            std::thread::Builder::new().spawn_scoped(scope, || {
                let _ = tx.send((1, copy_pipe(stderr, err, &counts[1], stop)));
            })?;
            let mut pending = 2;
            let mut complete = [false; 2];
            let mut finished = None;
            let failure = loop {
                if finished.is_none() && (grouped || pending == 0) {
                    finished = process.status()?;
                }
                if pending == 0 {
                    if let Some(status) = finished {
                        return Ok(exit_status(status));
                    }
                }
                if process::signal_exit().is_some() {
                    break interrupted();
                }
                let remaining = deadline.saturating_duration_since(Instant::now());
                if remaining.is_zero() {
                    break timeout_error(cmd, budget, &counts, complete, &mut process);
                }
                if let Ok((pipe, done)) = rx.recv_timeout(remaining.min(Duration::from_millis(5))) {
                    pending -= 1;
                    if let Err(error) = done {
                        break error;
                    }
                    // Until stop is set, a successful reader can only finish at EOF.
                    complete[pipe] = true;
                }
            };
            if grouped {
                stop.store(true, Ordering::Relaxed);
            }
            process.settle()?;
            // A descendant that outlived its parent can still hold a pipe.
            let cutoff = Instant::now() + Duration::from_secs(5);
            for _ in 0..pending {
                if rx
                    .recv_timeout(cutoff.saturating_duration_since(Instant::now()))
                    .is_err()
                {
                    break;
                }
            }
            Err(failure)
        })();
        stop.store(true, Ordering::Relaxed);
        result
    })
}

#[cfg(not(verus_keep_ghost))]
fn timeout_error(
    cmd: &Command,
    budget: Duration,
    counts: &[AtomicUsize; 2],
    complete: [bool; 2],
    process: &mut process::Validator,
) -> io::Error {
    // Sample before settlement: a descendant can still write after the direct
    // child exits. A failed status probe must not replace the timeout.
    let [stdout, stderr] = counts.each_ref().map(|n| n.load(Ordering::Relaxed));
    let (wait, exited) = match process.status() {
        Ok(Some(_)) => ("completed", "true"),
        Ok(None) => ("unknown", "false"),
        Err(_) => ("unknown", "unknown"),
    };
    let [(out_eof, out_done), (err_eof, err_done)] = complete.map(|done| {
        if done {
            ("observed", "completed")
        } else {
            ("unknown", "unknown")
        }
    });
    io::Error::new(
        io::ErrorKind::TimedOut,
        format!(
            "{} timed out after {} seconds; completion observations [\
             unknown=not-observed; snapshot=non-atomic-before-cleanup; stdin=not-redirected; \
             stdout.bytes={stdout}; stdout.eof={out_eof}; stdout.complete={out_done}; \
             stderr.bytes={stderr}; stderr.eof={err_eof}; stderr.complete={err_done}; \
             exit-wait.complete={wait}; has-exited.before-cleanup={exited}]",
            cmd.get_program().to_string_lossy(),
            budget.as_secs(),
        ),
    )
}

#[cfg(not(verus_keep_ghost))]
fn copy_pipe(
    mut input: impl Read + AsRawFd,
    output: &mut impl Write,
    count: &AtomicUsize,
    stop: &AtomicBool,
) -> io::Result<()> {
    const LIMIT: usize = 64 * 1024 * 1024;
    let mut fd = libc::pollfd {
        fd: input.as_raw_fd(),
        events: libc::POLLIN,
        revents: 0,
    };
    let mut buffer = [0; 8192];
    while !stop.load(Ordering::Relaxed) {
        // SAFETY: input owns this pipe throughout the poll and has a single reader.
        match unsafe { libc::poll(&mut fd, 1, 25) } {
            0 => continue,
            -1 => {
                let error = io::Error::last_os_error();
                if error.kind() == io::ErrorKind::Interrupted {
                    continue;
                }
                return Err(error);
            }
            _ => (),
        }
        match input.read(&mut buffer) {
            Ok(0) => break,
            Ok(n) => {
                if count.fetch_add(n, Ordering::Relaxed) + n > LIMIT {
                    return Err(io::Error::other("process output exceeded 67108864 bytes"));
                }
                output.write_all(&buffer[..n])?;
                output.flush()?;
            }
            Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
            Err(e) => return Err(e),
        }
    }
    Ok(())
}

// A closed diagnostic consumer cannot replace the Lake result.
#[cfg(not(verus_keep_ghost))]
struct Console<W>(W);
#[cfg(not(verus_keep_ghost))]
impl<W: Write> Write for Console<W> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        match self.0.write(bytes) {
            Err(e) if e.kind() == io::ErrorKind::BrokenPipe => Ok(bytes.len()),
            result => result,
        }
    }
    fn flush(&mut self) -> io::Result<()> {
        match self.0.flush() {
            Err(e) if e.kind() == io::ErrorKind::BrokenPipe => Ok(()),
            result => result,
        }
    }
}

#[cfg(test)]
#[test]
fn grouped_writer_settles_on_timeout() {
    const CHILD: &str = "TEST_GROUPED_WRITER_TIMEOUT";
    if let Some(path) = env::var_os(CHILD) {
        std::thread::sleep(Duration::from_secs(2));
        fs::write(path, "late").unwrap();
        return;
    }
    let _shared = super::TEST_CHILDREN.read().unwrap();
    let dir = tempfile::tempdir().unwrap();
    let late = dir.path().join("late");
    let mut cmd = Command::new(env::current_exe().unwrap());
    cmd.args([
        "--exact",
        "lake::command::grouped_writer_settles_on_timeout",
    ])
    .env(CHILD, &late);
    let deadline = Duration::from_millis(250);
    let e = execute(
        &mut cmd,
        deadline,
        &mut Vec::new(),
        &mut Vec::new(),
        true,
        &AtomicBool::new(false),
    )
    .unwrap_err();
    assert_eq!(e.kind(), io::ErrorKind::TimedOut);
    assert!(!late.exists());
}

#[cfg(test)]
#[test]
fn writer_timeout_releases_an_unread_output_pipe() {
    const CHILD: &str = "TEST_GROUPED_WRITER_FLOOD";
    if env::var_os(CHILD).is_some() {
        io::stdout()
            .write_all(&vec![b'x'; 4 * 1024 * 1024])
            .unwrap();
        return;
    }
    let _shared = super::TEST_CHILDREN.read().unwrap();
    let (input, output) = io::pipe().unwrap();
    let (tx, rx) = mpsc::channel();
    let worker = std::thread::spawn(move || {
        let mut cmd = Command::new(env::current_exe().unwrap());
        cmd.args([
            "--exact",
            "lake::command::writer_timeout_releases_an_unread_output_pipe",
        ])
        .env(CHILD, "1");
        let stop = AtomicBool::new(false);
        let result = execute(
            &mut cmd,
            Duration::from_millis(500),
            &mut Forward(output, &stop, None),
            &mut Vec::new(),
            true,
            &stop,
        );
        let _ = tx.send(result);
    });
    let result = rx.recv_timeout(Duration::from_secs(3));
    drop(input);
    worker.join().unwrap();
    let error = result.unwrap().unwrap_err();
    assert_eq!(error.kind(), io::ErrorKind::TimedOut);
    assert!(!error.to_string().contains("stdout.bytes=0;"), "{error}");
}
