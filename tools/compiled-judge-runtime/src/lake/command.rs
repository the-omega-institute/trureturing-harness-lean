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
pub(super) fn run(root: &Path, argv: &[OsString], receipt: &[u8], budget: Duration) -> u8 {
    let (mut out, mut err) = (Console(io::stdout()), Console(io::stderr()));
    let result = (|| {
        out.write_all(receipt)?;
        out.flush()?;
        let mut cmd = invocation(root, argv)?;
        execute(&mut cmd, budget, &mut out, Some(&mut err), Control::Writer)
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
pub(super) enum Control<'a> {
    Writer,
    Prebuilt(&'a dyn Fn(u32) -> io::Result<()>),
    Scoped {
        timed: bool,
        send: fn(i32) -> io::Result<()>,
    },
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn guarded(cmd: &mut Command, budget: Duration, control: Control<'_>) -> Result<u8> {
    Ok(execute(
        cmd,
        budget,
        &mut Console(io::stdout()),
        Some(&mut Console(io::stderr())),
        control,
    )?)
}

// Capture only the JSON. The utility inherits stderr so that a stalled
// consumer can block the timed child, never the thread that joins its group.
#[cfg(not(verus_keep_ghost))]
pub(super) fn capture(
    cmd: &mut Command,
    budget: Duration,
    control: Control<'_>,
    output: &mut Vec<u8>,
) -> Result<u8> {
    Ok(execute(
        cmd,
        budget,
        output,
        None::<&mut io::Stderr>,
        control,
    )?)
}

#[cfg(not(verus_keep_ghost))]
fn execute(
    cmd: &mut Command,
    budget: Duration,
    out: &mut (impl Write + Send),
    err: Option<&mut (impl Write + Send)>,
    control: Control<'_>,
) -> io::Result<u8> {
    let interrupted = || io::Error::new(io::ErrorKind::Interrupted, "Report writer interrupted");
    if process::signal_exit().is_some() {
        return Err(interrupted());
    }
    let capture = err.is_none();
    let mut child = cmd
        .stdin(Stdio::inherit())
        .stdout(Stdio::piped())
        .stderr(if capture {
            Stdio::inherit()
        } else {
            Stdio::piped()
        })
        .spawn()
        .map_err(|e| io::Error::new(e.kind(), launch_message(cmd, &e)))?;
    let deadline = Instant::now() + budget;
    let stdout = child.stdout.take().expect("piped stdout");
    let stderr = child.stderr.take().zip(err);
    let pid = child.id();
    let scoped = matches!(control, Control::Scoped { .. });
    let mut process = process::Validator::for_command(child, scoped);
    let stop = AtomicBool::new(false);
    let counts = [AtomicUsize::new(0), AtomicUsize::new(0)];
    let (tx, rx) = mpsc::channel();

    // Keep cancellation independent of blocked consumers. A reader never
    // outlives the writer lock, including after the direct child has exited.
    std::thread::scope(|scope| {
        let result = (|| {
            let report = &tx;
            let observed = &counts;
            let stopping = &stop;
            std::thread::Builder::new().spawn_scoped(scope, move || {
                let _ = report.send((0, copy_pipe(stdout, out, &observed[0], stopping, !capture)));
            })?;
            if let Some((pipe, sink)) = stderr {
                std::thread::Builder::new().spawn_scoped(scope, move || {
                    let _ = report.send((1, copy_pipe(pipe, sink, &observed[1], stopping, true)));
                })?;
            }
            let mut pending = if capture { 1 } else { 2 };
            let mut complete = [false; 2];
            let mut exited = None;
            let failure = loop {
                if exited.is_none() && (pending == 0 || scoped) {
                    exited = process.status()?;
                }
                if let Some(status) = exited {
                    if pending == 0 {
                        if let Control::Scoped { timed: true, .. } = control {
                            use std::os::unix::process::ExitStatusExt;
                            if let Some(signal) = status.signal() {
                                // The previous budget owner returned subprocess's
                                // negative signal as an unsigned process status.
                                return Ok((-signal) as u8);
                            }
                        }
                        return Ok(exit_status(status));
                    }
                } else {
                    let forwarded = match control {
                        Control::Writer if process::signal_exit().is_some() => break interrupted(),
                        Control::Prebuilt(send) => send(pid),
                        Control::Scoped { send, .. } => send(pid as i32),
                        _ => Ok(()),
                    };
                    if let Err(error) = forwarded {
                        break error;
                    }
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
    diagnostic: bool,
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
                if count.fetch_add(n, Ordering::Relaxed) + n > LIMIT && diagnostic {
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
