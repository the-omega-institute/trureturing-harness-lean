//! The FULL_BUILD writer inherits the admitted workspace and environment.
#![cfg(not(verus_keep_ghost))]

use super::*;
use std::io::{Read, Write};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::mpsc;
use std::time::{Duration, Instant};

/// Keep Admission alive through this call. The enclosing signal scope owns the
/// final exit override and the single LEAN_CACHE_INTERRUPTED diagnostic.
pub(super) fn run(root: &Path, argv: &[OsString], receipt: &[u8], budget: Duration) -> u8 {
    let phases = env::var_os("STRATALINT_INSPECTOR_PHASES")
        .filter(|path| !path.is_empty())
        .map(PathBuf::from);
    let phases = phases.as_deref();
    let mut out = Forward::new(io::stdout(), phases, "STRATALINT_INSPECTOR_CHILD_STDOUT");
    let mut err = Forward::new(io::stderr(), phases, "STRATALINT_INSPECTOR_CHILD_STDERR");
    let result = (|| {
        out.write_all(receipt)?;
        out.flush()?;
        let mut cmd = invocation(root, argv)?;
        boundary(phases, &cmd, "start", None, None);
        let result = execute(&mut cmd, budget, &mut out, &mut err);
        match &result {
            Ok(code) => boundary(phases, &cmd, "finish", Some(*code), None),
            Err(error) => boundary(phases, &cmd, "finish", None, Some(error)),
        }
        result
    })();
    match result {
        Ok(code) => code,
        Err(error) => {
            if error.kind() != io::ErrorKind::Interrupted {
                let _ = writeln!(io::stderr(), "{error}");
            }
            report_process::signal_exit().unwrap_or(2)
        }
    }
}

fn invocation(root: &Path, argv: &[OsString]) -> io::Result<Command> {
    // Managed entrypoint arguments are UTF-8 strings, including replacement
    // characters for undecodable bytes. Never re-parse the command in a shell.
    let mut args = argv.iter().map(|arg| arg.to_string_lossy());
    let program = args
        .next()
        .ok_or_else(|| io::Error::other("missing writer command"))?;
    let mut cmd = if env::var_os("STRATALINT_CI_COMPUTE_BUDGET").is_some_and(|v| !v.is_empty())
        && env::var_os("STRATALINT_CI_COMPUTE_ACTIVE").as_deref() != Some(OsStr::new("1"))
    {
        let mut cmd = Command::new("python3");
        cmd.arg(root.join("tools/scripts/workflow/ci_compute.py"))
            .args(["run", "--"])
            .arg(program.as_ref());
        cmd
    } else {
        Command::new(program.as_ref())
    };
    cmd.current_dir(root);
    for arg in args {
        cmd.arg(arg.as_ref());
    }
    Ok(cmd)
}

fn execute(
    cmd: &mut Command,
    budget: Duration,
    out: &mut (impl Write + Send),
    err: &mut (impl Write + Send),
) -> io::Result<u8> {
    let interrupted = || io::Error::new(io::ErrorKind::Interrupted, "Report writer interrupted");
    if report_process::signal_exit().is_some() {
        return Err(interrupted());
    }
    let mut child = cmd
        .stdin(Stdio::inherit())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| command_error(cmd, e))?;
    let deadline = Instant::now() + budget;
    let stdout = child.stdout.take().expect("piped stdout");
    let stderr = child.stderr.take().expect("piped stderr");
    let mut process = report_process::Validator::new(child);
    let stop = AtomicBool::new(false);
    let counts = [AtomicUsize::new(0), AtomicUsize::new(0)];
    let (tx, rx) = mpsc::channel();

    // Keep cancellation independent of blocked consumers. A reader never
    // outlives the writer lock, including after the direct child has exited.
    std::thread::scope(|scope| {
        let result = (|| {
            std::thread::Builder::new().spawn_scoped(scope, || {
                let _ = tx.send(copy_pipe(stdout, out, &counts[0], &stop));
            })?;
            std::thread::Builder::new().spawn_scoped(scope, || {
                let _ = tx.send(copy_pipe(stderr, err, &counts[1], &stop));
            })?;
            let mut pending = 2;
            let failure = loop {
                if pending == 0 {
                    if let Some(status) = process.status()? {
                        return Ok(exit_status(status));
                    }
                }
                if report_process::signal_exit().is_some() {
                    break interrupted();
                }
                let remaining = deadline.saturating_duration_since(Instant::now());
                if remaining.is_zero() {
                    break io::Error::new(io::ErrorKind::TimedOut, format!(
                        "{} timed out after {} seconds; completion observations [stdout.bytes={}; stderr.bytes={}]",
                        cmd.get_program().to_string_lossy(), budget.as_secs(),
                        counts[0].load(Ordering::Relaxed), counts[1].load(Ordering::Relaxed)
                    ));
                }
                if let Ok(done) = rx.recv_timeout(remaining.min(Duration::from_millis(5))) {
                    pending -= 1;
                    if let Err(error) = done {
                        break error;
                    }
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

fn command_error(cmd: &Command, error: io::Error) -> io::Error {
    let program = cmd.get_program().to_string_lossy();
    let root = cmd.get_current_dir().expect("writer working directory");
    if error.raw_os_error().is_none() {
        return error;
    }
    let message = error.to_string();
    let detail = message.split(" (os error ").next().unwrap_or(&message);
    io::Error::new(
        error.kind(),
        format!(
            "An error occurred trying to start process '{program}' with working directory '{}'. {detail}",
            root.display()
        ),
    )
}

// The inspector's optional copies include the receipt but never change the
// command result. Disable a failed copy for the remainder of this stream.
struct Forward<W> {
    stream: W,
    copy: Option<PathBuf>,
}

impl<W: Write> Forward<W> {
    fn new(stream: W, phases: Option<&Path>, variable: &str) -> Self {
        let copy = phases.and_then(|_| {
            let mut path = env::var_os(variable).filter(|path| !path.is_empty())?;
            path.push(".cache");
            Some(PathBuf::from(path))
        });
        Self { stream, copy }
    }
}

impl<W: Write> Write for Forward<W> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        // Console.OpenStandardOutput/Error tolerate a closed consumer.
        if let Err(error) = self.stream.write_all(bytes) {
            if error.kind() != io::ErrorKind::BrokenPipe {
                return Err(error);
            }
        }
        if let Some(path) = &self.copy {
            if !append(path, bytes) {
                self.copy = None;
            }
        }
        Ok(bytes.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        match self.stream.flush() {
            Err(e) if e.kind() == io::ErrorKind::BrokenPipe => Ok(()),
            result => result,
        }
    }
}

fn append(path: &Path, bytes: &[u8]) -> bool {
    let result = OpenOptions::new()
        .create(true)
        .append(true)
        .open(path)
        .and_then(|mut file| file.write_all(bytes));
    if let Err(error) = result {
        let _ = writeln!(io::stderr(), "LEAN_CACHE_DIAGNOSTIC_UNAVAILABLE {error}");
        return false;
    }
    true
}

fn boundary(
    phases: Option<&Path>,
    cmd: &Command,
    boundary: &str,
    raw_exit: Option<u8>,
    error: Option<&io::Error>,
) {
    use serde::Serialize;
    let Some(path) = phases else { return };
    let mut now = libc::timespec {
        tv_sec: 0,
        tv_nsec: 0,
    };
    // SAFETY: clock_gettime writes one initialized timespec.
    if unsafe { libc::clock_gettime(libc::CLOCK_MONOTONIC, &mut now) } != 0 {
        return;
    }
    let error = error.map(|e| {
        let class = match e.kind() {
            io::ErrorKind::Interrupted => {
                return "System.Threading.Tasks.TaskCanceledException: A task was canceled."
                    .to_owned()
            }
            io::ErrorKind::TimedOut => "System.TimeoutException",
            io::ErrorKind::Other => "System.InvalidOperationException",
            _ => "System.ComponentModel.Win32Exception",
        };
        format!("{class}: {e}")
    });
    let event = serde_json::json!({
        "phase": "cache-child",
        "boundary": boundary,
        "monotonic_ms": now.tv_sec * 1000 + now.tv_nsec / 1_000_000,
        "command": cmd.get_program().to_string_lossy(),
        "arguments": cmd.get_args().map(OsStr::to_string_lossy).collect::<Vec<_>>(),
        "cwd": cmd.get_current_dir(),
        "raw_exit": raw_exit,
        "error": error,
    });
    let mut bytes = Vec::new();
    if event
        .serialize(&mut serde_json::Serializer::with_formatter(
            &mut bytes,
            report_admission::ReceiptFormat,
        ))
        .is_ok()
    {
        bytes.push(b'\n');
        append(path, &bytes);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::{BufRead, BufReader, Read};

    const PROBE: &str = "REPORT_COMMAND_TEST_ARGV";
    const RECEIPT: &[u8] = b"LEAN_CACHE receipt\n";

    // Use a private process group so parent-only and group signals cannot
    // reach the cargo harness or any parallel test.
    #[test]
    fn writer_probe() -> Result<()> {
        let Some(args) = env::var_os(PROBE) else {
            return Ok(());
        };
        // SAFETY: getpgrp takes no arguments and does not change the group.
        assert_eq!(unsafe { libc::getpgrp() }, std::process::id() as i32);
        let argv: Vec<String> = serde_json::from_slice(args.as_bytes())?;
        let argv: Vec<_> = argv.into_iter().map(OsString::from).collect();
        let ms = env::var("REPORT_COMMAND_TEST_MS")?.parse()?;
        let scope = report_process::start()?;
        let mut code = run(
            &env::current_dir()?,
            &argv,
            RECEIPT,
            Duration::from_millis(ms),
        );
        if let Some(signal) = scope.finish() {
            code = signal;
            eprintln!("LEAN_CACHE_INTERRUPTED exit={signal}");
        }
        std::process::exit(code.into());
    }

    fn probe(root: &Path, argv: &[&str]) -> Result<Command> {
        let name = concat!(module_path!(), "::writer_probe");
        let mut cmd = Command::new(env::current_exe()?);
        cmd.args(["--exact", name.split_once("::").unwrap().1, "--nocapture"])
            .process_group(0)
            .current_dir(root)
            .env_clear()
            .env("PATH", "/usr/bin:/bin")
            .env("FULL_BUILD", "1")
            .env("LAKE_ARTIFACT_CACHE", "local")
            .env("CURL", "client")
            .env("REPORT_COMMAND_TEST_MS", "4000")
            .env(PROBE, serde_json::to_string(argv)?);
        Ok(cmd)
    }

    #[test]
    fn receipt_and_both_streams_arrive_before_child_reads_inherited_stdin() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let script = r#"printf '\377out'; printf '\376err' >&2
            read -r value || exit 91
            printf '%s' "$value:$FULL_BUILD:$LAKE_ARTIFACT_CACHE:$CURL"
            exit 37"#;
        let mut child = probe(tmp.path(), &["/bin/sh", "-c", script])?
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .env("STRATALINT_INSPECTOR_PHASES", "phases")
            .env("STRATALINT_INSPECTOR_CHILD_STDOUT", "out")
            .env("STRATALINT_INSPECTOR_CHILD_STDERR", "err")
            .spawn()?;
        let mut stdout = BufReader::new(child.stdout.take().unwrap());
        let mut line = Vec::new();
        while line != RECEIPT {
            line.clear();
            assert_ne!(stdout.read_until(b'\n', &mut line)?, 0);
        }
        let mut bytes = [0; 4];
        stdout.read_exact(&mut bytes)?;
        assert_eq!(&bytes, b"\xffout");
        child.stderr.as_mut().unwrap().read_exact(&mut bytes)?;
        assert_eq!(&bytes, b"\xfeerr");
        child.stdin.take().unwrap().write_all(b"ok\n")?;
        assert_eq!(child.wait()?.code(), Some(37));
        let mut tail = Vec::new();
        stdout.read_to_end(&mut tail)?;
        assert_eq!(tail, b"ok:1:local:client");
        assert_eq!(
            fs::read(tmp.path().join("out.cache"))?,
            [RECEIPT, b"\xffout", &tail].concat()
        );
        assert_eq!(fs::read(tmp.path().join("err.cache"))?, b"\xfeerr");
        let phases = fs::read_to_string(tmp.path().join("phases"))?;
        let events = phases
            .lines()
            .map(serde_json::from_str::<serde_json::Value>)
            .collect::<serde_json::Result<Vec<_>>>()?;
        assert_eq!(events.len(), 2);
        assert_eq!(events[0]["boundary"], "start");
        assert_eq!(events[1]["raw_exit"], 37);
        Ok(())
    }

    #[test]
    fn compute_wrapper_preserves_arguments_and_only_wraps_once() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let root = tmp.path().canonicalize()?;
        let python = root.join("python3");
        fs::write(&python, "#!/bin/sh\nprintf '<%s>' \"$@\"\nexit 77\n")?;
        fs::set_permissions(&python, fs::Permissions::from_mode(0o755))?;
        for (budget, active, wrapped) in [("", "", false), ("0", "1", false), (" ", "01", true)] {
            let output = probe(&root, &["/bin/echo", "a b", "", "*"])?
                .env("PATH", &root)
                .env("STRATALINT_CI_COMPUTE_BUDGET", budget)
                .env("STRATALINT_CI_COMPUTE_ACTIVE", active)
                .output()?;
            let expected = if wrapped {
                format!(
                    "<{}/tools/scripts/workflow/ci_compute.py><run><--></bin/echo><a b><><*>",
                    root.display()
                )
            } else {
                "a b  *\n".to_string()
            };
            assert_eq!(output.status.code(), Some(if wrapped { 77 } else { 0 }));
            assert!(output
                .stdout
                .ends_with(&[RECEIPT, expected.as_bytes()].concat()));
        }
        Ok(())
    }

    #[test]
    fn only_parent_signals_override_child_status_and_print_interruption() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        for (signal, code) in [("INT", 130), ("TERM", 143)] {
            for target in ["$$", "$PPID", "0"] {
                let script = format!("printf ready; kill -{signal} {target}; exec sleep 8");
                let output = probe(tmp.path(), &["/bin/sh", "-c", &script])?.output()?;
                assert_eq!(output.status.code(), Some(code), "{output:?}");
                assert!(output.stdout.ends_with(b"ready"));
                if target == "$$" {
                    assert!(output.stderr.is_empty());
                } else {
                    assert_eq!(
                        output.stderr,
                        format!("LEAN_CACHE_INTERRUPTED exit={code}\n").as_bytes()
                    );
                }
            }
        }
        Ok(())
    }

    #[test]
    fn deadline_stops_the_live_tree_even_when_forwarding_is_blocked() -> Result<()> {
        struct Slow;
        impl Write for Slow {
            fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
                std::thread::sleep(Duration::from_millis(850));
                Ok(bytes.len())
            }
            fn flush(&mut self) -> io::Result<()> {
                Ok(())
            }
        }

        let root = tempfile::tempdir()?;
        let mut cmd = Command::new("/bin/sh");
        cmd.current_dir(root.path())
            .args(["-c", "printf x; (sleep 0.6; : > late) & wait"]);
        let result = execute(
            &mut cmd,
            Duration::from_millis(250),
            &mut Slow,
            &mut io::sink(),
        );
        assert_eq!(result.unwrap_err().kind(), io::ErrorKind::TimedOut);
        assert!(!root.path().join("late").exists());
        Ok(())
    }

    #[test]
    fn output_limit_rejects_the_overflowing_chunk_before_forwarding() -> Result<()> {
        use std::os::unix::net::UnixStream;
        let (read, mut write) = UnixStream::pair()?;
        write.write_all(b"x")?;
        drop(write);
        let mut out = Vec::new();
        let count = AtomicUsize::new(64 * 1024 * 1024);
        let result = copy_pipe(read, &mut out, &count, &AtomicBool::new(false));
        assert_eq!(
            result.unwrap_err().to_string(),
            "process output exceeded 67108864 bytes"
        );
        assert!(out.is_empty());
        Ok(())
    }

    #[test]
    fn receipt_survives_launch_failure_and_timeout_drains_an_inherited_pipe() -> Result<()> {
        let tmp = tempfile::tempdir()?;
        let missing = probe(tmp.path(), &["missing-report-writer"])?.output()?;
        assert_eq!(missing.status.code(), Some(2));
        assert!(missing.stdout.ends_with(RECEIPT));
        assert!(String::from_utf8(missing.stderr)?
            .contains("trying to start process 'missing-report-writer'"));
        let output = probe(
            tmp.path(),
            &["/bin/sh", "-c", "(sleep 0.5; printf late) & exit 11"],
        )?
        .env("REPORT_COMMAND_TEST_MS", "200")
        .output()?;
        assert_eq!(output.status.code(), Some(2));
        assert!(output.stdout.ends_with(b"late"));
        assert!(output
            .stderr
            .starts_with(b"/bin/sh timed out after 0 seconds"));
        Ok(())
    }
}
