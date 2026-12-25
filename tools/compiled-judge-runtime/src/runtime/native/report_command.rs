//! The FULL_BUILD writer inherits the admitted workspace and environment.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(code => ensures
    signal.is_none() ==> code == 2,
    signal.is_some() ==> code == signal.unwrap(),
))]
fn command_failure(signal: Option<u8>) -> u8 {
    match signal {
        Some(code) => code,
        None => 2,
    }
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
    let mut observation = report_observation::Observation::current();
    let (mut out, mut err) = observation.streams(io::stdout(), io::stderr());
    let result = (|| {
        out.write_all(receipt)?;
        out.flush()?;
        let mut cmd = invocation(root, argv)?;
        observation.start(&cmd);
        let result = execute(&mut cmd, budget, &mut out, &mut err);
        observation.finish(&cmd, result.as_ref().copied());
        result
    })();
    match result {
        Ok(code) => code,
        Err(error) => {
            if error.kind() != io::ErrorKind::Interrupted {
                let _ = writeln!(io::stderr(), "{error}");
            }
            command_failure(report_process::signal_exit())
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

#[cfg(not(verus_keep_ghost))]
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
        .map_err(|e| io::Error::new(e.kind(), report_observation::launch_message(cmd, &e)))?;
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
                let _ = tx.send((0, copy_pipe(stdout, out, &counts[0], &stop)));
            })?;
            std::thread::Builder::new().spawn_scoped(scope, || {
                let _ = tx.send((1, copy_pipe(stderr, err, &counts[1], &stop)));
            })?;
            let mut pending = 2;
            let mut complete = [false; 2];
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
    process: &mut report_process::Validator,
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
                // A group signal can terminate the sender with the same status
                // before the parent's handler runs. Keep the sender alive until
                // the parent observes the signal and settles the writer.
                let guard = if target == "0" {
                    "trap '' INT TERM; "
                } else {
                    ""
                };
                let script = format!("{guard}printf ready; kill -{signal} {target}; exec sleep 8");
                let output = probe(tmp.path(), &["/bin/sh", "-c", &script])?.output()?;
                assert_eq!(
                    output.status.code(),
                    Some(code),
                    "{signal} {target}: {output:?}"
                );
                assert!(
                    output.stdout.ends_with(b"ready"),
                    "{signal} {target}: {output:?}"
                );
                if target == "$$" {
                    assert!(output.stderr.is_empty(), "{signal} {target}: {output:?}");
                } else {
                    assert_eq!(
                        output.stderr,
                        format!("LEAN_CACHE_INTERRUPTED exit={code}\n").as_bytes(),
                        "{signal} {target}: {output:?}"
                    );
                }
            }
            // A normal exit carrying the conventional signal code is silent too.
            let script = format!("exit {code}");
            let output = probe(tmp.path(), &["/bin/sh", "-c", &script])?.output()?;
            assert_eq!(output.status.code(), Some(code), "{output:?}");
            assert!(output.stderr.is_empty(), "{output:?}");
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
    fn timeout_observes_each_pipe_before_cleanup_and_keeps_the_diagnostic_out_of_tee() -> Result<()>
    {
        let tmp = tempfile::tempdir()?;
        let script = "printf out; printf error >&2; exec 1>&-; exec sleep 5";
        let output = probe(tmp.path(), &["/bin/sh", "-c", script])?
            .env("REPORT_COMMAND_TEST_MS", "350")
            .env("STRATALINT_INSPECTOR_PHASES", "phases")
            .env("STRATALINT_INSPECTOR_CHILD_STDOUT", "out")
            .env("STRATALINT_INSPECTOR_CHILD_STDERR", "err")
            .output()?;
        assert_eq!(output.status.code(), Some(2));
        let expected = [RECEIPT, b"out"].concat();
        assert!(output.stdout.ends_with(&expected));
        assert_eq!(fs::read(tmp.path().join("out.cache"))?, expected);
        assert_eq!(fs::read(tmp.path().join("err.cache"))?, b"error");
        let stderr = String::from_utf8(output.stderr)?;
        let diagnostic = stderr
            .strip_prefix("error")
            .unwrap()
            .strip_suffix('\n')
            .unwrap();
        assert!(
            diagnostic.starts_with("/bin/sh timed out after 0 seconds; completion observations [")
        );
        assert!(
            diagnostic.contains("stdout.bytes=3; stdout.eof=observed; stdout.complete=completed")
        );
        assert!(diagnostic.contains("stderr.bytes=5; stderr.eof=unknown; stderr.complete=unknown"));
        assert!(diagnostic.contains("exit-wait.complete=unknown; has-exited.before-cleanup=false"));
        let phases = fs::read_to_string(tmp.path().join("phases"))?;
        let finish: serde_json::Value = serde_json::from_str(phases.lines().last().unwrap())?;
        assert_eq!(finish["boundary"], "finish");
        assert!(finish["raw_exit"].is_null());
        assert_eq!(
            finish["error"],
            format!("System.TimeoutException: {diagnostic}")
        );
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
        let stderr = String::from_utf8(output.stderr)?;
        assert!(stderr.starts_with("/bin/sh timed out after 0 seconds"));
        assert!(stderr.contains("stdout.bytes=0; stdout.eof=unknown"));
        assert!(stderr.contains("exit-wait.complete=completed; has-exited.before-cleanup=true"));
        Ok(())
    }
}
