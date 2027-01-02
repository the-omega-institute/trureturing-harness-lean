#![cfg(not(verus_keep_ghost))]

//! Exercise the supervisor entry in the selected frozen-refresh executable.
//! The worker is a copy and PATH tools are symlinks to this test. Use real child
//! processes, shared slot records, descriptor inheritance and per-run scratch.
use rustix::fs::{fcntl_getfl, fcntl_setfl, OFlags};
use rustix::io::{fcntl_dupfd_cloexec, fcntl_setfd, FdFlags};
use rustix::process::{kill_process, Pid, Signal};
use std::env;
use std::fs::{self, File, TryLockError};
use std::io::{self, BufRead, Read, Write};
use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};
use std::os::unix::fs::{symlink, MetadataExt};
use std::os::unix::net::UnixStream;
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{self, Child, Command, Output, Stdio};
use std::time::{Duration, Instant};

const PREPARER: &str = "trureturing-report-prepare";
const ROOTS: &str = "D5.First D5.Second";
const START: &str = "Thu Jan 1 00:00:00 2026";
const OUT: &[u8] = b"producer stdout \xff\n";
const ERR: &[u8] = b"producer stderr \xfe\n";
const STAGE: &str = "report-supervisor-lean-producer";
const LIMIT: &str = "STRATALINT_LEAN_MAX_CONCURRENCY";
const LOCK: &str = "STRATALINT_LOCK_TIMEOUT_SECONDS";
const BUILD: &str = "STRATALINT_BUILD_TIMEOUT_SECONDS";
const CLOCK: &str = "STRATALINT_SUPERVISOR_CLOCK";
const DEADLINE: &str = "PREFLIGHT_DEADLINE_AT";
const EXPIRED: &str = "PREFLIGHT_BUDGET_EXHAUSTED owner=outer-deadline";
const BULK_BYTES: usize = 512 * 1024 + 137;
const INCOMPLETE: &str = "report-supervisor: incomplete worker output";

fn batch() -> PathBuf {
    env::var_os("TEST_BATCH").unwrap().into()
}

fn double(tool: &str, args: &[String]) {
    match tool {
        // Advance only once the worker has flushed both streams. This also
        // works when admission or the monitor makes extra clock reads.
        "clock" => {
            assert!(args.is_empty());
            if env::var_os("INVALID_CLOCK").is_some() {
                println!("not an epoch");
                return;
            }
            if let Some(worker) = env::var_os("REDIRECT_ON_ADMISSION") {
                let worker = PathBuf::from(worker);
                if Path::new("state/slots/slot-1.lock/owner").is_file() && !worker.is_symlink() {
                    fs::rename(&worker, worker.with_extension("backup")).unwrap();
                    symlink(worker.with_extension("backup"), worker).unwrap();
                }
            }
            let ready = batch().join("ready").exists();
            println!("{}", if ready { 2_000_100_000 } else { 2_000_000_000 });
        }
        "ps" => {
            assert_eq!(env::var("LC_ALL").unwrap(), "C");
            let pid = args.last().unwrap();
            assert!(pid.parse::<u32>().unwrap() > 0);
            if args == ["-o", "lstart=", "-p", pid] {
                println!("{START}");
            } else {
                assert_eq!(args, ["-ww", "-o", "command=", "-p", pid]);
                println!("fixture supervisor");
            }
        }
        _ => panic!("unexpected {tool} invocation {args:?}"),
    }
}

fn check_marker() {
    let run = env::temp_dir().parent().unwrap().to_owned();
    let marker = File::open("/dev/fd/9").expect("missing inherited marker fd 9");
    let id = marker.metadata().unwrap();
    let expected = run.join("process.marker").metadata().unwrap();
    assert!(id.is_file());
    assert_eq!((id.dev(), id.ino()), (expected.dev(), expected.ino()));
}

fn check_guard(batch: &Path) {
    let fd: i32 = env::var("TEST_INSTALL_FD").unwrap().parse().unwrap();
    assert!(fd >= 10);
    let inherited = File::open(format!("/dev/fd/{fd}")).unwrap();
    let expected = File::open(batch.join("installation")).unwrap();
    let a = inherited.metadata().unwrap();
    let b = expected.metadata().unwrap();
    assert_eq!((a.dev(), a.ino()), (b.dev(), b.ino()));
    assert!(matches!(expected.try_lock(), Err(TryLockError::WouldBlock)));
    expected
        .try_lock_shared()
        .expect("shared reader must be admitted");
}

// The worker waits for its child to enter a new session before exiting.
// Only fd 9 identifies the child after reparenting. Its stdout is a private
// handshake with the worker, and its stderr is not a supervisor pipe.
fn detach() {
    let mut cmd = Command::new(env::current_exe().unwrap());
    cmd.env("TEST_DETACHED", "1")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::null());
    // SAFETY: setsid is async-signal-safe and has no pointer arguments.
    unsafe {
        cmd.pre_exec(|| {
            if libc::setsid() == -1 {
                return Err(io::Error::last_os_error());
            }
            Ok(())
        });
    }
    let mut child = cmd.spawn().unwrap();
    let mut ready = [0];
    child.stdout.take().unwrap().read_exact(&mut ready).unwrap();
    assert_eq!(ready, [1]);
    // The worker deliberately exits without waiting. The test process
    // observes the detached child's lifetime via a separate socket.
    drop(child);
}

fn detached() {
    check_marker();
    // SAFETY: this single-purpose grandchild has no other threads or
    // signal handlers. Force cleanup to reach the escalation path.
    assert_ne!(
        unsafe { libc::signal(libc::SIGTERM, libc::SIG_IGN) },
        libc::SIG_ERR
    );
    let fd: i32 = env::var("TEST_LIFETIME_FD").unwrap().parse().unwrap();
    // SAFETY: dup returns a fresh descriptor on success. Only this copy
    // of the test's inherited UnixStream is transferred into Rust ownership.
    let copy = unsafe { libc::dup(fd) };
    assert!(copy >= 0);
    // SAFETY: copy is the new, exclusively owned descriptor from dup.
    let mut life = unsafe { UnixStream::from_raw_fd(copy) };
    life.set_read_timeout(Some(Duration::from_secs(20)))
        .unwrap();
    life.write_all(b"live").unwrap();
    io::stdout().write_all(&[1]).unwrap();
    io::stdout().flush().unwrap();
    // The test closes its endpoint even on assertion failure.
    if life.read(&mut [0]).is_err() {
        let _ = life.write_all(b"timeout");
    }
}

// Use disjoint byte ranges without LF. A period coprime with the relay's
// block size makes a dropped block followed by a duplicate observable.
fn payload(base: u8) -> Vec<u8> {
    (0..BULK_BYTES).map(|i| base + (i % 113) as u8).collect()
}

fn worker(args: &[String]) {
    let batch = batch();
    let root = env::current_dir().unwrap();
    assert_eq!(batch.parent().unwrap(), root);
    assert_eq!(
        args,
        ["produce-scoped-report", ROOTS, batch.to_str().unwrap()]
    );
    let live = File::create_new(batch.join("active")).unwrap();
    live.try_lock().unwrap();
    let scratch = env::temp_dir();
    assert!(scratch.is_absolute() && scratch.is_dir(), "{scratch:?}");
    let run = scratch.parent().unwrap();
    assert_eq!(run.parent().unwrap(), root.join("state/runs"));
    check_marker();
    if env::var_os("TEST_INSTALL_FD").is_some() {
        check_guard(&batch);
    }
    if env::var_os("TEST_LIFETIME_FD").is_some() {
        detach();
    }
    File::create_new(scratch.join("private file")).unwrap();
    fs::write(
        batch.join("scratch"),
        scratch.as_os_str().as_encoded_bytes(),
    )
    .unwrap();
    io::stderr().write_all(ERR).unwrap();
    io::stderr().flush().unwrap();
    io::stdout().write_all(OUT).unwrap();
    io::stdout().flush().unwrap();
    if env::var_os("TEST_BULK").is_some() {
        std::thread::scope(|scope| {
            scope.spawn(|| io::stderr().write_all(&payload(128)).unwrap());
            io::stdout().write_all(&payload(11)).unwrap();
            io::stdout().flush().unwrap();
        });
    }
    File::create_new(batch.join("ready")).unwrap();
    if env::var_os("TEST_HOLD").is_some() {
        // An interrupted or timed-out supervisor must reap this worker.
        // Bound its lifetime even if a broken supervisor forgets cleanup.
        let (mut reader, _writer) = UnixStream::pair().unwrap();
        reader
            .set_read_timeout(Some(Duration::from_secs(20)))
            .unwrap();
        let _ = reader.read(&mut [0]);
        process::exit(83);
    }
    if let Ok(code) = env::var("TEST_EXIT") {
        process::exit(code.parse().unwrap());
    }
}

struct Fixture {
    binary: PathBuf,
    root: PathBuf,
}

impl Fixture {
    fn case(&self, name: &str, acquire: bool) -> Case {
        let batch = self.root.join(name);
        fs::create_dir(&batch).unwrap();
        let mut cmd = Command::new(&self.binary);
        cmd.current_dir(&self.root)
            .env_clear()
            .env("PATH", self.root.join("bin"))
            .env("TMPDIR", self.root.join("outside"))
            .env("STRATALINT_SUPERVISOR_ROOT", self.root.join("state"))
            .env("TEST_BATCH", &batch)
            .env(LIMIT, "1")
            .env(LOCK, "1")
            .env(BUILD, "10")
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .args(["--role", "lean-producer"]);
        if acquire {
            cmd.arg("--lean-slot");
        }
        cmd.arg("--")
            .arg(self.root.join("pinned tools").join(PREPARER))
            .args(["produce-scoped-report", ROOTS])
            .arg(&batch);
        Case { cmd, batch }
    }

    fn clean(&self) {
        for dir in ["state/runs", "state/slots", "outside"] {
            let path = self.root.join(dir);
            if path.exists() {
                assert_eq!(fs::read_dir(path).unwrap().count(), 0, "leftover {dir}");
            }
        }
    }
}

struct Case {
    cmd: Command,
    batch: PathBuf,
}

fn observation(err: &str) {
    let prefix = format!("RESOURCE_OBSERVATION stage={STAGE} ");
    let mut rows = err.lines().filter_map(|line| line.strip_prefix(&prefix));
    let mut fields = rows
        .next()
        .unwrap_or_else(|| panic!("missing resource row: {err}"))
        .split_whitespace();
    for key in [
        "disk_free_kb=",
        "fd_soft_limit=",
        "fd_peak=",
        "rss_peak_kb=",
    ] {
        let value = fields
            .next()
            .and_then(|field| field.strip_prefix(key))
            .unwrap_or_else(|| panic!("missing {key}: {err}"));
        assert!(value == "unknown" || value.parse::<u64>().is_ok(), "{err}");
    }
    assert!(fields.next().is_none() && rows.next().is_none(), "{err}");
}

impl Case {
    fn check(&self, mut output: Output, code: i32, started: bool, message: &str) {
        if self.cmd.get_envs().any(|(key, _)| key == "TEST_BULK") {
            for (bytes, prefix, value) in [
                (&mut output.stdout, OUT, 11),
                (&mut output.stderr, ERR, 128),
            ] {
                let end = prefix.len() + BULK_BYTES;
                assert!(bytes.len() >= end, "truncated stream: {}", bytes.len());
                assert!(
                    bytes.drain(prefix.len()..end).eq(payload(value)),
                    "corrupt stream after {prefix:?}"
                );
            }
        }
        let err = String::from_utf8_lossy(&output.stderr);
        assert_eq!(
            output.status.code(),
            Some(code),
            "{:?}: {output:?}",
            self.cmd
        );
        assert!(
            !err.contains("panicked") && err.contains(message),
            "{:?}: {err}",
            self.cmd
        );
        if started {
            assert_eq!(output.stdout, OUT, "{output:?}");
            assert_eq!(
                output
                    .stderr
                    .windows(ERR.len())
                    .filter(|w| *w == ERR)
                    .count(),
                1,
                "{err}"
            );
            observation(&err);
            let scratch = fs::read_to_string(self.batch.join("scratch")).unwrap();
            assert!(!Path::new(&scratch).exists(), "scratch leaked: {scratch}");
            File::open(self.batch.join("active"))
                .unwrap()
                .try_lock()
                .expect("worker still live");
        } else {
            assert!(output.stdout.is_empty(), "{output:?}");
            if message == EXPIRED || message.contains("holder pid=") {
                observation(&err);
            }
            assert_eq!(
                fs::read_dir(&self.batch).unwrap().count(),
                0,
                "worker ran: {err}"
            );
        }
        println!(
            "{} exit={code}",
            self.batch.file_name().unwrap().to_string_lossy()
        );
    }

    fn run(mut self, code: i32, started: bool, message: &str) {
        let result = self.cmd.output().unwrap();
        self.check(result, code, started, message);
    }

    fn start(&mut self) -> Child {
        self.cmd.env("TEST_HOLD", "1");
        let mut child = self.cmd.spawn().unwrap();
        let mut bytes = [0; OUT.len()];
        if let Err(error) = child.stdout.as_mut().unwrap().read_exact(&mut bytes) {
            panic!(
                "worker did not start: {error}: {:?}",
                child.wait_with_output().unwrap()
            );
        }
        assert_eq!(bytes, OUT);
        child
    }

    fn cancel(self, child: Child, signal: Signal, code: i32) {
        kill_process(Pid::from_child(&child), signal).unwrap();
        let mut output = child.wait_with_output().unwrap();
        // start consumed the live prefix. Keep checking for extra bytes.
        output.stdout.splice(..0, OUT.iter().copied());
        self.check(output, code, true, "");
    }
}

fn admission(f: &Fixture) {
    let slot = f.root.join("state/slots/slot-1.lock");
    let owner = slot.join("owner");
    // A #94 holder already owns the only slot and strips --lean-slot.
    fs::create_dir_all(&slot).unwrap();
    let prior = format!("{}|{START}\n", process::id());
    fs::write(&owner, &prior).unwrap();
    f.case("already admitted", false).run(0, true, "");
    assert_eq!(fs::read_to_string(&owner).unwrap(), prior);
    fs::write(&owner, format!("{}|previous incarnation\n", process::id())).unwrap();
    let mut reclaim = f.case("reused pid", true);
    reclaim.cmd.env("TEST_EXIT", "19");
    reclaim.run(19, true, "");
    f.clean();

    for (key, value) in [
        (LIMIT, "0"),
        (LIMIT, "65"),
        (LOCK, "0"),
        (BUILD, "86401"),
        (BUILD, "08"),
        (DEADLINE, "invalid"),
    ] {
        let mut bad = f.case(&format!("reject {key} {value}"), true);
        bad.cmd.env(key, value);
        bad.run(2, false, key);
    }
    let mut invalid = f.case("malformed clock", true);
    invalid
        .cmd
        .env(CLOCK, f.root.join("bin/clock"))
        .env("INVALID_CLOCK", "1");
    invalid.run(2, false, "non-integer epoch");
    let mut relative = f.case("relative clock", false);
    relative.cmd.env(CLOCK, "clock");
    relative.run(2, false, CLOCK);
    f.clean();

    let tool = f.root.join("pinned tools").join(PREPARER);
    let backup = tool.with_extension("backup");
    fs::rename(&tool, &backup).unwrap();
    f.case("missing worker", true).run(127, false, PREPARER);
    stalled_start(f, "missing", 127);
    fs::write(&tool, b"").unwrap();
    f.case("nonexecutable worker", true)
        .run(126, false, PREPARER);
    stalled_start(f, "nonexecutable", 126);
    fs::rename(&backup, &tool).unwrap();
    let mut redirected = f.case("redirect after admission", true);
    redirected
        .cmd
        .env(CLOCK, f.root.join("bin/clock"))
        .env("REDIRECT_ON_ADMISSION", &tool);
    redirected.run(126, false, PREPARER);
    assert!(tool.is_symlink());
    fs::remove_file(&tool).unwrap();
    fs::rename(&backup, &tool).unwrap();
    f.clean();
    let ps = f.root.join("bin/ps");
    let hidden = ps.with_extension("backup");
    fs::rename(&ps, &hidden).unwrap();
    f.case("no identity", true)
        .run(2, false, "could not identify lock owner");
    fs::rename(&hidden, &ps).unwrap();
    f.clean();
    let mut limit = f.case("inclusive limits", true);
    limit
        .cmd
        .env(LIMIT, "64")
        .env(LOCK, "86400")
        .env(BUILD, "86400");
    limit.run(0, true, "");
    f.clean();
}

fn deadlines(f: &Fixture) {
    let clock = f.root.join("bin/clock");
    let mut expired = f.case("expired before start", true);
    expired.cmd.env(CLOCK, &clock).env(DEADLINE, "2000000000");
    expired.run(2, false, EXPIRED);
    f.clean();
    for (name, seconds, deadline, diagnostic) in [
        ("inner deadline", "1", None, "build exceeded 1s"),
        ("octal deadline", "010", None, "build exceeded 8s"),
        ("outer deadline", "0", Some("2000000001"), EXPIRED),
    ] {
        let mut case = f.case(name, true);
        case.cmd
            .env(CLOCK, &clock)
            .env(BUILD, seconds)
            .env("TEST_HOLD", "1");
        if let Some(end) = deadline {
            case.cmd.env(DEADLINE, end);
        }
        case.run(124, true, diagnostic);
        f.clean();
    }
    f.case("after timeouts", true).run(0, true, "");
    f.clean();
}

fn contention(f: &Fixture) {
    let owner = f.root.join("state/slots/slot-1.lock/owner");
    let mut holder = f.case("holder", true);
    holder
        .cmd
        .env(CLOCK, f.root.join("bin/clock"))
        .env(BUILD, "0");
    let child = holder.start();
    let prior = fs::read_to_string(&owner).unwrap();
    assert_eq!(prior, format!("{}|{START}\n", child.id()));
    // The holder survives a clock jump larger than the default budget.
    let waiter = f.case("waiter", true);
    waiter.run(
        2,
        false,
        &format!("holder pid={} since={START} held_for=", child.id()),
    );
    assert_eq!(fs::read_to_string(&owner).unwrap(), prior);
    let mut second = f.case("second slot", true);
    second.cmd.env(LIMIT, "2");
    second.run(0, true, "");
    assert_eq!(fs::read_to_string(&owner).unwrap(), prior);
    holder.cancel(child, Signal::TERM, 143);
    f.clean();
    let mut hup = f.case("hangup", true);
    let child = hup.start();
    hup.cancel(child, Signal::HUP, 129);
    f.clean();
    let mut int = f.case("interrupt", false);
    let child = int.start();
    int.cancel(child, Signal::INT, 130);
    f.clean();
    f.case("after signals", true).run(0, true, "");
    f.clean();
}

fn inherit(file: &impl std::os::fd::AsFd) -> OwnedFd {
    let high = fcntl_dupfd_cloexec(file, 10).unwrap();
    fcntl_setfd(&high, FdFlags::empty()).unwrap();
    high
}

fn descriptors(f: &Fixture) {
    let mut case = f.case("installation lock", true);
    let lock = case.batch.join("installation");
    let guard = File::create_new(&lock).unwrap();
    guard.lock_shared().unwrap();
    let inherited = inherit(&guard);
    drop(guard);
    case.cmd
        .env("TEST_INSTALL_FD", inherited.as_raw_fd().to_string());
    let conflict = File::create_new(case.batch.join("other input")).unwrap();
    // Reserve 9 before spawn so it cannot be used by the exec error pipe.
    let reserved = fcntl_dupfd_cloexec(&conflict, 9).unwrap();
    let source = reserved.as_raw_fd();
    // SAFETY: the source remains live until spawn returns. dup2 and fcntl
    // are async-signal-safe, and this only changes the child's descriptors.
    unsafe {
        case.cmd.pre_exec(move || {
            if libc::dup2(source, 9) < 0 || libc::fcntl(9, libc::F_SETFD, 0) < 0 {
                return Err(io::Error::last_os_error());
            }
            Ok(())
        });
    }
    let child = case.cmd.spawn().unwrap();
    drop(inherited);
    case.check(child.wait_with_output().unwrap(), 0, true, "");
    File::open(lock)
        .unwrap()
        .try_lock()
        .expect("installation lock leaked");
    f.clean();
}

// Bound even a regression that blocks the supervisor in a sink write and
// prevents its own deadline from running. The worker does not inherit alarms.
fn bounded(cmd: &mut Command) {
    // SAFETY: alarm is async-signal-safe and applies only to the child.
    unsafe {
        cmd.pre_exec(|| {
            libc::alarm(12);
            Ok(())
        });
    }
}

fn broken_pipes(f: &Fixture) {
    for closed in ["stdout", "stderr"] {
        for (worker, expected) in [("19", 19), ("0", 125)] {
            let name = format!("closed {closed} exit {worker}");
            let mut case = f.case(&name, true);
            case.cmd.env("TEST_BULK", "1").env("TEST_EXIT", worker);
            let (reader, writer) = io::pipe().unwrap();
            drop(reader);
            let log = case.batch.join("stderr");
            if closed == "stdout" {
                // Diagnostics are best effort on a full pipe. Keep their sink
                // writable even if the test process is descheduled.
                case.cmd
                    .stdout(writer)
                    .stderr(File::create_new(&log).unwrap());
            } else {
                case.cmd.stderr(writer);
            }
            bounded(&mut case.cmd);
            let output = case.cmd.output().unwrap();
            assert_eq!(output.status.code(), Some(expected), "{name}");
            // The worker creates ready only after BOTH large writes finish.
            assert!(case.batch.join("ready").is_file(), "{name}: worker aborted");
            if closed == "stdout" {
                let prefix = [ERR, &payload(128)].concat();
                let stderr = fs::read(log).unwrap();
                let rest = stderr
                    .strip_prefix(prefix.as_slice())
                    .unwrap_or_else(|| panic!("{name}: corrupt stderr"));
                let err = std::str::from_utf8(rest).unwrap();
                observation(err);
                assert!(err.lines().any(|line| line == INCOMPLETE), "{name}: {err}");
            } else {
                assert!(
                    output.stdout == [OUT, &payload(11)].concat(),
                    "{name}: corrupt stdout"
                );
            }
            f.clean();
            println!("{name} exit={expected}");
        }
    }
}

// Fill a real pipe without assuming the host's pipe capacity. Restore the
// original flags so a blocking write in the supervisor is observable.
fn full_pipe() -> (io::PipeReader, io::PipeWriter, usize) {
    let (reader, mut writer) = io::pipe().unwrap();
    let flags = fcntl_getfl(&writer).unwrap();
    fcntl_setfl(&writer, flags | OFlags::NONBLOCK).unwrap();
    let mut filled = 0;
    for block in [&[0u8; 4096][..], &[0][..]] {
        loop {
            match writer.write(block) {
                Ok(0) => panic!("pipe fill made no progress"),
                Ok(n) => filled += n,
                Err(e) if e.kind() == io::ErrorKind::WouldBlock => break,
                Err(e) => panic!("pipe fill failed: {e}"),
            }
            assert!(filled <= 8 * 1024 * 1024);
        }
    }
    fcntl_setfl(&writer, flags).unwrap();
    (reader, writer, filled)
}

fn slow_tails(f: &Fixture) {
    for (name, expected) in [("tail released", 0), ("tail expired", 125)] {
        let mut case = f.case(name, true);
        let (mut reader, writer, filled) = full_pipe();
        case.cmd.stdout(writer).env("TEST_EXIT", "0");
        bounded(&mut case.cmd);
        let start = Instant::now();
        let mut child = case.cmd.spawn().unwrap();
        drop(case.cmd); // Only the supervisor may keep the write end open.
        let mut errors = io::BufReader::new(child.stderr.take().unwrap());
        let mut stderr = Vec::new();
        // stderr must progress despite the full stdout pipe. The worker holds
        // active from before ERR until exit, so no sleep guesses its lifetime.
        while !stderr.ends_with(ERR) {
            assert!(
                stderr.len() < 1024 && errors.read_until(b'\n', &mut stderr).unwrap() > 0,
                "{name}"
            );
        }
        let active = File::open(case.batch.join("active")).unwrap();
        active.lock().unwrap();
        assert!(case.batch.join("ready").is_file(), "{name}: worker aborted");
        let mut bytes = Vec::new();
        if expected == 0 {
            reader.read_to_end(&mut bytes).unwrap();
        }
        let status = child.wait().unwrap();
        assert_eq!(status.code(), Some(expected), "{name}");
        if expected != 0 {
            // Reject a supervisor that discards the tail on the first
            // blocked write instead of allowing the two-second drain.
            assert!(
                start.elapsed() >= Duration::from_secs(2),
                "{name}: early exit"
            );
            reader.read_to_end(&mut bytes).unwrap();
        }
        assert_eq!(
            bytes.iter().take_while(|&&b| b == 0).count(),
            filled,
            "{name}"
        );
        assert_eq!(
            &bytes[filled..],
            if expected == 0 { OUT } else { &[] },
            "{name}"
        );
        errors.read_to_end(&mut stderr).unwrap();
        let err = String::from_utf8_lossy(&stderr);
        observation(&err);
        assert_eq!(err.contains(INCOMPLETE), expected == 125, "{name}: {err}");
        f.clean();
        println!("{name} exit={expected}");
    }
}

// Resource or error diagnostics must not block releasing the lease if
// the consumer of stderr stops reading before the worker exits.
fn stalled_start(f: &Fixture, cause: &str, expected: i32) {
    for acquire in [true, false] {
        let name = format!("blocked diagnostics {cause} acquire={acquire}");
        let mut case = f.case(&name, acquire);
        let (reader, writer, _) = full_pipe();
        case.cmd.stderr(writer);
        bounded(&mut case.cmd);
        let result = case.cmd.output().unwrap();
        assert_eq!(result.status.code(), Some(expected), "{name}");
        assert!(result.stdout.is_empty());
        assert_eq!(fs::read_dir(case.batch).unwrap().count(), 0);
        drop(reader);
        f.clean();
        println!("{name} exit={expected}");
    }
}

fn full_diagnostic_sink(f: &Fixture) {
    let mut invalid = f.case("blocked config", false);
    let (blocked, full, _) = full_pipe();
    invalid.cmd.stderr(full).env(BUILD, "08");
    bounded(&mut invalid.cmd);
    let failure = invalid.cmd.output().unwrap();
    assert_eq!(failure.status.code(), Some(2));
    assert_eq!(fs::read_dir(&invalid.batch).unwrap().count(), 0);
    drop(blocked);
    f.clean();
    println!("blocked config exit=2");
    let mut case = f.case("blocked diagnostics", true);
    let (reader, writer, _) = full_pipe();
    case.cmd.stderr(writer);
    bounded(&mut case.cmd);
    let result = case.cmd.output().unwrap();
    assert_eq!(result.status.code(), Some(125));
    assert_eq!(result.stdout, OUT);
    assert!(case.batch.join("ready").is_file());
    drop(reader);
    f.clean();
    println!("blocked diagnostics exit=125");
}

fn streams_and_cleanup(f: &Fixture) {
    let mut bulk = f.case("concurrent streams", true);
    bulk.cmd.env("TEST_BULK", "1").env("TEST_EXIT", "23");
    bulk.run(23, true, "");
    f.clean();

    let mut case = f.case("detached marker", true);
    let (mut observer, peer) = UnixStream::pair().unwrap();
    // Darwin can reject setsockopt once all copies of the peer are gone.
    observer
        .set_read_timeout(Some(Duration::from_secs(3)))
        .unwrap();
    let inherited = inherit(&peer);
    drop(peer);
    case.cmd
        .env("TEST_LIFETIME_FD", inherited.as_raw_fd().to_string());
    let child = case.cmd.spawn().unwrap();
    drop(inherited);
    case.check(child.wait_with_output().unwrap(), 0, true, "");
    let mut record = Vec::new();
    observer
        .read_to_end(&mut record)
        .expect("detached process survived supervision");
    assert_eq!(record, b"live");
    f.clean();
    f.case("after detached cleanup", true).run(0, true, "");
    f.clean();
}

fn main() {
    let args: Vec<_> = env::args().collect();
    let tool = Path::new(&args[0]).file_name().unwrap().to_str().unwrap();
    if env::var_os("TEST_DETACHED").is_some() {
        return detached();
    }
    if tool == PREPARER {
        return worker(&args[1..]);
    }
    if env::var_os("TEST_BATCH").is_some() {
        return double(tool, &args[1..]);
    }
    let start = Instant::now();
    let temp = tempfile::Builder::new()
        .prefix("supervisor host ")
        .tempdir()
        .unwrap();
    let root = temp.path().canonicalize().unwrap();
    let binary = env::var_os("FROZEN_REFRESH_BINARY")
        .unwrap_or_else(|| env!("CARGO_BIN_EXE_trureturing-frozen-refresh").into());
    let fixture = Fixture {
        binary: fs::canonicalize(binary).unwrap(),
        root,
    };
    for dir in ["bin", "pinned tools", "outside"] {
        fs::create_dir(fixture.root.join(dir)).unwrap();
    }
    for name in ["ps", "clock"] {
        symlink(
            env::current_exe().unwrap(),
            fixture.root.join("bin").join(name),
        )
        .unwrap();
    }
    fs::copy(
        env::current_exe().unwrap(),
        fixture.root.join("pinned tools").join(PREPARER),
    )
    .unwrap();
    admission(&fixture);
    descriptors(&fixture);
    broken_pipes(&fixture);
    slow_tails(&fixture);
    full_diagnostic_sink(&fixture);
    streams_and_cleanup(&fixture);
    deadlines(&fixture);
    contention(&fixture);
    println!("supervisor cases passed in {:?}", start.elapsed());
}
