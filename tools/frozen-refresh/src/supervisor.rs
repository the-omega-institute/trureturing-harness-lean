//! Private A32 invocation. A pinned slot holder either delegates admission
//! or omits its switch and stays alive for the duration of this process.
#![cfg(not(verus_keep_ghost))]
use crate::observation::{self, Observation};
use crate::policy::{admission, completion, deadline, Admission};
use crate::slots;
use rustix::fs::{access, Access};
use rustix::process::{kill_process_group, waitid, Pid, Signal, WaitId, WaitIdOptions};
use std::env;
use std::ffi::{OsStr, OsString};
use std::fs::{self, File};
use std::io::{self, Read, Write};
use std::os::fd::{AsRawFd, RawFd};
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicU8, Ordering};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

static INTERRUPT: AtomicU8 = AtomicU8::new(0);

extern "C" fn interrupt(sig: libc::c_int) {
    let _ = INTERRUPT.compare_exchange(0, sig as u8, Ordering::Relaxed, Ordering::Relaxed);
}

fn cancelled() -> bool {
    INTERRUPT.load(Ordering::Relaxed) != 0
}

fn install_handlers() -> io::Result<()> {
    // The process handles a single supervised command. The signal callback
    // only records the first request. All cleanup runs in the main thread.
    // Even an invoking shell which ignored SIGCHLD must leave us a
    // waitable group leader until we have finished signalling its group.
    for sig in [libc::SIGHUP, libc::SIGINT, libc::SIGTERM, libc::SIGCHLD] {
        unsafe {
            let mut action: libc::sigaction = std::mem::zeroed();
            action.sa_sigaction = if sig == libc::SIGCHLD {
                libc::SIG_DFL
            } else {
                interrupt as *const () as libc::sighandler_t
            };
            libc::sigemptyset(&mut action.sa_mask);
            if libc::sigaction(sig, &action, std::ptr::null_mut()) == -1 {
                return Err(io::Error::last_os_error());
            }
        }
    }
    Ok(())
}

fn configured(key: &str) -> Option<OsString> {
    env::var_os(key).filter(|s| !s.is_empty())
}

fn decimal(value: &OsStr) -> Option<u64> {
    let text = value.to_str()?;
    if text.is_empty() || !text.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    text.parse().ok()
}

// The #94 holder delegates zero-prefixed build budgets. Unlike the
// explicitly decimal outer deadline, those use shell integer syntax.
fn setting_value(text: &OsStr, max: u64, build: bool) -> Option<u64> {
    let value = text.to_str()?;
    let seconds = if value.starts_with('0') {
        if !build {
            return None;
        }
        u64::from_str_radix(value, 8).ok()?
    } else {
        decimal(text)?
    };
    (seconds <= max).then_some(seconds)
}

fn setting(key: &str, default: u64, max: u64, build: bool) -> io::Result<u64> {
    let Some(value) = configured(key) else {
        return Ok(default);
    };
    let min = u64::from(!build);
    setting_value(&value, max, build)
        .ok_or_else(|| io::Error::other(format!("{key} must be {min}..{max}")))
}

struct Config {
    root: PathBuf,
    capacity: usize,
    wait: u64,
    build: u64,
    outer: Option<u64>,
    clock: Option<PathBuf>,
}

impl Config {
    fn read() -> io::Result<Self> {
        let capacity = setting("STRATALINT_LEAN_MAX_CONCURRENCY", 5, 64, false)? as usize;
        let wait = setting("STRATALINT_LOCK_TIMEOUT_SECONDS", 7200, 86400, false)?;
        let build = setting("STRATALINT_BUILD_TIMEOUT_SECONDS", 7200, 86400, true)?;
        let outer = configured("PREFLIGHT_DEADLINE_AT")
            .map(|raw| {
                decimal(&raw)
                    .filter(|_| raw.len() <= 11)
                    .ok_or_else(|| io::Error::other("invalid PREFLIGHT_DEADLINE_AT"))
            })
            .transpose()?;
        let clock = configured("STRATALINT_SUPERVISOR_CLOCK").map(PathBuf::from);
        if let Some(path) = &clock {
            if !path.is_absolute() || !path.is_file() || access(path, Access::EXEC_OK).is_err() {
                return Err(io::Error::other(
                    "STRATALINT_SUPERVISOR_CLOCK must be an absolute executable",
                ));
            }
        }
        let root = configured("STRATALINT_SUPERVISOR_ROOT")
            .map(PathBuf::from)
            .unwrap_or_else(|| {
                let temp = if Path::new("/private/tmp").is_dir() {
                    "/private/tmp"
                } else {
                    "/tmp"
                };
                Path::new(temp).join(format!(
                    "stratalint-report-supervisor-{}",
                    rustix::process::getuid().as_raw()
                ))
            });
        Ok(Self {
            root,
            capacity,
            wait,
            build,
            outer,
            clock,
        })
    }

    fn now(&self) -> io::Result<u64> {
        let Some(tool) = &self.clock else {
            return SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .map(|t| t.as_secs())
                .map_err(io::Error::other);
        };
        let output = Command::new(tool).stderr(Stdio::inherit()).output()?;
        if !output.status.success() {
            return Err(io::Error::other("clock source failed"));
        }
        std::str::from_utf8(&output.stdout)
            .ok()
            .and_then(|s| decimal(OsStr::new(s.trim_end_matches('\n'))))
            .ok_or_else(|| io::Error::other("clock source returned a non-integer epoch"))
    }
}

// A full worker stderr sink must not block cancellation, deadline
// enforcement or release of the slot. Each fixed diagnostic fits
// in one portable PIPE_BUF write. Give the consumer one sampling
// interval to drain a burst. Do not change shared file flags.
pub(super) fn diagnostic(line: &str) {
    let mut fd = libc::pollfd {
        fd: 2,
        events: libc::POLLOUT,
        revents: 0,
    };
    // SAFETY: fd is a single initialized pollfd. The message slice
    // is valid for the whole call and the descriptor is borrowed.
    unsafe {
        if line.len() <= 512 && libc::poll(&mut fd, 1, 100) == 1 && fd.revents & libc::POLLOUT != 0
        {
            libc::write(2, line.as_ptr().cast(), line.len());
        }
    }
}

fn expired(outer: bool, seconds: u64) {
    if outer {
        diagnostic("PREFLIGHT_BUDGET_EXHAUSTED owner=outer-deadline\n");
    } else {
        diagnostic(&format!("report-supervisor: build exceeded {seconds}s wall-clock budget; terminating to release the lean slot (#403)\n"));
    }
}

fn request(args: &[OsString]) -> io::Result<(bool, &[OsString])> {
    let Some((role, rest)) = args.split_first() else {
        return Err(io::Error::other("missing role"));
    };
    let delegated = rest.first().is_some_and(|s| s == "--lean-slot");
    let payload = &rest[usize::from(delegated)..];
    let valid = role == "lean-producer"
        && matches!(payload,[sep,exe,cmd,roots,batch]
        if sep == "--" && Path::new(exe).is_absolute() && cmd == "produce-scoped-report" &&
        !roots.is_empty() && Path::new(batch).is_absolute());
    match admission(valid, delegated) {
        Admission::Reject => Err(io::Error::other("invalid frozen producer request")),
        Admission::Held => Ok((false, &payload[1..])),
        Admission::Acquire => Ok((true, &payload[1..])),
    }
}

// Keep descriptor 9 occupied across spawn so Rust's internal exec-error
// pipe cannot use it. Do not replace an inherited parent lock here.
fn reserve_marker(marker: &Path) -> io::Result<File> {
    File::create_new(marker)?;
    let file = File::open(marker)?;
    if file.as_raw_fd() == 9 {
        return Ok(file);
    }
    Ok(rustix::io::fcntl_dupfd_cloexec(&file, 9)?.into())
}

fn launch(args: &[OsString], scratch: &Path, marker: &File) -> io::Result<Child> {
    let mut cmd = Command::new(&args[0]);
    cmd.args(&args[1..])
        .env("TMPDIR", scratch)
        .process_group(0)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let fd = marker.as_raw_fd();
    // The marker is a read-only file. Only the child replaces its fd 9.
    // Both calls are async-signal-safe, and dup2 clears close-on-exec.
    unsafe {
        cmd.pre_exec(move || {
            let result = if fd == 9 {
                libc::fcntl(fd, libc::F_SETFD, 0)
            } else {
                libc::dup2(fd, 9)
            };
            if result < 0 {
                return Err(io::Error::last_os_error());
            }
            Ok(())
        });
    }
    cmd.spawn()
}

// Keep a bounded buffer per stream. Poll the destination before writing
// one portable atomic pipe unit. A slow reader of one stream must not
// suppress the deadline, cancellation, or progress on the other stream.
struct Relay<R> {
    source: R,
    destination: RawFd,
    pending: [u8; 4096],
    start: usize,
    end: usize,
    done: bool,
    failed: bool,
}

impl<R: Read + AsRawFd> Relay<R> {
    fn new(source: R, destination: RawFd) -> Self {
        Self {
            source,
            destination,
            pending: [0; 4096],
            start: 0,
            end: 0,
            done: false,
            failed: false,
        }
    }
    fn interest(&self) -> libc::pollfd {
        let (fd, events) = if self.done {
            (-1, 0)
        } else if self.start == self.end {
            (self.source.as_raw_fd(), libc::POLLIN)
        } else {
            (self.destination, libc::POLLOUT)
        };
        libc::pollfd {
            fd,
            events,
            revents: 0,
        }
    }
    fn ready(&mut self) {
        let reading = self.start == self.end;
        let result = if reading {
            self.source.read(&mut self.pending)
        } else {
            let len = (self.end - self.start).min(512);
            // SAFETY: the pending bytes are initialized and the borrowed
            // destination stays open. Never change shared status flags.
            let n = unsafe {
                libc::write(
                    self.destination,
                    self.pending[self.start..].as_ptr().cast(),
                    len,
                )
            };
            if n < 0 {
                Err(io::Error::last_os_error())
            } else {
                Ok(n as usize)
            }
        };
        match result {
            Err(e)
                if matches!(
                    e.kind(),
                    io::ErrorKind::Interrupted | io::ErrorKind::WouldBlock
                ) => {}
            Ok(n) if reading => {
                self.done = n == 0;
                self.start = 0;
                self.end = if self.failed { 0 } else { n };
            }
            Ok(n) if n > 0 => self.start += n,
            _ => {
                // A closed sink must not kill the producer or starve its
                // other stream. Continue draining this pipe to EOF.
                self.failed = true;
                self.done = reading;
                self.start = self.end;
            }
        }
    }
}

struct Relays {
    stdout: Relay<std::process::ChildStdout>,
    stderr: Relay<std::process::ChildStderr>,
}

impl Relays {
    fn new(child: &mut Child) -> Self {
        Self {
            stdout: Relay::new(child.stdout.take().expect("piped stdout"), 1),
            stderr: Relay::new(child.stderr.take().expect("piped stderr"), 2),
        }
    }
    fn readers(&self) -> [RawFd; 2] {
        [
            self.stdout.source.as_raw_fd(),
            self.stderr.source.as_raw_fd(),
        ]
    }
    fn finished(&self) -> bool {
        self.stdout.done && self.stderr.done
    }
    fn delivered(&self) -> bool {
        self.finished() && !self.stdout.failed && !self.stderr.failed
    }
    fn relay(&mut self, ms: i32) -> io::Result<()> {
        let mut pipes = [self.stdout.interest(), self.stderr.interest()];
        // These two borrowed descriptors stay open throughout the call.
        if unsafe { libc::poll(pipes.as_mut_ptr(), 2, ms) } < 0 {
            let error = io::Error::last_os_error();
            if error.kind() == io::ErrorKind::Interrupted {
                return Ok(());
            }
            return Err(error);
        }
        if pipes[0].revents != 0 {
            self.stdout.ready();
        }
        if pipes[1].revents != 0 {
            self.stderr.ready();
        }
        Ok(())
    }
}

fn exited(pid: Pid) -> io::Result<bool> {
    let options = WaitIdOptions::EXITED | WaitIdOptions::NOHANG | WaitIdOptions::NOWAIT;
    match waitid(WaitId::Pid(pid), options) {
        Ok(s) => Ok(s.is_some()),
        Err(rustix::io::Errno::INTR) => Ok(false),
        Err(e) => Err(e.into()),
    }
}

fn monitor(
    pid: Pid,
    config: &Config,
    end: Option<u64>,
    obs: &mut Observation,
    pipes: &mut Relays,
) -> io::Result<bool> {
    let mut next = Instant::now();
    while !cancelled() && !exited(pid)? {
        if Instant::now() >= next {
            obs.sample();
            if let Some(limit) = end {
                if config.now()? >= limit && !exited(pid)? {
                    return Ok(true);
                }
            }
            next = Instant::now() + Duration::from_millis(100);
        }
        pipes.relay(50)?;
    }
    Ok(false)
}

fn supervise(
    mut worker: Child,
    marker: &Path,
    config: &Config,
    end: Option<u64>,
) -> io::Result<u8> {
    let pid = Pid::from_child(&worker);
    let mut pipes = Relays::new(&mut worker);
    let mut obs = Observation::new(worker.id(), marker, pipes.readers());
    let outcome = monitor(pid, config, end, &mut obs, &mut pipes);
    // A NOWAIT observation leaves the leader and process-group identity
    // reserved until cleanup is finished. Always clean up on monitor errors.
    obs.sample();
    obs.signal_known(libc::SIGTERM);
    let _ = kill_process_group(pid, Signal::TERM);
    let grace = Instant::now() + Duration::from_millis(200);
    while Instant::now() < grace {
        if pipes.finished() && exited(pid).unwrap_or(false) && !obs.any_live() {
            break;
        }
        if pipes.relay(20).is_err() {
            break;
        }
    }
    obs.sample();
    obs.signal_known(libc::SIGKILL);
    let _ = kill_process_group(pid, Signal::KILL);
    let _ = worker.kill();
    // Keep the leader unreaped until no owned workers remain. Recheck
    // detached descendants even when both relay descriptors reached EOF.
    let drain = Instant::now() + Duration::from_secs(2);
    let mut next_check = Instant::now();
    let mut quiet = false;
    while Instant::now() < drain {
        if Instant::now() >= next_check {
            quiet = exited(pid).unwrap_or(false) && !obs.any_live();
            if !quiet {
                obs.signal_known(libc::SIGKILL);
            }
            next_check = Instant::now() + Duration::from_millis(50);
        }
        if quiet && pipes.finished() {
            break;
        }
        if pipes.relay(25).is_err() {
            std::thread::sleep(Duration::from_millis(25));
        }
    }
    let incomplete = !quiet && obs.any_live();
    let status = worker.wait();
    if matches!(outcome, Ok(true)) {
        expired(end == config.outer, config.build);
    }
    obs.finish();
    let status = status?;
    if incomplete {
        diagnostic("report-supervisor: worker cleanup incomplete\n");
    }
    if !pipes.delivered() {
        diagnostic("report-supervisor: incomplete worker output\n");
    }
    let code = status
        .code()
        .unwrap_or_else(|| 128 + status.signal().unwrap_or(1)) as u8;
    Ok(completion(
        INTERRUPT.load(Ordering::Relaxed),
        outcome?,
        crate::policy::worker_result(code, !incomplete, pipes.delivered()),
    ))
}

fn run(args: &[OsString]) -> io::Result<u8> {
    let (delegated, worker) = request(args)?;
    let config = Config::read()?;
    install_handlers()?;
    let runs = config.root.join("runs");
    let pool = config.root.join("slots");
    fs::create_dir_all(&runs)?;
    fs::create_dir_all(&pool)?;
    let run = tempfile::Builder::new()
        .prefix("run.")
        .tempdir_in(runs.canonicalize()?)?;
    let scratch = run.path().join("scratch");
    fs::create_dir(&scratch)?;
    let marker = run.path().join("process.marker");
    let file = reserve_marker(&marker)?;
    let mut started = false;
    let mut lease = None;
    let result = (|| {
        if delegated {
            lease = Some(slots::acquire(
                &pool,
                config.capacity,
                config.wait,
                || config.now(),
                cancelled,
            )?);
        }
        // The original observation window begins after admission. Waiting
        // for the pool does not consume the separate worker time budget.
        let observed = config.now()?;
        let start = if config.build > 0 {
            config.now()?
        } else {
            observed
        };
        if let Some(outer) = config.outer {
            if outer <= config.now()? {
                expired(true, config.build);
                return Ok(2);
            }
        }
        let end = deadline(start, config.build, config.outer);
        if cancelled() {
            return Ok(2);
        }
        let child = match launch(worker, &scratch, &file) {
            Ok(c) => c,
            Err(err) => {
                let _ = writeln!(
                    io::stderr(),
                    "report-supervisor: {}: {err}",
                    Path::new(&worker[0]).display()
                );
                return Ok(match err.kind() {
                    io::ErrorKind::NotFound => 127,
                    io::ErrorKind::PermissionDenied => 126,
                    _ => 125,
                });
            }
        };
        started = true;
        supervise(child, &marker, &config, end)
    })();
    if !started {
        observation::idle();
    }
    drop(file);
    drop(run);
    drop(lease);
    result
}

pub fn entry(args: &[OsString]) -> std::process::ExitCode {
    // This is an isolated invocation. No threads exist at this point.
    env::set_var("LC_ALL", "C");
    let code = match run(args) {
        Ok(status) => status,
        Err(err) => {
            if !cancelled() {
                let _ = writeln!(io::stderr(), "report-supervisor: {err}");
            }
            2
        }
    };
    completion(INTERRUPT.load(Ordering::Relaxed), false, code).into()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn delegated_settings_preserve_the_build_clock_radix() {
        for (value, expected) in [
            ("0", Some(0)),
            ("00", Some(0)),
            ("010", Some(8)),
            ("08", None),
            ("0250600", Some(86400)),
            ("0250601", None),
            ("+1", None),
            ("", None),
        ] {
            assert_eq!(
                setting_value(OsStr::new(value), 86400, true),
                expected,
                "{value}"
            );
            assert_eq!(setting_value(OsStr::new(value), 86400, false), None);
        }
        assert_eq!(decimal(OsStr::new("010")), Some(10));
    }

    #[test]
    fn only_the_two_ordinary_producer_forms_are_valid() {
        let original = [
            "lean-producer",
            "--lean-slot",
            "--",
            "/bin path/prepare",
            "produce-scoped-report",
            "A B",
            "/batch with spaces",
        ]
        .map(OsString::from);
        let (delegated, worker) = request(&original).unwrap();
        assert!(delegated);
        assert_eq!(worker, &original[3..]);
        let mut held = original.to_vec();
        held.remove(1);
        let (delegated, other) = request(&held).unwrap();
        assert!(!delegated);
        assert_eq!(other, worker);
        for (index, bad) in [
            "compiler",
            "--other",
            "stop",
            "relative",
            "measure-dependencies",
            "",
            ".",
        ]
        .iter()
        .enumerate()
        {
            let mut changed = original.clone();
            changed[index] = OsString::from(bad);
            assert!(request(&changed).is_err());
        }
        for n in 0..original.len() {
            assert!(request(&original[..n]).is_err());
        }
        held.push(OsString::from("extra"));
        assert!(request(&held).is_err());
    }

    #[test]
    fn outer_deadline_survives_disabled_timer_and_clock_overflow() {
        assert_eq!(deadline(5, 0, None), None);
        assert_eq!(deadline(5, 0, Some(0)), Some(0));
        assert_eq!(deadline(5, 5, Some(11)), Some(10));
        assert_eq!(deadline(5, 5, Some(9)), Some(9));
        assert_eq!(deadline(u64::MAX, 1, None), Some(u64::MAX));
        assert_eq!(deadline(u64::MAX, 1, Some(1)), Some(1));
        for sig in [0, 1, 2, 15] {
            for timed_out in [false, true] {
                for code in 0..=255u8 {
                    let expected = match (sig, timed_out) {
                        (0, false) => code,
                        (0, true) => 124,
                        _ => 128 + sig,
                    };
                    assert_eq!(completion(sig, timed_out, code), expected);
                }
            }
        }
    }
}
