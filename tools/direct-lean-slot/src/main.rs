#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#[cfg(not(verus_keep_ghost))]
mod direct {
    use crate::{policy, supervise};
    use std::env;
    use std::ffi::{OsStr, OsString};
    use std::fs::{File, OpenOptions, TryLockError};
    use std::io;
    use std::os::unix::ffi::OsStringExt;
    use std::path::{Path, PathBuf};
    use std::process::{Command, Stdio};
    use std::thread::sleep;
    use std::time::Duration;

    pub fn refuse(code: i32, reason: &str) -> ! {
        eprintln!("lean-exclusive: {reason}");
        std::process::exit(code)
    }

    fn decimal(name: &str, default: &str, minimum: u8) -> String {
        let value = env::var_os(name).unwrap_or_else(|| default.into());
        if let Some(s) = value.to_str() {
            if !s.is_empty() && s.len() <= 4300 && s.bytes().all(|b| b.is_ascii_digit()) {
                let n = s.trim_start_matches('0');
                if !n.is_empty() {
                    return n.to_owned();
                }
                if minimum == 0 {
                    return "0".into();
                }
            }
        }
        refuse(2, &format!("{name} must be an integer >= {minimum}"))
    }

    fn common_dir() -> io::Result<PathBuf> {
        let git = |args: &[&str]| {
            Command::new("git")
                .args(args)
                .stderr(Stdio::null())
                .output()
        };
        let inside = git(&["rev-parse", "--is-inside-work-tree"]).unwrap_or_else(|e| {
            if e.kind() == io::ErrorKind::NotFound {
                refuse(69, "git is required");
            }
            refuse(3, "not inside a Git work tree")
        });
        if !inside.status.success() || inside.stdout != b"true\n" {
            refuse(3, "not inside a Git work tree");
        }
        let mut dir = git(&["rev-parse", "--path-format=absolute", "--git-common-dir"])?;
        if !dir.status.success() || dir.stdout.pop() != Some(b'\n') || dir.stdout.is_empty() {
            return Err(io::Error::other(
                "could not resolve the Git common directory",
            ));
        }
        Ok(OsString::from_vec(dir.stdout).into())
    }

    struct Vnodes {
        command: OsString,
        floor: String,
        reported: bool,
    }

    impl Vnodes {
        fn counter(&self, name: &str) -> Option<u64> {
            let output = Command::new(&self.command)
                .args(["-n", name])
                .output()
                .ok()?;
            let value = std::str::from_utf8(&output.stdout).ok()?.trim();
            if output.status.success() && value.bytes().all(|b| b.is_ascii_digit()) {
                value.parse().ok()
            } else {
                None
            }
        }
        fn wait(&mut self) {
            let floor = self.floor.parse().ok();
            loop {
                let free = self.counter("kern.free_vnodes");
                let max = free.and_then(|_| self.counter("kern.maxvnodes"));
                if policy::ready(free, max, floor) {
                    return;
                }
                if !self.reported {
                    eprintln!(
                        "lean-exclusive: waiting for free vnodes (free={} floor={})",
                        free.unwrap(),
                        self.floor
                    );
                    self.reported = true;
                }
                sleep(Duration::from_secs(5));
            }
        }
    }

    pub(super) fn open_slot(path: &Path) -> io::Result<File> {
        let slot = match File::open(path) {
            Err(error) if error.kind() == io::ErrorKind::NotFound => {
                // A concurrent creator may have installed the shared inode.
                match OpenOptions::new().append(true).create_new(true).open(path) {
                    Err(error) if error.kind() == io::ErrorKind::AlreadyExists => File::open(path)?,
                    result => return result,
                }
            }
            result => result?,
        };
        // Read-only open accepts directories, but directories cannot be slots.
        if slot.metadata()?.is_dir() {
            return Err(io::Error::from_raw_os_error(libc::EISDIR));
        }
        Ok(slot)
    }

    fn acquire(dir: &Path, capacity: u64, guard: &mut Vnodes) -> io::Result<File> {
        let mut reported = false;
        loop {
            guard.wait();
            let mut i = 0;
            loop {
                let path = dir.join(format!("stratalint-lean-direct-{i}.lock"));
                let slot = open_slot(&path)?;
                match slot.try_lock() {
                    Ok(()) => {
                        guard.wait();
                        return Ok(slot);
                    }
                    Err(TryLockError::WouldBlock) => (),
                    Err(TryLockError::Error(e)) => return Err(e),
                }
                match policy::next(i, capacity) {
                    Some(next) => i = next,
                    None => break,
                }
            }
            if !reported {
                eprintln!("lean-exclusive: waiting for a free Lean command slot");
                reported = true;
            }
            sleep(Duration::from_millis(200));
        }
    }

    pub fn launch() -> io::Result<()> {
        let args: Vec<_> = env::args_os().skip(1).collect();
        let name = args
            .first()
            .unwrap_or_else(|| refuse(2, "command is required"));
        let dir = common_dir()?;
        let shell = OsStr::new("/bin/bash");
        let exists = Command::new(shell)
            .args(["-c", "command -v -- \"$1\" >/dev/null", "lean-exclusive"])
            .arg(name)
            .status()?;
        if !exists.success() {
            refuse(
                127,
                &format!("command not found: {}", name.to_string_lossy()),
            );
        }
        let capacity = decimal("LEAN_EXCLUSIVE_SLOTS", "4", 1)
            .parse()
            .unwrap_or(u64::MAX);
        let mut guard = Vnodes {
            floor: decimal("LEAN_EXCLUSIVE_MIN_FREE_VNODES", "40000", 0),
            command: env::var_os("LEAN_EXCLUSIVE_SYSCTL").unwrap_or_else(|| "sysctl".into()),
            reported: false,
        };
        supervise::enable_wait_interrupt()?;
        let slot = acquire(&dir, capacity, &mut guard)?;
        let mut child = Command::new(shell);
        child
            .args(["-c", "exec \"$@\"", "lean-exclusive"])
            .args(args);
        supervise::finish(supervise::run(child, slot)?)
    }
}

mod policy;
#[cfg(not(verus_keep_ghost))]
mod supervise {
    use std::fs::File;
    use std::io;
    use std::mem;
    use std::os::fd::AsRawFd;
    use std::os::unix::process::{CommandExt, ExitStatusExt};
    use std::process::{Command, ExitStatus};

    extern "C" fn interrupt(_: libc::c_int) {
        unsafe { libc::_exit(130) }
    }

    extern "C" fn child_notification(_: libc::c_int) {}

    pub fn enable_wait_interrupt() -> io::Result<()> {
        let prior =
            unsafe { libc::signal(libc::SIGINT, interrupt as *const () as libc::sighandler_t) };
        if prior == libc::SIG_ERR {
            Err(io::Error::last_os_error())
        } else {
            Ok(())
        }
    }

    pub fn run(mut command: Command, slot: File) -> io::Result<ExitStatus> {
        // This supervisor is single-threaded. Block signals before spawn so that
        // even a direct command that exits immediately wakes the waiter.
        let mut signals: libc::sigset_t = unsafe { mem::zeroed() };
        let mut prior: libc::sigset_t = unsafe { mem::zeroed() };
        unsafe {
            libc::sigemptyset(&mut signals);
            for s in [
                libc::SIGCHLD,
                libc::SIGHUP,
                libc::SIGINT,
                libc::SIGQUIT,
                libc::SIGTERM,
            ] {
                libc::sigaddset(&mut signals, s);
            }
            if libc::sigprocmask(libc::SIG_BLOCK, &signals, &mut prior) != 0
                || libc::signal(
                    libc::SIGCHLD,
                    child_notification as *const () as libc::sighandler_t,
                ) == libc::SIG_ERR
            {
                return Err(io::Error::last_os_error());
            }
        }
        let fd = slot.as_raw_fd();
        unsafe {
            command.pre_exec(move || {
                // The direct process can retain the slot if its supervisor is killed.
                if libc::fcntl(fd, libc::F_SETFD, 0) == -1
                    || libc::sigprocmask(libc::SIG_SETMASK, &prior, std::ptr::null_mut()) != 0
                {
                    return Err(io::Error::last_os_error());
                }
                Ok(())
            });
        }
        let mut child = command.spawn()?;
        let status = loop {
            if let Some(status) = child.try_wait()? {
                break status;
            }
            let mut signal = 0;
            let error = unsafe { libc::sigwait(&signals, &mut signal) };
            if error == libc::EINTR {
                continue;
            }
            if error != 0 {
                return Err(io::Error::from_raw_os_error(error));
            }
            if signal != libc::SIGCHLD {
                // An unreaped child PID cannot be reused.
                let result = unsafe { libc::kill(child.id() as libc::pid_t, signal) };
                if result == -1 && io::Error::last_os_error().raw_os_error() != Some(libc::ESRCH) {
                    return Err(io::Error::last_os_error());
                }
            }
        };
        // Unlock the shared file description even if an SDK descendant inherited a copy.
        slot.unlock()?;
        Ok(status)
    }

    pub fn finish(status: ExitStatus) -> ! {
        if let Some(signal) = status.signal() {
            unsafe {
                libc::signal(signal, libc::SIG_DFL);
                let mut only: libc::sigset_t = mem::zeroed();
                libc::sigemptyset(&mut only);
                libc::sigaddset(&mut only, signal);
                libc::sigprocmask(libc::SIG_UNBLOCK, &only, std::ptr::null_mut());
                libc::raise(signal);
            }
            std::process::exit(128 + signal);
        }
        std::process::exit(status.code().unwrap_or(1))
    }
}

#[cfg(not(verus_keep_ghost))]
fn main() {
    if let Err(error) = direct::launch() {
        direct::refuse(1, &error.to_string());
    }
}

#[cfg(test)]
mod admission_tests {
    use super::policy::{next, ready};
    #[test]
    fn host_counters_and_slots() {
        assert!(ready(Some(40000), Some(100000), Some(40000)));
        assert!(!ready(Some(39999), Some(100000), Some(40000)));
        assert!(ready(Some(39999), None, Some(40000)));
        assert!(ready(None, Some(100000), Some(40000)));
        assert!(!ready(Some(u64::MAX), Some(u64::MAX), None));
        assert_eq!(next(0, 1), None);
        assert_eq!(next(0, 4), Some(1));
        assert_eq!(next(2, 4), Some(3));
        assert_eq!(next(3, 4), None);
        assert_eq!(next(u64::MAX, u64::MAX), None);
    }
}

#[cfg(test)]
mod command_tests {
    use std::fs::{self, File};
    use std::io::{BufRead, BufReader, Read, Write};
    use std::os::fd::AsRawFd;
    use std::os::unix::fs::{MetadataExt, PermissionsExt};
    use std::path::{Path, PathBuf};
    use std::process::{Child, Command, Output, Stdio};
    use std::time::{SystemTime, UNIX_EPOCH};

    struct Background(libc::pid_t);
    impl Drop for Background {
        fn drop(&mut self) {
            unsafe {
                libc::kill(self.0, libc::SIGTERM);
            }
        }
    }

    fn wait_line(child: &mut Child, stderr: bool) -> String {
        let source: &mut dyn Read = if stderr {
            child.stderr.as_mut().unwrap()
        } else {
            child.stdout.as_mut().unwrap()
        };
        let mut line = String::new();
        BufReader::new(source).read_line(&mut line).unwrap();
        line
    }

    fn program(path: &Path, body: &str) {
        fs::write(path, body).unwrap();
        fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
    }

    fn run(mut cmd: Command, args: &[&str]) -> Output {
        cmd.args(args).output().unwrap()
    }

    fn fixture_dir() -> PathBuf {
        let time = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        std::env::temp_dir().join(format!("direct Lean {} {time}", std::process::id()))
    }

    #[test]
    fn existing_slot_uses_read_only_descriptor() {
        let root = fixture_dir();
        fs::create_dir(&root).unwrap();
        let path = root.join("stratalint-lean-direct-0.lock");
        File::create_new(&path).unwrap();

        let slot = super::direct::open_slot(&path).unwrap();
        let flags = unsafe { libc::fcntl(slot.as_raw_fd(), libc::F_GETFL) };
        slot.try_lock().unwrap();
        drop(slot);
        fs::remove_dir_all(root).unwrap();

        assert_ne!(flags, -1);
        assert_eq!(flags & libc::O_ACCMODE, libc::O_RDONLY);
    }

    #[test]
    #[ignore = "supply DIRECT_TEST_BINARY to test the release executable"]
    fn archived_direct_command() {
        let binary = std::env::var_os("DIRECT_TEST_BINARY").expect("missing release executable");
        let root = fixture_dir();
        let tools = root.join("bin");
        let common = root.join("common git dir");
        fs::create_dir_all(&tools).unwrap();
        fs::create_dir(&common).unwrap();
        program(
            &tools.join("git"),
            r#"#!/bin/sh
case "$*" in
  'rev-parse --is-inside-work-tree') echo "${INSIDE:-true}" ;;
  'rev-parse --path-format=absolute --git-common-dir') echo "$COMMON" ;;
  *) exit 64 ;;
esac
"#,
        );
        program(
            &tools.join("sysctl"),
            r#"#!/bin/sh
case "$2" in
  kern.free_vnodes) echo "$FREE" ;;
  kern.maxvnodes) echo "$MAXIMUM" ;;
  *) exit 2 ;;
esac
"#,
        );
        let command = || {
            let mut cmd = Command::new(&binary);
            cmd.current_dir(&root)
                .env("PATH", &tools)
                .env("COMMON", &common)
                .env("LEAN_EXCLUSIVE_SYSCTL", tools.join("sysctl"))
                .env("LEAN_EXCLUSIVE_SLOTS", "1")
                .env("LEAN_EXCLUSIVE_MIN_FREE_VNODES", "40000")
                .env("FREE", "40000")
                .env("MAXIMUM", "50000")
                .stdout(Stdio::piped())
                .stderr(Stdio::piped());
            cmd
        };
        assert_eq!(run(command(), &[]).status.code(), Some(2));
        assert_eq!(
            command()
                .arg("/bin/sh")
                .env("INSIDE", "false")
                .output()
                .unwrap()
                .status
                .code(),
            Some(3)
        );
        assert_eq!(
            command()
                .arg("/bin/sh")
                .env("PATH", root.join("absent"))
                .output()
                .unwrap()
                .status
                .code(),
            Some(69)
        );
        assert_eq!(
            run(command(), &["missing-command"]).status.code(),
            Some(127)
        );
        let values = ["", "two words", "*", "a\nb", "--flag", "参数"];
        let mut direct = command()
            .args([
                "/bin/bash",
                "-c",
                r#"printf '%s\0' "$@"; /bin/cat >&2; exit 37"#,
                "probe",
            ])
            .args(values)
            .stdin(Stdio::piped())
            .spawn()
            .unwrap();
        direct
            .stdin
            .take()
            .unwrap()
            .write_all(b"raw\0stdin")
            .unwrap();
        let result = direct.wait_with_output().unwrap();
        assert_eq!(result.status.code(), Some(37));
        assert_eq!(
            result.stdout,
            values
                .iter()
                .flat_map(|s| s.bytes().chain([0]))
                .collect::<Vec<_>>()
        );
        assert_eq!(result.stderr, b"raw\0stdin");

        for (key, vals) in [
            ("LEAN_EXCLUSIVE_SLOTS", vec!["", "0", "-1", "+2"]),
            ("LEAN_EXCLUSIVE_MIN_FREE_VNODES", vec!["", "-1", " 0"]),
        ] {
            for v in vals {
                assert_eq!(
                    command()
                        .args(["/bin/sh", "-c", "exit 0"])
                        .env(key, v)
                        .output()
                        .unwrap()
                        .status
                        .code(),
                    Some(2)
                );
            }
        }
        assert!(command()
            .args(["/bin/sh", "-c", "exit 0"])
            .env("FREE", "0")
            .env("MAXIMUM", "")
            .output()
            .unwrap()
            .status
            .success());
        let mut vnodes = command()
            .args(["/bin/sh", "-c", "exit 0"])
            .env("FREE", "39999")
            .spawn()
            .unwrap();
        assert_eq!(
            wait_line(&mut vnodes, true),
            "lean-exclusive: waiting for free vnodes (free=39999 floor=40000)\n"
        );
        unsafe {
            libc::kill(vnodes.id() as libc::pid_t, libc::SIGINT);
        }
        assert_eq!(vnodes.wait().unwrap().code(), Some(130));

        let slot = common.join("stratalint-lean-direct-0.lock");
        let inode = fs::metadata(&slot).unwrap().ino();
        let lock = File::options().append(true).open(&slot).unwrap();
        lock.try_lock().unwrap();
        let mut waiter = command()
            .args(["/bin/sh", "-c", "exit 37"])
            .spawn()
            .unwrap();
        assert_eq!(
            wait_line(&mut waiter, true),
            "lean-exclusive: waiting for a free Lean command slot\n"
        );
        assert!(command()
            .args(["/bin/sh", "-c", "exit 0"])
            .env("LEAN_EXCLUSIVE_SLOTS", "2")
            .output()
            .unwrap()
            .status
            .success());
        assert!(common.join("stratalint-lean-direct-1.lock").is_file());
        lock.unlock().unwrap();
        assert_eq!(waiter.wait_with_output().unwrap().status.code(), Some(37));

        // The persistent descendant keeps its inherited descriptors open after
        // the direct shell exits, as an SDK build server does.
        let mut holder = command()
            .args([
                "/bin/sh",
                "-c",
                "/bin/sleep 80 </dev/null >/dev/null 2>&1 & echo $!; read -r release",
            ])
            .stdin(Stdio::piped())
            .spawn()
            .unwrap();
        let server = Background(wait_line(&mut holder, false).trim().parse().unwrap());
        assert!(matches!(
            lock.try_lock(),
            Err(std::fs::TryLockError::WouldBlock)
        ));
        holder.stdin.take().unwrap().write_all(b"go\n").unwrap();
        assert!(holder.wait().unwrap().success());
        assert_eq!(unsafe { libc::kill(server.0, 0) }, 0);
        lock.try_lock().unwrap();
        lock.unlock().unwrap();
        assert_eq!(fs::metadata(&slot).unwrap().ino(), inode);
        assert!(!common.join("stratalint-lean-build.lock").exists());
        drop(server);
        fs::remove_dir_all(root).unwrap();
    }
}
