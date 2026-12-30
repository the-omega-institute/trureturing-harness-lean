//! Run the real binary. Each external command resolves to this Rust test executable.
#![cfg(not(verus_keep_ghost))]

use std::env;
use std::ffi::OsString;
use std::fs::{self, DirBuilder};
use std::io::{Read, Write};
use std::os::fd::AsRawFd;
use std::os::unix::fs::{symlink, DirBuilderExt};
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{self, Command, Output, Stdio};

const CHECKOUT_FD: &str = "TRURETURING_JUDGE_CHECKOUT_FD";

fn child(program: &str) {
    assert!(env::var_os(CHECKOUT_FD).is_none());
    let base = PathBuf::from(env::var_os("BASE").unwrap());
    let host = base.join("host with spaces");
    let mut input = String::new();
    std::io::stdin().read_to_string(&mut input).unwrap();
    assert_eq!(input, "inherited stdin\n");
    let mut args: Vec<OsString> = Vec::new();
    if env::var_os("EXPECT_CHARGE").is_some() {
        args.push(
            host.join("tools/scripts/workflow/ci_compute.py")
                .into_os_string(),
        );
        args.extend(["run", "--", "python3"].map(Into::into));
    }
    args.extend(["-B", "-m", "unittest", "test_typed_capacity", "-v"].map(Into::into));
    let cwd = host.join("tools/lean-inspector/tests");
    assert!(matches!(
        fs::File::open(&host).unwrap().try_lock_shared(),
        Err(fs::TryLockError::WouldBlock)
    ));
    let previous = host;
    assert_eq!(env::args_os().skip(1).collect::<Vec<_>>(), args);
    assert_eq!(env::current_dir().unwrap(), cwd);
    assert_eq!(env::var_os("PWD").unwrap(), cwd);
    assert_eq!(env::var_os("OLDPWD").unwrap(), previous);
    assert_eq!(env::var("INHERITED").unwrap(), "value with spaces");
    println!("{program} stdout");
    eprintln!("{program} stderr");
    if env::var("FAIL").as_deref() == Ok(program) {
        let code = env::var("EXIT").unwrap();
        if code == "signal" {
            unsafe extern "C" {
                fn raise(signal: i32) -> i32;
            }
            // SAFETY: send SIGTERM to this mock process on Linux and Darwin.
            unsafe { raise(15) };
            panic!("mock survived termination");
        }
        process::exit(code.parse().unwrap());
    }
}

struct Fixture(PathBuf);

impl Drop for Fixture {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

impl Fixture {
    fn new() -> Self {
        let base = env::temp_dir()
            .canonicalize()
            .unwrap()
            .join(format!("judge-{}", process::id()));
        DirBuilder::new().mode(0o700).create(&base).unwrap();
        let fixture = Self(base);
        for dir in [
            "caller",
            "bin",
            "host with spaces/tools/lean-inspector/tests",
        ] {
            fs::create_dir_all(fixture.0.join(dir)).unwrap();
        }
        symlink(env::current_exe().unwrap(), fixture.0.join("bin/python3")).unwrap();
        fixture
    }

    fn command(&self) -> Command {
        let checkout = fs::File::open(self.0.join("host with spaces")).unwrap();
        checkout.try_lock().unwrap();
        self.with_guard(checkout)
    }

    fn with_guard(&self, guard: fs::File) -> Command {
        let mut cmd = self.bare();
        cmd.env(CHECKOUT_FD, guard.as_raw_fd().to_string());
        // SAFETY: keep the file alive through spawn and only clear CLOEXEC in the child.
        unsafe {
            cmd.pre_exec(move || {
                if libc::fcntl(guard.as_raw_fd(), libc::F_SETFD, 0) == -1 {
                    return Err(std::io::Error::last_os_error());
                }
                Ok(())
            });
        }
        cmd
    }

    fn bare(&self) -> Command {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_trureturing-compiled-judge"));
        cmd.env_clear()
            .current_dir(self.0.join("caller"))
            .env("PATH", self.0.join("bin"))
            .env("BASE", &self.0)
            .env("PWD", self.0.join("caller"))
            .env("OLDPWD", &self.0)
            .env("INHERITED", "value with spaces");
        cmd
    }

    fn run(&self, mut cmd: Command, expected: i32) {
        let mut child = cmd
            .args(["--typed-capacity-root", "../host with spaces"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child
            .stdin
            .take()
            .unwrap()
            .write_all(b"inherited stdin\n")
            .unwrap();
        let output = child.wait_with_output().unwrap();
        check(&output, expected);
        for (data, label) in [(output.stdout, "stdout"), (output.stderr, "stderr")] {
            let lines = format!("python3 {label}\n");
            assert_eq!(String::from_utf8(data).unwrap(), lines);
        }
    }
}

fn check(output: &Output, code: i32) {
    assert_eq!(output.status.code(), Some(code), "{output:?}");
}

fn main() {
    let exe = env::args_os().next().unwrap();
    let name = Path::new(&exe).file_name().unwrap().to_str().unwrap();
    if name == "python3" {
        return child(name);
    }
    let f = Fixture::new();
    for args in [
        &[][..],
        &["--typed-capacity-root"],
        &["--typed-capacity-root", ""],
        &["wrong"],
        &["--host-root", "../host with spaces"],
        &["--typed-capacity-root", "--help"],
        &["--typed-capacity-root", "../host with spaces", "extra"],
    ] {
        let output = f.command().args(args).output().unwrap();
        check(&output, 2);
        assert!(output.stdout.is_empty());
        assert!(output.stderr.starts_with(b"Usage:"));
    }
    for flag in ["--help", "--version"] {
        let output = f.command().arg(flag).output().unwrap();
        check(&output, 0);
        assert!(!output.stdout.is_empty() && output.stderr.is_empty());
    }
    check(
        &f.command()
            .args(["--typed-capacity-root", "missing"])
            .output()
            .unwrap(),
        1,
    );
    let reject = |mut cmd: Command| {
        let output = cmd
            .args(["--typed-capacity-root", "../host with spaces"])
            .output()
            .unwrap();
        check(&output, 1);
        assert!(output.stdout.is_empty());
        assert!(String::from_utf8_lossy(&output.stderr).contains("checkout guard"));
    };
    reject(f.bare());
    let mut invalid = f.bare();
    invalid.env(CHECKOUT_FD, "2147483647");
    reject(invalid);
    let root = f.0.join("host with spaces");
    reject(f.with_guard(fs::File::open(&root).unwrap()));
    {
        let owner = fs::File::open(&root).unwrap();
        owner.try_lock().unwrap();
        reject(f.with_guard(fs::File::open(&root).unwrap()));
        let other = fs::File::open(f.0.join("caller")).unwrap();
        other.try_lock().unwrap();
        reject(f.with_guard(other));
    }
    for (budget, active, charged) in [
        (None, None, false),
        (Some(""), Some("0"), false),
        (Some("with spaces"), None, true),
        (Some("x"), Some("1"), false),
        (Some("x"), Some("01"), true),
    ] {
        let mut cmd = f.command();
        if let Some(value) = budget {
            cmd.env("STRATALINT_CI_COMPUTE_BUDGET", value);
        }
        if let Some(value) = active {
            cmd.env("STRATALINT_CI_COMPUTE_ACTIVE", value);
        }
        if charged {
            cmd.env("EXPECT_CHARGE", "1");
        }
        f.run(cmd, 0);
    }
    for (code, expected) in [("41", 41), ("signal", 143), ("124", 124)] {
        let mut cmd = f.command();
        cmd.env("FAIL", "python3")
            .env("EXIT", code)
            .env("STRATALINT_CI_COMPUTE_BUDGET", "allowance")
            .env("EXPECT_CHARGE", "1");
        f.run(cmd, expected);
    }
    let python = f.0.join("bin/python3");
    fs::remove_file(&python).unwrap();
    let missing = || {
        f.command()
            .args(["--typed-capacity-root", "../host with spaces"])
            .output()
            .unwrap()
    };
    check(&missing(), 127);
    fs::write(&python, b"not executable").unwrap();
    check(&missing(), 126);
    fs::remove_file(&python).unwrap();
    symlink(env::current_exe().unwrap(), &python).unwrap();
    f.run(f.command(), 0);
    println!("Driver command, budget, failure and recovery checks passed");
}
