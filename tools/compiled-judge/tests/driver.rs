//! Run the real binary. Each external command resolves to this Rust test executable.
#![cfg(not(verus_keep_ghost))]

use std::env;
use std::ffi::OsString;
use std::fs::{self, DirBuilder};
use std::io::{Read, Write};
use std::os::unix::fs::{symlink, DirBuilderExt};
use std::path::{Path, PathBuf};
use std::process::{self, Command, Output, Stdio};

fn child(program: &str) {
    let base = PathBuf::from(env::var_os("BASE").unwrap());
    let host = base.join("host with spaces");
    let caller = base.join("caller");
    let mut args: Vec<OsString> = Vec::new();
    let (cwd, previous) = match program {
        "make" => {
            let mut input = String::new();
            std::io::stdin().read_to_string(&mut input).unwrap();
            assert_eq!(input, "inherited stdin\n");
            args.extend([
                "-C".into(),
                host.into_os_string(),
                "lean".into(),
                concat!(
                    "LEAN_TARGETS=regInspector/LeanInformationAuditRegTests ",
                    "regInspector/compiledJudgeTests leanInspector/reportInspector ",
                    "leanInspector/inputDiscovery"
                )
                .into(),
            ]);
            (caller, base)
        }
        "bash" => {
            args.extend(
                [
                    "tools/scripts/worktree/lean-cache-run.sh",
                    "lake",
                    "-d",
                    "tools/lean-inspector-reg",
                    "env",
                    ".lake/build/lean-inspector/reg/bin/compiledJudgeTests",
                ]
                .map(Into::into),
            );
            (host, caller)
        }
        "python3" => {
            if env::var_os("EXPECT_CHARGE").is_some() {
                args.push(
                    host.join("tools/scripts/workflow/ci_compute.py")
                        .into_os_string(),
                );
                args.extend(["run", "--", "python3"].map(Into::into));
            }
            args.extend(["-B", "-m", "unittest", "test_typed_capacity", "-v"].map(Into::into));
            (host.join("tools/lean-inspector/tests"), host)
        }
        _ => unreachable!(),
    };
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
        for name in ["make", "bash", "python3"] {
            symlink(
                env::current_exe().unwrap(),
                fixture.0.join("bin").join(name),
            )
            .unwrap();
        }
        fixture
    }

    fn command(&self) -> Command {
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

    fn run(&self, mut cmd: Command, expected: i32, stages: &[&str]) {
        let mut child = cmd
            .args(["--host-root", "../host with spaces"])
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
            let lines: String = stages.iter().map(|p| format!("{p} {label}\n")).collect();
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
    if matches!(name, "make" | "bash" | "python3") {
        return child(name);
    }
    let f = Fixture::new();
    for args in [
        &[][..],
        &["--host-root"],
        &["--host-root", ""],
        &["wrong"],
        &["--host-root", "--help"],
        &["--host-root", "../host with spaces", "extra"],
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
            .args(["--host-root", "missing"])
            .output()
            .unwrap(),
        1,
    );
    let stages = ["make", "bash", "python3"];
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
        f.run(cmd, 0, &stages);
    }
    for (stage, code, expected) in [
        (0, "7", 7),
        (1, "124", 124),
        (2, "41", 41),
        (1, "signal", 143),
        (2, "124", 124),
    ] {
        let mut cmd = f.command();
        cmd.env("FAIL", stages[stage])
            .env("EXIT", code)
            .env("STRATALINT_CI_COMPUTE_BUDGET", "allowance")
            .env("EXPECT_CHARGE", "1");
        f.run(cmd, expected, &stages[..=stage]);
    }
    let make = f.0.join("bin/make");
    fs::remove_file(&make).unwrap();
    let missing = || {
        f.command()
            .args(["--host-root", "../host with spaces"])
            .output()
            .unwrap()
    };
    check(&missing(), 127);
    fs::write(&make, b"not executable").unwrap();
    check(&missing(), 126);
    fs::remove_file(&make).unwrap();
    symlink(env::current_exe().unwrap(), &make).unwrap();
    f.run(f.command(), 0, &stages);
    println!("Driver command, budget, failure and recovery checks passed");
}
