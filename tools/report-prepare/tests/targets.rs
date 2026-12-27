#![cfg(not(verus_keep_ghost))]

//! All external programs are links to this test, including the two fallback traps.
use rustix::io::{fcntl_setfd, FdFlags};
use rustix::process::{getpid, kill_process, Signal};
use std::cell::Cell;
use std::env;
use std::fs::{self, File};
use std::io::{self, Write};
use std::os::fd::AsRawFd;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::{symlink, FileExt};
use std::path::{Path, PathBuf};
use std::process::{self, Command, Output};
use std::time::Instant;

const RUNTIME: &str = "TRURETURING_FROZEN_RUNTIME";
const SELECTOR: &str = "STRATALINT_LEAN_SCOPE_SELECTOR";
const PREPARE: &str = "TRURETURING_REPORT_PREPARE";
const PRODUCER: &str = "STRATALINT_LEAN_PRODUCER_DLL";
const ROOTS: &str = " D5.S3.One\tD5.S3.A' D5.S3.One ";
const CASES: [(i32, i32); 5] = [(3, 3), (23, 23), (127, 127), (255, 255), (-15, 143)];

fn shim() {
    let root = env::current_dir().unwrap();
    let bin = root.join("bin");
    let args: Vec<_> = env::args().collect();
    let name = Path::new(&args[0]).file_name().unwrap().to_str().unwrap();
    writeln!(
        File::options().append(true).open("calls").unwrap(),
        "{name}"
    )
    .unwrap();
    let (exe, args) = args.split_first().unwrap();
    match name {
        "runtime B54" => {
            assert_eq!(Path::new(exe), root.join(name));
            assert_eq!(root, Path::new(&env::var_os("HOST").unwrap()));
            assert_eq!(
                args,
                [
                    "--host-root",
                    root.to_str().unwrap(),
                    "build-report-scope",
                    ROOTS
                ]
            );
            assert_eq!(env::var_os(PREPARE), env::var_os("BINARY"));
            assert_eq!(
                PathBuf::from(env::var_os(SELECTOR).unwrap()),
                bin.join("scope reader")
            );
            assert_eq!(
                PathBuf::from(env::var_os(RUNTIME).unwrap()),
                root.join(name)
            );
            assert_eq!(env::var("GIT_COMMON_DIR").unwrap(), "shared git");
            assert_eq!(env::var("LAKE_BIN").unwrap(), "/selected toolchain/lake");
            let guard = File::open(format!("/dev/fd/{}", env::var("GUARD").unwrap())).unwrap();
            let mut bytes = [0; 9];
            guard.read_exact_at(&mut bytes, 0).unwrap();
            assert_eq!(&bytes, b"inherited");
            assert!(env::var_os(PRODUCER).is_none());
            if env::var_os("LARGE").is_some() {
                io::stderr().write_all(&vec![b'e'; 262144]).unwrap();
                io::stdout().write_all(&vec![b'o'; 262144]).unwrap();
            } else {
                io::stderr().write_all(b"error\xff\r").unwrap();
                io::stdout().write_all(b"out\r\nend\r").unwrap();
            }
        }
        "dotnet" => panic!("unexpected local build"),
        "bash" => {
            assert_eq!(
                args,
                [
                    "tools/scripts/worktree/lean-cache-run.sh",
                    "--build-report-scope",
                    &env::var("EXPECTED").unwrap()
                ]
            );
            let expected = root.join("custom producer");
            assert_eq!(PathBuf::from(env::var_os(PRODUCER).unwrap()), expected);
            assert_eq!(env::var_os(SELECTOR), env::var_os("CUSTOM"));
            print!("out 1\r\nout 2\r");
            eprintln!("err");
        }
        _ => panic!("unexpected command {name}"),
    }
    io::stdout().flush().unwrap();
    io::stderr().flush().unwrap();
    if let Ok(status) = env::var(format!("EXIT_{name}")) {
        let code: i32 = status.parse().unwrap();
        if code < 0 {
            kill_process(getpid(), Signal::TERM).unwrap();
        }
        process::exit(code);
    }
}

struct Fixture {
    root: PathBuf,
    bin: PathBuf,
    program: PathBuf,
    guard: File,
    runs: Cell<usize>,
    _temp: tempfile::TempDir,
}
impl Fixture {
    fn new() -> Self {
        let temp = tempfile::Builder::new()
            .prefix("prepare roots ")
            .tempdir()
            .unwrap();
        let root = temp.path().canonicalize().unwrap();
        let bin = root.join("bin");
        fs::create_dir(&bin).unwrap();
        fs::create_dir(root.join("tmp")).unwrap();
        for name in ["runtime B54", "scope reader", "dotnet", "bash"] {
            symlink(env::current_exe().unwrap(), bin.join(name)).unwrap();
        }
        // The unrelated same-name runtime on PATH must never win.
        symlink(env::current_exe().unwrap(), root.join("runtime B54")).unwrap();
        fs::write(root.join("guard"), "inherited").unwrap();
        let guard = File::open(root.join("guard")).unwrap();
        fcntl_setfd(&guard, FdFlags::empty()).unwrap();
        let program = env::var_os("REPORT_PREPARE_BINARY")
            .unwrap_or_else(|| env!("CARGO_BIN_EXE_trureturing-report-prepare").into());
        let program = fs::canonicalize(program).unwrap();
        symlink(&program, bin.join("entry")).unwrap();
        Self {
            root,
            bin,
            program,
            guard,
            runs: Cell::new(0),
            _temp: temp,
        }
    }

    fn command(&self) -> Command {
        let mut cmd = Command::new(self.bin.join("entry"));
        cmd.env_clear()
            .current_dir(&self.root)
            .env("PREPARE_SHIM", "1")
            .env("GUARD", self.guard.as_raw_fd().to_string())
            .env("BINARY", &self.program)
            .env("HOST", &self.root)
            .env("TMPDIR", self.root.join("tmp"))
            .env("GIT_COMMON_DIR", "shared git")
            .env("LAKE_BIN", "/selected toolchain/lake")
            .env("EXPECTED", ROOTS)
            .env("PATH", &self.bin);
        cmd
    }
    fn frozen(&self) -> Command {
        let mut cmd = self.command();
        cmd.args(["--targets", ROOTS])
            .env(RUNTIME, self.root.join("runtime B54"))
            .env(SELECTOR, self.bin.join("scope reader"))
            .env(PREPARE, "stale executable")
            .env(PRODUCER, "stale.dll");
        cmd
    }
    fn run(&self, cmd: &mut Command, code: i32, calls: &str) -> Output {
        self.runs.set(self.runs.get() + 1);
        let log = self.root.join("calls");
        fs::write(&log, "").unwrap();
        let out = cmd.output().unwrap();
        assert_eq!(fs::read_to_string(log).unwrap(), calls, "{cmd:?}");
        assert_eq!(
            out.status.code(),
            Some(code),
            "{cmd:?} {}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(fs::read_dir(self.root.join("tmp")).unwrap().count(), 0);
        out
    }
}

fn frozen(f: &Fixture) {
    for stage in ["cold", "warm"] {
        let start = Instant::now();
        let out = f.run(&mut f.frozen(), 0, "runtime B54\n");
        assert!(out.stdout.is_empty() && out.stderr.is_empty());
        println!("handoff {stage} us={}", start.elapsed().as_micros());
    }
    let inert = f.root.join("not executable");
    fs::write(&inert, b"").unwrap();
    for key in [RUNTIME, SELECTOR] {
        for bad in [
            Path::new(""),
            Path::new("bin/runtime B54"),
            &f.root.join("missing"),
            &f.bin,
            &inert,
        ] {
            let out = f.run(f.frozen().env(key, bad), 2, "");
            assert!(out.stdout.is_empty() && String::from_utf8_lossy(&out.stderr).contains(key));
        }
    }
    f.run(f.frozen().env_remove(SELECTOR), 2, "");
    // A missing producer must not turn a rejected request into a host build.
    f.run(f.frozen().env_remove(PRODUCER).env(RUNTIME, ""), 2, "");
    for (status, expected) in [(19, 19), (-15, 143)] {
        let out = f.run(
            f.frozen().env("EXIT_runtime B54", status.to_string()),
            expected,
            "runtime B54\n",
        );
        assert!(out.stdout.is_empty());
        assert_eq!(out.stderr, "out\nend\nerror\u{fffd}\n".as_bytes());
    }
    let (reader, writer) = io::pipe().unwrap();
    drop(reader);
    f.run(
        f.frozen().stderr(writer).env("EXIT_runtime B54", "19"),
        19,
        "runtime B54\n",
    );
    let out = f.run(
        f.frozen().env("LARGE", "1").env("EXIT_runtime B54", "37"),
        37,
        "runtime B54\n",
    );
    assert!(out.stdout.is_empty());
    assert_eq!(
        out.stderr,
        [vec![b'o'; 262144], vec![b'e'; 262144]].concat()
    );
    let out = f.run(
        f.frozen().env_remove(PRODUCER).env("LARGE", "1"),
        0,
        "runtime B54\n",
    );
    assert!(out.stdout.is_empty() && out.stderr.is_empty());
    let out = f.run(&mut f.frozen(), 0, "runtime B54\n");
    assert!(out.stdout.is_empty() && out.stderr.is_empty());
}

fn host(f: &Fixture) {
    let targets = || {
        let mut cmd = f.command();
        cmd.args(["--targets", ROOTS]);
        cmd
    };
    f.run(&mut targets(), 2, "");
    f.run(targets().env(PRODUCER, ""), 2, "");
    fs::write(f.root.join("relative.dll"), "").unwrap();
    for path in [Path::new("relative.dll"), &f.root.join("missing"), &f.root] {
        let out = f.run(targets().env(PRODUCER, path), 2, "");
        assert!(String::from_utf8_lossy(&out.stderr).contains("missing prebuilt Lean producer DLL"));
    }
    let producer = f.root.join("custom producer");
    fs::write(&producer, "").unwrap();
    let out = f.run(
        targets()
            .env(PRODUCER, &producer)
            .env(SELECTOR, "custom-selector")
            .env("CUSTOM", "custom-selector"),
        0,
        "bash\n",
    );
    assert!(out.stdout.is_empty() && out.stderr.is_empty());
    for (child, code) in CASES {
        let out = f.run(
            targets()
                .env(PRODUCER, &producer)
                .env("EXIT_bash", child.to_string()),
            code,
            "bash\n",
        );
        assert!(out.stdout.is_empty());
        assert_eq!(out.stderr, b"out 1\nout 2\nerr\n");
    }
    f.run(
        f.command()
            .args(["--targets", "  "])
            .env("EXPECTED", "  ")
            .env(PRODUCER, &producer),
        0,
        "bash\n",
    );
}

fn usage(f: &Fixture) {
    let reject = |cmd: &mut Command| {
        let out = f.run(cmd, 64, "");
        assert!(out.stdout.is_empty());
        assert_eq!(out.stderr, b"usage: trureturing-report-prepare --targets ROOTS | compile-scope-with-writer --targets ROOTS | produce-scoped-report ROOTS ABS_BATCH\n");
    };
    let writer = "compile-scope-with-writer";
    let produce = "produce-scoped-report";
    for args in [
        &[][..],
        &["--targets"],
        &["--targets", ""],
        &["--targetS", ROOTS],
        &["--targets", ROOTS, ""],
        &[writer, "--targets"],
        &[writer, "--targetS", ROOTS],
        &[writer, "--targets", ""],
        &[writer, "--targets", ROOTS, "extra"],
        &[produce, ROOTS],
        &[produce, "", "batch"],
        &[produce, ROOTS, ""],
        &[produce, ROOTS, "batch", ""],
    ] {
        reject(f.command().args(args));
    }
    let opaque = std::ffi::OsStr::from_bytes(b"\xff");
    reject(f.command().arg(opaque).arg(ROOTS));
    reject(f.command().arg(writer).arg(opaque).arg(ROOTS));
    // Non-UTF-8 roots pass dispatch and reach the normal producer check.
    let out = f.run(f.command().arg("--targets").arg(opaque), 2, "");
    assert!(out
        .stderr
        .starts_with(b"lean-report build: missing prebuilt Lean producer DLL:"));
}

fn main() {
    if env::var_os("PREPARE_SHIM").is_some() {
        return shim();
    }
    let f = Fixture::new();
    usage(&f);
    frozen(&f);
    host(&f);
    println!(
        "public targets: {} frozen and host command cases passed",
        f.runs.get()
    );
}
