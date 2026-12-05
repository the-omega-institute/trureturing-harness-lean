use std::env;
use std::ffi::{OsStr, OsString};
use std::fs::{self, File};
use std::io::{self, BufRead, BufReader, Read, Write};
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::symlink;
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{self, Command, Output, Stdio};

const ENTRY: &str = "trureturing-report-supervisor";
const SCRIPT: &str = "tools/scripts/report/report-supervisor.sh";
const OBSERVATION: &str = "tools/scripts/lib/resource-observation-lib.sh";
const MAINTENANCE: &str = "tools/scripts/maintenance_log.py";
const WORKER: &str = "compiler-worker";
const OPAQUE_ARG: &[u8] = b"value \xff with spaces";
const WORKER_STDERR: &[u8] = b"worker stderr\0\xff\n";

fn worker() -> [&'static OsStr; 8] {
    [
        WORKER.as_ref(),
        "--literal".as_ref(),
        "-x".as_ref(),
        OsStr::from_bytes(OPAQUE_ARG),
        "".as_ref(),
        "--target".as_ref(),
        "First.Module".as_ref(),
        "Second.Module".as_ref(),
    ]
}

fn status(output: &Output, expected: i32, diagnostic: &str) {
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(expected), "{stderr}");
    assert!(stderr.contains(diagnostic), "{stderr}");
}

fn invoke(binary: &Path, host: &Path, role: &str) -> Command {
    let mut command = Command::new(binary);
    command
        .args(["--host-root"])
        .arg(host)
        .args(["--role", role, "--"]);
    command
}

fn launcher_syntax(root: &Path) {
    let binary = root.join(ENTRY);
    symlink(
        env!("CARGO_BIN_EXE_trureturing-compiled-judge-runtime"),
        &binary,
    )
    .unwrap();
    status(
        &Command::new(&binary).arg("--host-root").output().unwrap(),
        2,
        "Usage:",
    );
    let help = Command::new(&binary).arg("--help").output().unwrap();
    assert!(help.status.success());
    assert!(help
        .stdout
        .starts_with(b"Usage: trureturing-report-supervisor --host-root HOST"));
}

struct Package {
    path: PathBuf,
    host: PathBuf,
    cwd: PathBuf,
    bin: PathBuf,
    state: PathBuf,
}

impl Package {
    fn new(root: &Path, path: PathBuf) -> Self {
        let host = root.join("live host");
        let cwd = host.join("caller cwd");
        let bin = root.join("mock-bin");
        let state = root.join("state");
        for directory in [&cwd, &bin] {
            fs::create_dir_all(directory).unwrap();
        }
        for name in ["python3", "maintenance-worker", WORKER, "bash", "df"] {
            symlink(env::current_exe().unwrap(), bin.join(name)).unwrap();
        }
        Self {
            path,
            host,
            cwd,
            bin,
            state,
        }
    }

    fn invoke(&self, role: &str) -> Command {
        let path = env::join_paths([
            self.bin.as_path(),
            Path::new("/usr/bin"),
            Path::new("/bin"),
            Path::new("/usr/sbin"),
        ])
        .unwrap();
        let mut command = invoke(&self.path.join(ENTRY), &self.host, role);
        command
            .env_clear()
            .env("PATH", path)
            .env("SUPERVISOR_TEST", "worker")
            .env("EXPECTED_HOST", &self.host)
            .env("EXPECTED_CWD", &self.cwd)
            .env("EXPECTED_MAINTENANCE_SOURCE", self.path.join(MAINTENANCE))
            .env("STRATALINT_SUPERVISOR_ROOT", &self.state)
            .env("STRATALINT_BUILD_TIMEOUT_SECONDS", "0")
            .current_dir(&self.cwd);
        command
    }

    fn assert_clean(&self) {
        for directory in ["runs", "slots"] {
            assert!(fs::read_dir(self.state.join(directory))
                .unwrap()
                .next()
                .is_none());
        }
        assert!(!self.host.join("build").exists());
    }
}

fn assert_worker() {
    assert_eq!(
        env::current_dir().unwrap(),
        PathBuf::from(var("EXPECTED_CWD"))
    );
    let scratch = PathBuf::from(var("TMPDIR"));
    assert!(scratch.starts_with(PathBuf::from(var("STRATALINT_SUPERVISOR_ROOT")).join("runs")));
    fs::write(scratch.join("worker-output"), b"scratch").unwrap();
    assert_eq!(unsafe { libc::getpgrp() }, process::id() as libc::pid_t);
}

fn var(name: &str) -> OsString {
    env::var_os(name).unwrap()
}

pub fn mock(name: &str) -> bool {
    let Some(mode) = env::var_os("SUPERVISOR_TEST") else {
        return false;
    };
    if mode == "detached" {
        let lock = File::create(var("DETACHED_LOCK")).unwrap();
        lock.lock().unwrap();
        println!("detached-ready");
        loop {
            std::thread::park();
        }
    }
    let args: Vec<_> = env::args_os().skip(1).collect();
    match name {
        "df" => {
            assert_eq!(args, [OsString::from("-Pk"), var("EXPECTED_HOST")]);
            println!("Filesystem 1024-blocks Used Available Capacity Mounted on");
            println!("test 123456 0 123456 0% /");
        }
        "python3" if args.get(1).is_some_and(|arg| arg == "-c") => {
            assert_eq!(args[0], "-B");
            assert_eq!(
                args[2].as_bytes(),
                fs::read(var("EXPECTED_MAINTENANCE_SOURCE"))
                    .unwrap()
                    .strip_suffix(b"\n")
                    .unwrap()
            );
            match args[3].to_str().unwrap() {
                "begin" => {
                    assert_eq!(args[4], "--repository");
                    assert_eq!(args[5], var("EXPECTED_HOST"));
                    assert_eq!(args[6..8], ["--script", "lean-report"]);
                    assert_eq!(args[8], "--owner-pid");
                    let _: u32 = args[9].to_str().unwrap().parse().unwrap();
                    assert_eq!(args[10], "--parent-pid");
                    println!("1234567890abcdef1234567890abcdef:saved");
                }
                "finish" => {
                    assert_eq!(
                        args[4..],
                        [
                            "--state",
                            "1234567890abcdef1234567890abcdef:saved",
                            "--exit-code",
                            "17"
                        ]
                    );
                    fs::write(var("MAINTENANCE_RECEIPT"), b"finish").unwrap();
                }
                arg => panic!("unexpected maintenance command {arg}"),
            }
        }
        "bash" => {
            panic!("{}", Command::new("/bin/bash").args(args).exec());
        }
        "maintenance-worker" => {
            assert_worker();
            assert!(args.is_empty());
            assert!(env::var_os("PREFLIGHT_DEADLINE_AT").is_none());
            assert_eq!(
                var("TRURETURING_MAINTENANCE_RUN_ID"),
                "1234567890abcdef1234567890abcdef"
            );
            process::exit(17);
        }
        WORKER => {
            assert_worker();
            assert_eq!(&args, &worker()[1..]);
            if env::var_os("HOLD").is_some() {
                let mut detached = Command::new(env::current_exe().unwrap());
                unsafe {
                    detached.pre_exec(|| {
                        if libc::setsid() < 0 {
                            return Err(io::Error::last_os_error());
                        }
                        Ok(())
                    });
                }
                detached.env("SUPERVISOR_TEST", "detached").spawn().unwrap();
                let lock = File::create(var("WORKER_LOCK")).unwrap();
                lock.lock().unwrap();
                println!("worker-ready");
                loop {
                    std::thread::park();
                }
            }
            let mut input = Vec::new();
            io::stdin().read_to_end(&mut input).unwrap();
            assert_eq!(input, b"input\0bytes");
            io::stdout().write_all(OPAQUE_ARG).unwrap();
            io::stderr().write_all(WORKER_STDERR).unwrap();
            process::exit(67);
        }
        name => panic!("unexpected supervisor mock {name}"),
    }
    true
}

fn archived(root: &Path, path: PathBuf) {
    let f = Package::new(root, path);
    for role in ["lean-layer-common", "compile-fixture"] {
        let mut child = f
            .invoke(role)
            .args(worker())
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        child
            .stdin
            .take()
            .unwrap()
            .write_all(b"input\0bytes")
            .unwrap();
        let output = child.wait_with_output().unwrap();
        status(
            &output,
            67,
            &format!("stage=report-supervisor-{role} disk_free_kb=123456"),
        );
        assert_eq!(output.stdout, OPAQUE_ARG);
        assert!(output.stderr.starts_with(WORKER_STDERR));
        f.assert_clean();
    }

    let output = f.invoke("Invalid_Role").args(worker()).output().unwrap();
    assert_eq!(output.status.code(), Some(2));
    assert_eq!(
        output.stderr,
        b"report-supervisor: --role must use lowercase ASCII words\n"
    );
    assert!(output.stdout.is_empty());

    for role in ["lean-release-build", "lean-cache-slice"] {
        if role == "lean-cache-slice" {
            // Simulate the installed aggregate with conflicting host copies.
            let marker = f.host.join("Meta/tools-release.json");
            fs::create_dir_all(marker.parent().unwrap()).unwrap();
            fs::write(marker, "aggregate marker").unwrap();
            for name in [
                SCRIPT,
                OBSERVATION,
                "tools/scripts/lib/maintenance-log-lib.sh",
                MAINTENANCE,
            ] {
                let path = f.host.join(name);
                fs::create_dir_all(path.parent().unwrap()).unwrap();
                fs::write(path, "wrong support tree").unwrap();
            }
        }
        let receipt = root.join(format!("maintenance-finished-{role}"));
        let output = f
            .invoke(role)
            .args(["env", "-u", "PREFLIGHT_DEADLINE_AT", "maintenance-worker"])
            .env("TRURETURING_MAINTENANCE_SCRIPT", "lean-report")
            .env("MAINTENANCE_RECEIPT", &receipt)
            .env("PREFLIGHT_DEADLINE_AT", "99999999999")
            .output()
            .unwrap();
        status(
            &output,
            17,
            &format!("stage=report-supervisor-{role} disk_free_kb=123456"),
        );
        assert_eq!(fs::read(receipt).unwrap(), b"finish");
        f.assert_clean();
    }

    let output = f
        .invoke("lean-layer-0")
        .args(worker())
        .env("PREFLIGHT_DEADLINE_AT", "1")
        .output()
        .unwrap();
    status(
        &output,
        2,
        "PREFLIGHT_BUDGET_EXHAUSTED owner=outer-deadline",
    );
    assert!(output.stdout.is_empty());
    f.assert_clean();

    let worker_lock = root.join("worker.lock");
    let detached_lock = root.join("detached.lock");
    let mut command = f.invoke("lean-layer-0");
    command
        .args(worker())
        .env("HOLD", "1")
        .env("WORKER_LOCK", &worker_lock)
        .env("DETACHED_LOCK", &detached_lock);
    let mut child = command
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut stdout = BufReader::new(child.stdout.take().unwrap());
    let mut ready = [String::new(), String::new()];
    for line in &mut ready {
        assert!(stdout.read_line(line).unwrap() > 0);
    }
    ready.sort();
    assert_eq!(ready, ["detached-ready\n", "worker-ready\n"]);
    assert_eq!(
        unsafe { libc::kill(child.id() as libc::pid_t, libc::SIGTERM) },
        0
    );
    let output = child.wait_with_output().unwrap();
    status(
        &output,
        143,
        "stage=report-supervisor-lean-layer-0 disk_free_kb=123456",
    );
    for lock in [&worker_lock, &detached_lock] {
        File::options()
            .read(true)
            .write(true)
            .open(lock)
            .unwrap()
            .try_lock()
            .unwrap();
    }
    f.assert_clean();

    let output = command
        .env("STRATALINT_BUILD_TIMEOUT_SECONDS", "1")
        .output()
        .unwrap();
    status(&output, 124, "build exceeded 1s wall-clock budget");
    f.assert_clean();
}

pub fn run() {
    let temporary = tempfile::Builder::new()
        .prefix("compiler-supervisor-test-")
        .tempdir()
        .unwrap();
    let root = temporary.path().canonicalize().unwrap();
    launcher_syntax(&root);
    if let Some(path) = env::var_os("COMPILER_SUPERVISOR_TEST_PAYLOAD") {
        archived(&root, path.into());
        println!("archived compiler supervisor controls passed");
    }
}
