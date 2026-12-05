use std::env;
use std::ffi::{OsStr, OsString};
use std::fs::{self, File};
use std::io::{self, BufRead, BufReader, Read, Write};
use std::net::{Ipv4Addr, UdpSocket};
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::{symlink, PermissionsExt};
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{self, Command, Output, Stdio};
use std::time::Duration;

const ENTRY: &str = "trureturing-report-supervisor";
const SCRIPT: &str = "tools/scripts/report/report-supervisor.sh";
const OBSERVATION: &str = "tools/scripts/lib/resource-observation-lib.sh";
const MAINTENANCE: &str = "tools/scripts/maintenance_log.py";
const LAYER: [&str; 11] = [
    "python3",
    "tools/scripts/worktree/lean_compile_layers.py",
    "build",
    "--stage",
    "0",
    "--artifacts",
    "artifacts with spaces",
    "--target",
    "Omega.First",
    "Omega.Second",
    "Omega.Third",
];
const EXTERNAL: &str = "independent compiler";
const WORKER_OUTPUT: &[u8] = b"worker stdout \xff";
const WORKER_ERROR: &[u8] = b"worker stderr \xfe\n";

fn external_args() -> [&'static OsStr; 4] {
    [
        OsStr::new("--"),
        OsStr::new(""),
        OsStr::new("--role"),
        OsStr::from_bytes(b"arg \xff\n"),
    ]
}

fn status(output: &Output, expected: i32, diagnostic: &str) {
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert_eq!(output.status.code(), Some(expected), "{stderr}");
    assert!(stderr.contains(diagnostic), "{stderr}");
}

fn invoke(binary: &Path, host: &Path, role: impl AsRef<OsStr>) -> Command {
    let mut command = Command::new(binary);
    command
        .arg("--host-root")
        .arg(host)
        .arg("--role")
        .arg(role)
        .arg("--");
    command
}

fn admission(root: &Path) {
    let binary = root.join(ENTRY);
    symlink(
        env!("CARGO_BIN_EXE_trureturing-compiled-judge-runtime"),
        &binary,
    )
    .unwrap();
    for role in [
        b"".as_slice(),
        b"-leading",
        b"Lean",
        b"lean_0",
        b"lean/0",
        b"a\xff",
    ] {
        status(
            &invoke(&binary, root, OsStr::from_bytes(role))
                .arg(EXTERNAL)
                .output()
                .unwrap(),
            2,
            "invalid role or missing command after --",
        );
    }
    status(
        &invoke(&binary, root, "0").output().unwrap(),
        2,
        "invalid role or missing command after --",
    );
    status(
        &Command::new(&binary)
            .arg("--host-root")
            .arg(root)
            .args([
                "--role",
                "lean-release-build",
                "--lean-slot",
                "--",
                EXTERNAL,
            ])
            .output()
            .unwrap(),
        2,
        "Usage:",
    );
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
        for directory in [
            &cwd,
            &host.join("Meta"),
            &host.join("tools/scripts/lib"),
            &host.join("tools/scripts/report"),
            &bin,
        ] {
            fs::create_dir_all(directory).unwrap();
        }
        for name in [
            "tools/scripts/lib/maintenance-log-lib.sh",
            MAINTENANCE,
            OBSERVATION,
            SCRIPT,
        ] {
            fs::write(host.join(name), "wrong support tree").unwrap();
        }
        for name in ["python3", EXTERNAL, "bash", "df"] {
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

    fn maintenance(&self, command: &mut Command) {
        command
            .env("TRURETURING_MAINTENANCE_SCRIPT", "lean-report")
            .env(
                "MAINTENANCE_RECEIPT",
                self.state.join("maintenance-finished"),
            );
    }

    fn observed(&self, output: &Output, role: &str, expected: i32) {
        status(
            output,
            expected,
            &format!("stage=report-supervisor-{role} disk_free_kb=123456"),
        );
        let receipt = self.state.join("maintenance-finished");
        assert_eq!(fs::read_to_string(&receipt).unwrap(), expected.to_string());
        fs::remove_file(receipt).unwrap();
        self.assert_clean();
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
    if mode == "orphan-parent" {
        assert!(unsafe { libc::setsid() } > 0);
        Command::new(env::current_exe().unwrap())
            .env("SUPERVISOR_TEST", "orphan")
            .env("ORPHAN_PARENT", process::id().to_string())
            .spawn()
            .unwrap();
        return true;
    }
    if mode == "orphan" {
        // The worker closes this pipe only after the intermediate parent exits.
        let mut byte = [0];
        assert_eq!(io::stdin().read(&mut byte).unwrap(), 0);
        let parent = var("ORPHAN_PARENT").to_str().unwrap().parse().unwrap();
        assert_ne!(unsafe { libc::getppid() }, parent);
        assert_eq!(unsafe { libc::getpgrp() }, parent);
        assert!(unsafe { libc::fcntl(9, libc::F_GETFD) } >= 0);
        let lock = File::create(var("ORPHAN_LOCK")).unwrap();
        lock.lock().unwrap();
        let ready = UdpSocket::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
        ready
            .connect(var("ORPHAN_READY").to_str().unwrap())
            .unwrap();
        ready
            .set_read_timeout(Some(Duration::from_secs(30)))
            .unwrap();
        ready.send(b"R").unwrap();
        let _ = ready.recv(&mut byte);
        return true;
    }
    if mode == "unrelated" {
        let mut byte = [0];
        process::exit(
            if io::stdin().read_exact(&mut byte).is_ok() && byte == [b'P'] {
                0
            } else {
                1
            },
        );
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
                    assert_eq!(args.len(), 8);
                    assert_eq!(
                        args[4..7],
                        [
                            "--state",
                            "1234567890abcdef1234567890abcdef:saved",
                            "--exit-code"
                        ]
                    );
                    fs::write(var("MAINTENANCE_RECEIPT"), args[7].as_bytes()).unwrap();
                }
                arg => panic!("unexpected maintenance command {arg}"),
            }
        }
        "bash" => {
            assert!(Path::new(&args[0]).is_absolute());
            panic!("{}", Command::new("/bin/bash").args(args).exec());
        }
        EXTERNAL => {
            assert_worker();
            assert_eq!(args, external_args());
            assert_eq!(
                var("TRURETURING_MAINTENANCE_RUN_ID"),
                "1234567890abcdef1234567890abcdef"
            );
            if mode == "signal-worker" {
                assert_eq!(unsafe { libc::raise(libc::SIGTERM) }, 0);
                panic!("SIGTERM did not terminate the worker");
            }
            if mode == "revoke-entry" || mode == "remove-entry" {
                let entry = var("PRIVATE_SUPERVISOR_ENTRY");
                if mode == "revoke-entry" {
                    fs::set_permissions(entry, fs::Permissions::from_mode(0o644)).unwrap();
                } else {
                    fs::remove_file(entry).unwrap();
                }
                io::stdout().write_all(WORKER_OUTPUT).unwrap();
                io::stdout().flush().unwrap();
                io::stderr().write_all(WORKER_ERROR).unwrap();
                if mode == "remove-entry" {
                    loop {
                        std::thread::park();
                    }
                }
            }
            if mode == "orphan-worker" {
                let mut parent = Command::new(env::current_exe().unwrap())
                    .env("SUPERVISOR_TEST", "orphan-parent")
                    .stdin(Stdio::piped())
                    .stdout(Stdio::null())
                    .stderr(Stdio::null())
                    .spawn()
                    .unwrap();
                let ready = parent.stdin.take().unwrap();
                assert!(parent.wait().unwrap().success());
                drop(ready);
                loop {
                    std::thread::park();
                }
            }
            process::exit(37);
        }
        "python3" => {
            assert_worker();
            assert_eq!(args, LAYER[1..]);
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
            io::stdout().write_all(WORKER_OUTPUT).unwrap();
            eprintln!("worker stderr");
            process::exit(67);
        }
        name => panic!("unexpected supervisor mock {name}"),
    }
    true
}

fn unavailable_entry(root: &Path, payload: &Path) {
    let mut outcomes = Vec::new();
    for (mode, timeout) in [("revoke-entry", "0"), ("remove-entry", "3")] {
        let case = root.join(mode);
        let package = case.join("package");
        for name in [
            "LICENSE",
            "provenance.json",
            ENTRY,
            SCRIPT,
            OBSERVATION,
            "tools/scripts/lib/maintenance-log-lib.sh",
            MAINTENANCE,
        ] {
            let target = package.join(name);
            fs::create_dir_all(target.parent().unwrap()).unwrap();
            fs::copy(payload.join(name), target).unwrap();
        }
        let f = Package::new(&case, package);
        let entry = f.path.join(ENTRY);
        let role = "lean-release-build";
        let mut command = f.invoke(role);
        f.maintenance(&mut command);
        let output = command
            .arg(f.bin.join(EXTERNAL))
            .args(external_args())
            .env("SUPERVISOR_TEST", mode)
            .env("PRIVATE_SUPERVISOR_ENTRY", &entry)
            .env("STRATALINT_BUILD_TIMEOUT_SECONDS", timeout)
            .output()
            .unwrap();
        if mode == "revoke-entry" {
            assert_eq!(fs::metadata(entry).unwrap().permissions().mode() & 0o111, 0);
        } else {
            assert!(!entry.exists());
            status(
                &output,
                output.status.code().unwrap(),
                "build exceeded 3s wall-clock budget",
            );
        }
        let observed = output.status.code().unwrap();
        f.observed(&output, role, observed);
        assert_eq!(output.stdout, WORKER_OUTPUT);
        assert!(output
            .stderr
            .windows(WORKER_ERROR.len())
            .any(|line| line == WORKER_ERROR));
        outcomes.push(observed);
    }
    assert_eq!(outcomes, [37, 124], "revoked entry, then removed entry");
    println!("unavailable supervisor entry preserved exit 37 and timeout 124");
}

fn orphan_cleanup(f: &Package, root: &Path) {
    let role = "lean-layer-0";
    let lock = root.join("orphan.lock");
    let ready = UdpSocket::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
    ready
        .set_read_timeout(Some(Duration::from_secs(15)))
        .unwrap();
    let mut unrelated = Command::new(env::current_exe().unwrap())
        .env_clear()
        .env("SUPERVISOR_TEST", "unrelated")
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    let mut command = f.invoke(role);
    f.maintenance(&mut command);
    let child = command
        .arg(f.bin.join(EXTERNAL))
        .args(external_args())
        .env("SUPERVISOR_TEST", "orphan-worker")
        .env("ORPHAN_LOCK", &lock)
        .env("ORPHAN_READY", ready.local_addr().unwrap().to_string())
        .env("STRATALINT_BUILD_TIMEOUT_SECONDS", "30")
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut message = [0; 2];
    let announcement = ready.recv_from(&mut message);
    let term = unsafe { libc::kill(child.id() as libc::pid_t, libc::SIGTERM) };
    let output = child.wait_with_output().unwrap();
    let probe = unrelated.stdin.take().unwrap().write_all(b"P");
    let unrelated_status = unrelated.wait().unwrap();

    let (length, peer) = announcement.expect("orphan did not announce readiness");
    let orphan_exit = File::options()
        .read(true)
        .write(true)
        .open(lock)
        .unwrap()
        .try_lock();
    // Release a surviving orphan before reporting a cleanup failure.
    let _ = ready.send_to(b"X", peer);
    assert_eq!(&message[..length], b"R");
    assert_eq!(term, 0);
    f.observed(&output, role, 143);
    orphan_exit.expect("marker-only orphan survived supervisor TERM");
    probe.unwrap();
    assert!(unrelated_status.success());
    println!("TERM cleaned up the marker-only orphan and spared the unrelated worker");
}

fn archived(root: &Path, path: PathBuf) {
    let f = Package::new(root, path);
    let role = "lean-layer-0";
    let mut child = f
        .invoke(role)
        .args(LAYER)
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
    status(&output, 67, "worker stderr");
    status(
        &output,
        67,
        "stage=report-supervisor-lean-layer-0 disk_free_kb=123456",
    );
    assert_eq!(output.stdout, WORKER_OUTPUT);
    f.assert_clean();

    // Exercise the same package with the aggregate marker present.
    fs::write(f.host.join("Meta/tools-release.json"), "aggregate marker").unwrap();
    let external_role = "0-external--";
    let mut external = f.invoke(external_role);
    external.arg(f.bin.join(EXTERNAL)).args(external_args());
    f.maintenance(&mut external);
    let output = external.output().unwrap();
    f.observed(&output, external_role, 37);
    assert!(output.stdout.is_empty());

    let output = external
        .env("SUPERVISOR_TEST", "signal-worker")
        .output()
        .unwrap();
    f.observed(&output, external_role, 143);

    for executable in ["", "missing-supervisor-test-compiler"] {
        let mut command = f.invoke(external_role);
        f.maintenance(&mut command);
        let output = command.arg(executable).output().unwrap();
        f.observed(&output, external_role, 127);
    }

    let output = f
        .invoke(role)
        .args(LAYER)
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
    let mut command = f.invoke(role);
    f.maintenance(&mut command);
    command
        .args(LAYER)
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
    f.observed(&output, role, 143);
    for lock in [&worker_lock, &detached_lock] {
        File::options()
            .read(true)
            .write(true)
            .open(lock)
            .unwrap()
            .try_lock()
            .unwrap();
    }
    let output = command
        .env("STRATALINT_BUILD_TIMEOUT_SECONDS", "1")
        .output()
        .unwrap();
    status(&output, 124, "build exceeded 1s wall-clock budget");
    f.observed(&output, role, 124);
    orphan_cleanup(&f, root);
}

pub fn run() {
    let temporary = tempfile::Builder::new()
        .prefix("compiler-supervisor-test-")
        .tempdir()
        .unwrap();
    let root = temporary.path().canonicalize().unwrap();
    admission(&root);
    if let Some(path) = env::var_os("COMPILER_SUPERVISOR_TEST_PAYLOAD") {
        unavailable_entry(&root, Path::new(&path));
        archived(&root, path.into());
        println!("archived compiler supervisor controls passed");
    }
}
