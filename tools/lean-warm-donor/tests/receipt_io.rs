use std::env;
use std::ffi::{OsStr, OsString};
use std::fs::{self, File};
use std::io::{self, Write};
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::os::unix::fs::{symlink, PermissionsExt};
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::path::{Path, PathBuf};
use std::process::{self, Command, Stdio};

const RUN_ID: &str = "TRURETURING_MAINTENANCE_RUN_ID";
const PARENT_ID: &str = "0123456789abcdef0123456789abcdef";
const WARMED: &[u8] =
    b"LEAN_DONOR_WARM {\"status\":\"warmed\",\"phase\":\"complete\",\"reason\":null}\n";

// The test executable also acts as the two mocked external commands.
fn main() {
    let mut args = env::args_os();
    let executable = args.next().unwrap();
    match Path::new(&executable).file_name().and_then(OsStr::to_str) {
        Some("git") => mock_git(args.collect()),
        Some("make") => mock_make(args.collect()),
        _ => {
            // Cargo also invokes this binary for filtered unit-test runs.
            if args.next().is_none_or(|arg| {
                let filter = arg.to_string_lossy();
                filter.starts_with('-') || "receipt_io".contains(filter.as_ref())
            }) {
                check_cli();
            }
        }
    }
}

fn mock_git(args: Vec<OsString>) {
    if args == ["rev-parse", "--show-toplevel"] {
        let mut stdout = io::stdout().lock();
        stdout
            .write_all(env::current_dir().unwrap().as_os_str().as_bytes())
            .unwrap();
        stdout.write_all(b"\n").unwrap();
    } else if args == ["symbolic-ref", "--quiet", "--short", "HEAD"] {
        println!(
            "{}",
            env::var("FIXTURE_BRANCH").unwrap_or_else(|_| "dev".into())
        );
    } else if args == ["status", "--porcelain", "--untracked-files=normal"] {
    } else if args == ["pull", "--ff-only", "origin", "dev"] {
        check_run_id();
        process::exit(env::var("FIXTURE_PULL").unwrap().parse().unwrap());
    } else {
        panic!("unexpected git arguments {args:?}");
    }
}

fn mock_make(args: Vec<OsString>) {
    assert_eq!(args.len(), 5);
    assert_eq!(args[0], "-C");
    assert_eq!(args[1], env::current_dir().unwrap().into_os_string());
    assert_eq!(args[2..], ["lean", "FULL_BUILD=1", "LEAN_TARGETS="]);
    assert_eq!(env::var("STRATALINT_WARM_DONOR").unwrap(), "1");
    check_run_id();
    process::exit(env::var("FIXTURE_MAKE").unwrap().parse().unwrap());
}

fn check_run_id() {
    let id = env::var(RUN_ID).unwrap();
    assert!(id.len() == 32 && id.bytes().all(|c| c.is_ascii_hexdigit()));
    assert_ne!(id, PARENT_ID);
    if env::var_os("FIXTURE_LOG_UNAVAILABLE").is_none() {
        let log = PathBuf::from(env::var_os("FIXTURE_LOG").unwrap());
        // SAFETY: getppid only reads the current parent process ID.
        let donor = unsafe { libc::getppid() };
        assert!(rows(&log)
            .iter()
            .any(|r| r["event"] == "run_started" && r["pid"] == donor && r["run_id"] == id));
    }
}

fn rows(log: &Path) -> Vec<serde_json::Value> {
    let text = fs::read_to_string(log).unwrap();
    text.lines()
        .map(|line| {
            if cfg!(target_os = "linux") {
                assert!(line.contains(r"checkout with space \udcff"), "{line}");
            }
            // serde_json strings must be valid Unicode. Check the raw filesystem
            // escape above before decoding all other fields.
            serde_json::from_str(&line.replace(r"\udcff", r"\ufffd")).unwrap()
        })
        .collect()
}

fn check_rows(log: &Path, checkout: &Path, code: Option<i32>) {
    let records = rows(log);
    assert_eq!(records.len(), if code.is_some() { 2 } else { 1 });
    let start = &records[0];
    assert_eq!(start["event"], "run_started");
    assert_eq!(start["schema"], 1);
    assert_eq!(start["parent_pid"], process::id());
    assert_eq!(start["parent_run_id"], PARENT_ID);
    assert_eq!(start["script"], "warm-donor");
    assert_eq!(start["repository"], checkout.to_string_lossy().as_ref());
    assert!(start["time"].as_str().unwrap().ends_with("+00:00"));
    assert!(start["pid"].as_u64().unwrap() > 0);
    assert_eq!(start["run_id"].as_str().unwrap().len(), 32);
    if let Some(code) = code {
        assert_eq!(records[1]["event"], "run_finished");
        assert_eq!(records[1]["exit_code"], code);
        assert!(records[1]["duration_seconds"].as_f64().unwrap() >= 0.0);
        for key in [
            "run_id",
            "parent_run_id",
            "pid",
            "parent_pid",
            "repository",
            "schema",
            "script",
        ] {
            assert_eq!(records[1][key], start[key], "{key}");
        }
    }
}

struct TemporaryDirectory(PathBuf);

impl TemporaryDirectory {
    fn create() -> Self {
        let mut template = env::temp_dir()
            .join("lean-warm-donor-XXXXXX")
            .into_os_string()
            .into_vec();
        template.push(0);
        // SAFETY: mkdtemp receives a writable, NUL-terminated path template.
        let result = unsafe { libc::mkdtemp(template.as_mut_ptr().cast()) };
        assert!(!result.is_null(), "mkdtemp: {}", io::Error::last_os_error());
        template.pop();
        Self(PathBuf::from(OsString::from_vec(template)))
    }
}

impl Drop for TemporaryDirectory {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[derive(Clone, Copy, Debug)]
enum Stdout {
    Closed,
    ReadOnly,
    BrokenPipe(libc::sighandler_t),
    DevNull,
}

impl Stdout {
    fn configure(self, command: &mut Command, read_only: &Path) {
        match self {
            Self::Closed => {
                command.stdout(Stdio::null());
                // SAFETY: the hook closes only the child's stdout after stdio setup.
                unsafe {
                    command.pre_exec(|| {
                        if libc::close(libc::STDOUT_FILENO) == -1 {
                            return Err(io::Error::last_os_error());
                        }
                        Ok(())
                    });
                }
            }
            Self::ReadOnly => {
                command.stdout(File::open(read_only).unwrap());
            }
            Self::BrokenPipe(disposition) => {
                let (reader, writer) = io::pipe().unwrap();
                drop(reader);
                command.stdout(writer);
                // SAFETY: the hook sets a POSIX disposition in the child before exec.
                unsafe {
                    command.pre_exec(move || {
                        if libc::signal(libc::SIGPIPE, disposition) == libc::SIG_ERR {
                            return Err(io::Error::last_os_error());
                        }
                        Ok(())
                    });
                }
            }
            Self::DevNull => {
                command.stdout(Stdio::null());
            }
        }
    }
}

fn check_cli() {
    let temporary = TemporaryDirectory::create();
    let fixture = temporary.0.canonicalize().unwrap();
    let shims = fixture.join("bin");
    fs::create_dir(&shims).unwrap();
    for name in ["git", "make"] {
        symlink(env::current_exe().unwrap(), shims.join(name)).unwrap();
    }
    // Linux filesystems permit non-UTF-8 names. macOS volumes can reject them.
    let checkout = if cfg!(target_os = "linux") {
        fixture.join(OsStr::from_bytes(b"checkout with space \xff"))
    } else {
        fixture.join("checkout with space")
    };
    fs::create_dir(&checkout).unwrap();
    let log_dir = fixture.join("logs");
    let log = log_dir.join("warm-donor.jsonl");
    let donor = || {
        let mut command = Command::new(env!("CARGO_BIN_EXE_trureturing-lean-warm-donor"));
        command
            .env("PATH", &shims)
            .env("FULL_BUILD", "1")
            .env("LEAN_TARGETS", "inherited targets")
            .env(RUN_ID, PARENT_ID)
            .env("TRURETURING_MAINTENANCE_LOG_DIR", &log_dir)
            .env("FIXTURE_LOG", &log)
            .env("FIXTURE_CHECKOUT", &checkout)
            .env("FIXTURE_PULL", "0")
            .env("FIXTURE_MAKE", "0");
        command
    };

    let version = donor().arg("--version").output().unwrap();
    assert!(version.status.success(), "{version:?}");
    assert_eq!(
        version.stdout,
        format!(
            "trureturing-lean-warm-donor {}\n",
            env!("CARGO_PKG_VERSION")
        )
        .as_bytes()
    );

    let run = || {
        let mut command = donor();
        command.arg("--repository").arg(&checkout);
        command
    };
    let declined = run().env("FULL_BUILD", "01").output().unwrap();
    assert_eq!(declined.status.code(), Some(2), "{declined:?}");
    assert!(declined.stdout.is_empty());
    assert!(declined
        .stderr
        .starts_with(b"full build requires explicit FULL_BUILD=1"));
    assert!(!log.exists());

    let normal = run().output().unwrap();
    assert!(normal.status.success(), "{normal:?}");
    assert_eq!(normal.stdout, WARMED);
    check_rows(&log, &checkout, Some(0));
    assert_eq!(
        fs::metadata(&log).unwrap().permissions().mode() & 0o777,
        0o600
    );
    assert_eq!(
        fs::metadata(&log_dir).unwrap().permissions().mode() & 0o777,
        0o700
    );

    fs::write(&log, "").unwrap();
    let skip = run().env("FIXTURE_BRANCH", "feature").output().unwrap();
    assert_eq!(skip.status.code(), Some(0));
    assert!(skip
        .stdout
        .starts_with(b"LEAN_DONOR_WARM {\"status\":\"skipped\""));
    check_rows(&log, &checkout, Some(0));

    // A regular file cannot contain the maintenance log. Children still get
    // a fresh correlation ID and their status still determines the receipt.
    let failed = run()
        .env("TRURETURING_MAINTENANCE_LOG_DIR", &log)
        .env("FIXTURE_LOG_UNAVAILABLE", "1")
        .env("FIXTURE_MAKE", "23")
        .output()
        .unwrap();
    assert_eq!(failed.status.code(), Some(23), "{failed:?}");
    assert!(failed
        .stdout
        .starts_with(b"LEAN_DONOR_WARM {\"status\":\"failed\""));

    fs::write(&log, "").unwrap();
    let children: Vec<_> = (0..8)
        .map(|_| run().stdout(Stdio::null()).spawn().unwrap())
        .collect();
    for mut child in children {
        assert!(child.wait().unwrap().success());
    }
    let records = rows(&log);
    assert_eq!(records.len(), 16);
    let mut runs = std::collections::HashMap::new();
    for row in &records {
        runs.entry(row["run_id"].as_str().unwrap())
            .or_insert_with(Vec::new)
            .push(row["event"].as_str().unwrap());
    }
    assert_eq!(runs.len(), 8);
    assert!(runs.values().all(|r| r == &["run_started", "run_finished"]));

    let read_only = fixture.join("read-only");
    fs::write(&read_only, "").unwrap();
    for stdout in [
        Stdout::Closed,
        Stdout::ReadOnly,
        Stdout::BrokenPipe(libc::SIG_IGN),
        Stdout::BrokenPipe(libc::SIG_DFL),
        Stdout::DevNull,
    ] {
        for (pull, make) in [(0, 0), (19, 0), (0, 23)] {
            fs::write(&log, "").unwrap();
            let mut command = run();
            command
                .env("FIXTURE_PULL", pull.to_string())
                .env("FIXTURE_MAKE", make.to_string());
            stdout.configure(&mut command, &read_only);
            let output = command.output().unwrap();
            let context = format!("{stdout:?}, pull {pull}, make {make}: {output:?}");
            assert!(output.stdout.is_empty(), "{context}");
            if matches!(stdout, Stdout::BrokenPipe(libc::SIG_DFL)) {
                assert_eq!(output.status.signal(), Some(libc::SIGPIPE), "{context}");
                assert!(output.stderr.is_empty(), "{context}");
                check_rows(&log, &checkout, None);
            } else {
                let errno = match stdout {
                    Stdout::Closed | Stdout::ReadOnly => Some(libc::EBADF),
                    Stdout::BrokenPipe(_) => Some(libc::EPIPE),
                    Stdout::DevNull => None,
                };
                let child_code = pull.max(make);
                let code = if child_code == 0 && errno.is_some() {
                    1
                } else {
                    child_code
                };
                assert_eq!(output.status.code(), Some(code), "{context}");
                check_rows(&log, &checkout, Some(code));
                if let Some(errno) = errno {
                    let diagnostic = String::from_utf8_lossy(&output.stderr);
                    assert!(
                        diagnostic.contains(&format!("(os error {errno})")),
                        "{context}"
                    );
                } else {
                    assert!(output.stderr.is_empty(), "{context}");
                }
            }
            println!("{stdout:?}, pull {pull}, make {make} passed");
        }
    }
}
