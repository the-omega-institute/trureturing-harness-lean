use std::env;
use std::ffi::{OsStr, OsString};
use std::fs::{self, File, OpenOptions};
use std::io::{self, Write};
use std::os::unix::ffi::{OsStrExt, OsStringExt};
use std::os::unix::fs::symlink;
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::path::{Path, PathBuf};
use std::process::{self, Command, Stdio};

const RUN_ID: &str = "0123456789abcdef0123456789abcdef";
const WARMED: &[u8] =
    b"LEAN_DONOR_WARM {\"status\":\"warmed\",\"phase\":\"complete\",\"reason\":null}\n";

// The test executable also acts as the three mocked external commands.
fn main() {
    let mut args = env::args_os();
    let executable = args.next().unwrap();
    match Path::new(&executable).file_name().and_then(OsStr::to_str) {
        Some("git") => mock_git(args.collect()),
        Some("make") => mock_make(args.collect()),
        Some("python3") => mock_logger(args.collect()),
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
        println!("dev");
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
    assert_eq!(env::var("TRURETURING_MAINTENANCE_RUN_ID").unwrap(), RUN_ID);
}

fn mock_logger(args: Vec<OsString>) {
    assert_eq!(args[..3], ["-B", "-c", "logger fixture"]);
    let mut log = OpenOptions::new()
        .append(true)
        .open(env::var_os("FIXTURE_LOG").unwrap())
        .unwrap();
    match args[3].to_str().unwrap() {
        "begin" => {
            assert_eq!(args[4..7], ["--script", "warm-donor", "--repository"]);
            assert_eq!(args[7], env::var_os("FIXTURE_CHECKOUT").unwrap());
            writeln!(log, "begin").unwrap();
            println!("{RUN_ID}:state");
        }
        "finish" => {
            check_run_id();
            assert_eq!(
                args[4..7],
                ["--state", &format!("{RUN_ID}:state"), "--exit-code"]
            );
            writeln!(log, "finish {}", args[7].to_str().unwrap()).unwrap();
        }
        action => panic!("unexpected maintenance action {action}"),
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
    for name in ["git", "make", "python3"] {
        symlink(env::current_exe().unwrap(), shims.join(name)).unwrap();
    }
    // Linux filesystems permit non-UTF-8 names. macOS volumes can reject them.
    let checkout = if cfg!(target_os = "linux") {
        fixture.join(OsStr::from_bytes(b"checkout with space \xff"))
    } else {
        fixture.join("checkout with space")
    };
    fs::create_dir_all(checkout.join("tools/scripts")).unwrap();
    fs::write(
        checkout.join("tools/scripts/maintenance_log.py"),
        "logger fixture",
    )
    .unwrap();
    let log = fixture.join("maintenance.log");
    let donor = || {
        let mut command = Command::new(env!("CARGO_BIN_EXE_trureturing-lean-warm-donor"));
        command
            .env("PATH", &shims)
            .env("FULL_BUILD", "1")
            .env("LEAN_TARGETS", "inherited targets")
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

    fs::write(&log, "").unwrap();
    let normal = run().output().unwrap();
    assert!(normal.status.success(), "{normal:?}");
    assert_eq!(normal.stdout, WARMED);
    assert_eq!(fs::read_to_string(&log).unwrap(), "begin\nfinish 0\n");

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
            let maintenance = fs::read_to_string(&log).unwrap();
            if matches!(stdout, Stdout::BrokenPipe(libc::SIG_DFL)) {
                assert_eq!(output.status.signal(), Some(libc::SIGPIPE), "{context}");
                assert!(output.stderr.is_empty(), "{context}");
                assert_eq!(maintenance, "begin\n", "{context}");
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
                assert_eq!(maintenance, format!("begin\nfinish {code}\n"), "{context}");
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
