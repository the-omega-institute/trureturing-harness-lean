#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#[path = "../../compiled-judge-runtime/src/byte_match.rs"]
mod byte_match;
mod policy;

#[cfg(verus_keep_ghost)]
#[path = "../tests/driver.rs"]
mod driver_tests;

#[cfg(not(verus_keep_ghost))]
mod driver {
    use crate::policy::{self, Entry};
    use std::io;
    use std::os::fd::FromRawFd;
    use std::os::unix::fs::MetadataExt;
    use std::os::unix::process::ExitStatusExt;
    use std::path::{Path, PathBuf};
    use std::process::Command;
    use std::{env, fs};

    const CAPACITY_ARGS: [&str; 5] = ["-B", "-m", "unittest", "test_typed_capacity", "-v"];
    const USAGE: &str = "Usage: trureturing-compiled-judge --typed-capacity-root ROOT\n       trureturing-compiled-judge --help | --version";

    fn diagnostic(subject: &str, error: io::Error) {
        eprintln!("trureturing-compiled-judge: {subject}: {error}");
    }

    fn status(command: &mut Command) -> u8 {
        match command.status() {
            Ok(status) => policy::child_status(
                status.code().map(|code| code as u8),
                status.signal().map(|signal| signal as u8),
            ),
            Err(error) => {
                let code = policy::launch_failure(error.kind() == io::ErrorKind::NotFound);
                diagnostic(&command.get_program().to_string_lossy(), error);
                code
            }
        }
    }

    fn in_directory(command: &mut Command, directory: &Path, previous: &Path) -> u8 {
        // Change directory before resolving the executable, including relative PATH entries.
        if let Err(error) = env::set_current_dir(directory) {
            diagnostic(&format!("cd {}", directory.display()), error);
            return 1;
        }
        status(command.env("PWD", directory).env("OLDPWD", previous))
    }

    const CHECKOUT_FD: &str = "TRURETURING_JUDGE_CHECKOUT_FD";

    fn inherited_checkout(root: &Path) -> io::Result<bool> {
        let Some(fd) = env::var(CHECKOUT_FD)
            .ok()
            .and_then(|v| v.parse::<i32>().ok())
            .filter(|fd| *fd > 2)
        else {
            return Ok(false);
        };
        // SAFETY: duplicate first. An invalid or stale descriptor fails without
        // taking ownership of a descriptor named by the environment.
        let copy = unsafe { libc::fcntl(fd, libc::F_DUPFD_CLOEXEC, 3) };
        if copy < 0 {
            return Err(io::Error::last_os_error());
        }
        // SAFETY: fcntl returned a fresh owned descriptor.
        let inherited = unsafe { fs::File::from_raw_fd(copy) };
        let actual = inherited.metadata()?;
        let probe = fs::File::open(root)?;
        let expected = probe.metadata()?;
        // An independent reader must be excluded. Only the same open file
        // description can then confirm the existing exclusive flock without
        // blocking. Never convert or unlock the runtime's descriptor.
        let exclusive = matches!(probe.try_lock_shared(), Err(fs::TryLockError::WouldBlock));
        let owner = exclusive
            && actual.dev() == expected.dev()
            && actual.ino() == expected.ino()
            && inherited.try_lock().is_ok();
        Ok(policy::checkout(
            actual.dev(),
            actual.ino(),
            expected.dev(),
            expected.ino(),
            exclusive,
            owner,
        ))
    }

    fn run(root: PathBuf) -> u8 {
        let root = match fs::canonicalize(&root) {
            Ok(root) if root.is_dir() => root,
            Ok(_) => {
                eprintln!(
                    "trureturing-compiled-judge: {} is not a directory",
                    root.display()
                );
                return 1;
            }
            Err(error) => {
                diagnostic(&format!("resolve host root {}", root.display()), error);
                return 1;
            }
        };
        match inherited_checkout(&root) {
            Ok(true) => {}
            Ok(false) => {
                eprintln!("trureturing-compiled-judge: missing or mismatched checkout guard");
                return 1;
            }
            Err(error) => {
                diagnostic("checkout guard", error);
                return 1;
            }
        }
        let charge_capacity = policy::charge_capacity(
            env::var_os("STRATALINT_CI_COMPUTE_BUDGET")
                .unwrap_or_default()
                .as_encoded_bytes(),
            env::var_os("STRATALINT_CI_COMPUTE_ACTIVE")
                .unwrap_or_default()
                .as_encoded_bytes(),
        );
        // The runtime owns the checkout from Lake build through this last read.
        let mut command = Command::new("python3");
        command
            .env_remove("STRATALINT_NATIVE_SOURCE_ROOT")
            .env_remove(CHECKOUT_FD);
        if charge_capacity {
            command
                .arg(root.join("tools/scripts/workflow/ci_compute.py"))
                .args(["run", "--", "python3"]);
        }
        in_directory(
            command.args(CAPACITY_ARGS),
            &root.join("tools/lean-inspector/tests"),
            &root,
        )
    }

    pub fn main() -> u8 {
        let args: Vec<_> = env::args_os().skip(1).collect();
        let bytes: Vec<_> = args.iter().map(|arg| arg.as_encoded_bytes()).collect();
        match policy::entry(&bytes) {
            Entry::Run => return run(PathBuf::from(&args[1])),
            Entry::Help => println!("{USAGE}"),
            Entry::Version => println!("trureturing-compiled-judge {}", env!("CARGO_PKG_VERSION")),
            Entry::Usage => {
                eprintln!("{USAGE}");
                return 2;
            }
        }
        0
    }
}

#[cfg(not(verus_keep_ghost))]
fn main() -> std::process::ExitCode {
    driver::main().into()
}
