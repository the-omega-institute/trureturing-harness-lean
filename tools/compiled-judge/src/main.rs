#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#[path = "../../compiled-judge-runtime/src/byte_match.rs"]
mod byte_match;
mod capacity;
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
    use std::path::{Path, PathBuf};
    use std::{env, fs};

    const USAGE: &str = "Usage: trureturing-compiled-judge --typed-capacity-root ROOT\n       trureturing-compiled-judge --help | --version";

    fn diagnostic(subject: &str, error: io::Error) {
        eprintln!("trureturing-compiled-judge: {subject}: {error}");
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
        // The runtime owns the process group, allowance and private directory.
        // This CLI stays single-threaded while setting the Inspector environment.
        env::remove_var(CHECKOUT_FD);
        match crate::capacity::run(&root) {
            Ok(()) => 0,
            Err(error) => {
                eprintln!("trureturing-compiled-judge: {error}");
                error
                    .downcast_ref::<crate::capacity::ChildFailure>()
                    .map_or(1, |e| e.0)
            }
        }
    }

    pub fn main() -> std::process::ExitCode {
        let name = env::args_os().next().unwrap_or_default();
        if Path::new(&name).file_name().is_some_and(|n| n == "python3") {
            let args: Vec<_> = env::args_os().skip(1).collect();
            let bytes: Vec<_> = args.iter().map(|arg| arg.as_encoded_bytes()).collect();
            if policy::writer(&bytes) {
                return trureturing_compiler_cache::typed::stream(&args[3]);
            }
            eprintln!("unexpected Inspector material command");
            return std::process::ExitCode::from(2);
        }
        normal().into()
    }

    fn normal() -> u8 {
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
    driver::main()
}
