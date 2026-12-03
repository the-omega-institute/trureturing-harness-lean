#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
mod policy;

#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::policy::{advance, full_build, Next, Observation, Outcome, Step};
    use std::env;
    use std::ffi::{OsStr, OsString};
    use std::fs::{self, Metadata};
    use std::io::{self, Write};
    use std::os::fd::{AsFd, AsRawFd, BorrowedFd};
    use std::os::unix::ffi::OsStrExt;
    use std::os::unix::fs::MetadataExt;
    use std::os::unix::process::ExitStatusExt;
    use std::path::{Path, PathBuf};
    use std::process::{Command, ExitStatus, Stdio};
    use std::sync::atomic::{AtomicBool, Ordering};

    const RUN_ID: &str = "TRURETURING_MAINTENANCE_RUN_ID";
    const BUILD_REQUIRED: &str =
        "full build requires explicit FULL_BUILD=1; use scoped targets instead";

    struct MaintenanceLog {
        source: String,
        state: String,
        run_id: String,
    }

    impl MaintenanceLog {
        fn observer(source: &str) -> Command {
            let mut command = Command::new("python3");
            command
                .args(["-B", "-c", source])
                .current_dir("/")
                .stdin(Stdio::null())
                .stderr(Stdio::null());
            command
        }

        fn begin(root: &Path) -> Option<Self> {
            // Keep the same logger available to finish if the pull replaces its source.
            let source = fs::read_to_string(root.join("tools/scripts/maintenance_log.py")).ok()?;
            // SAFETY: getppid has no arguments or memory effects.
            let parent = unsafe { libc::getppid() };
            let result = Self::observer(&source)
                .args(["begin", "--script", "warm-donor", "--repository"])
                .arg(root)
                .args(["--owner-pid", &std::process::id().to_string()])
                .args(["--parent-pid", &parent.to_string()])
                .output()
                .ok()?;
            if !result.status.success() {
                return None;
            }
            let state = String::from_utf8(result.stdout).ok()?;
            let state = state.trim_end_matches('\n');
            let (run_id, _) = state.split_once(':')?;
            if run_id.len() != 32
                || !run_id
                    .bytes()
                    .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
            {
                return None;
            }
            Some(Self {
                source,
                state: state.into(),
                run_id: run_id.into(),
            })
        }

        fn finish(self, code: i32) {
            let _ = Self::observer(&self.source)
                .env(RUN_ID, self.run_id)
                .args([
                    "finish",
                    "--state",
                    &self.state,
                    "--exit-code",
                    &code.to_string(),
                ])
                .stdout(Stdio::null())
                .status();
        }
    }

    struct Checkout {
        root: PathBuf,
        log: Option<MaintenanceLog>,
    }

    static FOREGROUND_INTERRUPTED: AtomicBool = AtomicBool::new(false);

    extern "C" fn note_interrupt(_: libc::c_int) {
        FOREGROUND_INTERRUPTED.store(true, Ordering::Relaxed);
    }

    fn foreground_status(command: &mut Command) -> io::Result<ExitStatus> {
        FOREGROUND_INTERRUPTED.store(false, Ordering::Relaxed);
        // A caught signal resets to its default in the exec'd child. The CLI
        // has a single foreground command and waits to see how it handled SIGINT.
        // SAFETY: the handler has the required ABI and only stores to an atomic.
        let previous = unsafe {
            libc::signal(
                libc::SIGINT,
                note_interrupt as *const () as libc::sighandler_t,
            )
        };
        if previous == libc::SIG_ERR {
            return Err(io::Error::last_os_error());
        }
        if previous == libc::SIG_IGN {
            // SAFETY: SIG_IGN is a valid disposition and must survive exec.
            unsafe { libc::signal(libc::SIGINT, previous) };
            return command.status();
        }

        let status = command.status();
        // SAFETY: signal returned this valid disposition for SIGINT.
        unsafe { libc::signal(libc::SIGINT, previous) };
        if FOREGROUND_INTERRUPTED.load(Ordering::Relaxed)
            && status
                .as_ref()
                .is_ok_and(|status| status.signal() == Some(libc::SIGINT))
        {
            // SAFETY: deliver SIGINT to this process with its restored disposition.
            unsafe { libc::raise(libc::SIGINT) };
        }
        status
    }

    fn status_code(status: io::Result<ExitStatus>, program: &str) -> i32 {
        match status {
            Ok(status) => status
                .code()
                .unwrap_or_else(|| 128 + status.signal().unwrap_or(1)),
            Err(error) => {
                eprintln!("{program}: {error}");
                match error.kind() {
                    io::ErrorKind::NotFound => 127,
                    _ => 126,
                }
            }
        }
    }

    fn shell_output(mut bytes: &[u8]) -> &[u8] {
        while let Some(content) = bytes.strip_suffix(b"\n") {
            bytes = content;
        }
        bytes
    }

    fn same_directory(left: &Metadata, right: &Metadata) -> bool {
        left.is_dir() && right.is_dir() && left.dev() == right.dev() && left.ino() == right.ino()
    }

    impl Checkout {
        fn command(&self, program: &str) -> Command {
            let mut command = Command::new(program);
            command.current_dir(&self.root).stdin(Stdio::inherit());
            if let Some(log) = &self.log {
                command.env(RUN_ID, &log.run_id);
            }
            command
        }

        fn git_directory(&self, argument: &str) -> Option<Metadata> {
            let result = self
                .command("git")
                .args(["rev-parse", argument])
                .stderr(Stdio::inherit())
                .output()
                .ok()?;
            let path = result.stdout.strip_suffix(b"\n")?;
            if !result.status.success() || path.is_empty() {
                return None;
            }
            fs::metadata(self.root.join(OsStr::from_bytes(path))).ok()
        }

        fn is_root(&self) -> bool {
            matches!(
                (fs::metadata(&self.root), self.git_directory("--show-toplevel")),
                (Ok(root), Some(top)) if same_directory(&root, &top)
            )
        }

        fn is_main(&self) -> bool {
            if !self.root.join(".git").is_file() {
                return true;
            }
            // Git uses a .git file both for linked worktrees and for a separate main Git dir.
            let git_dir = self.git_directory("--git-dir");
            let common_dir = self.git_directory("--git-common-dir");
            matches!((git_dir, common_dir), (Some(git), Some(common))
                if same_directory(&git, &common))
        }

        fn observe(&self, step: Step) -> Observation {
            match step {
                Step::Branch => Observation::Branch(
                    self.command("git")
                        .args(["symbolic-ref", "--quiet", "--short", "HEAD"])
                        .stderr(Stdio::null())
                        .output()
                        .is_ok_and(|result| {
                            result.status.success() && shell_output(&result.stdout) == b"dev"
                        }),
                ),
                Step::MainCheckout => Observation::MainCheckout(self.is_main()),
                Step::Status => {
                    match self
                        .command("git")
                        .args(["status", "--porcelain", "--untracked-files=normal"])
                        .stderr(Stdio::inherit())
                        .output()
                    {
                        Ok(result) => Observation::Status {
                            code: status_code(Ok(result.status), "git"),
                            clean: shell_output(&result.stdout).is_empty(),
                        },
                        Err(error) => Observation::Status {
                            code: status_code(Err(error), "git"),
                            clean: false,
                        },
                    }
                }
                Step::Pull => Observation::Pull(status_code(
                    foreground_status(self.command("git").args([
                        "pull",
                        "--ff-only",
                        "origin",
                        "dev",
                    ])),
                    "git",
                )),
                Step::Lean => Observation::Lean(status_code(
                    foreground_status(
                        self.command("make")
                            .arg("-C")
                            .arg(&self.root)
                            .args(["lean", "FULL_BUILD=1", "LEAN_TARGETS="])
                            .env("STRATALINT_WARM_DONOR", "1"),
                    ),
                    "make",
                )),
            }
        }
    }

    fn run(mut observe: impl FnMut(Step) -> Observation) -> Outcome {
        let mut step = Step::Branch;
        loop {
            match advance(observe(step)) {
                Next::Observe(next) => step = next,
                Next::Finish(outcome) => return outcome,
            }
        }
    }

    struct ReceiptOutput<'fd>(BorrowedFd<'fd>);

    impl Write for ReceiptOutput<'_> {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            // SAFETY: the descriptor and buffer are borrowed for the call.
            let written =
                unsafe { libc::write(self.0.as_raw_fd(), bytes.as_ptr().cast(), bytes.len()) };
            if written < 0 {
                Err(io::Error::last_os_error())
            } else {
                Ok(written as usize)
            }
        }

        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }

    fn report(outcome: Outcome, mut output: impl Write) -> i32 {
        let (status, phase, reason, code) = match outcome {
            Outcome::OtherBranch => ("skipped", "precondition", "\"branch is not dev\"", 0),
            Outcome::LinkedCheckout => (
                "skipped",
                "precondition",
                "\"worktree is not the main checkout\"",
                0,
            ),
            Outcome::StatusFailed(code) => {
                ("failed", "precondition", "\"git status failed\"", code)
            }
            Outcome::Dirty => ("skipped", "precondition", "\"worktree is not clean\"", 0),
            Outcome::PullFailed(code) => (
                "failed",
                "pull",
                "\"git pull --ff-only origin dev failed\"",
                code,
            ),
            Outcome::LeanFailed(code) => ("failed", "lean", "\"make lean failed\"", code),
            Outcome::Warmed => ("warmed", "complete", "null", 0),
        };
        let receipt = format!(
            "LEAN_DONOR_WARM {{\"status\":\"{status}\",\"phase\":\"{phase}\",\"reason\":{reason}}}\n"
        );
        if let Err(error) = output.write_all(receipt.as_bytes()) {
            let _ = writeln!(io::stderr().lock(), "trureturing-lean-warm-donor: {error}");
            if status == "warmed" {
                return 1;
            }
        }
        code
    }

    pub fn main() -> i32 {
        // SAFETY: restore the shell's native broken-pipe behavior for receipt writes.
        unsafe { libc::signal(libc::SIGPIPE, libc::SIG_DFL) };

        let args: Vec<OsString> = env::args_os().skip(1).collect();
        if args == ["--version"] {
            println!("trureturing-lean-warm-donor {}", env!("CARGO_PKG_VERSION"));
            return 0;
        }
        let [flag, repository] = args.as_slice() else {
            eprintln!("usage: trureturing-lean-warm-donor --repository ROOT");
            return 2;
        };
        if flag != "--repository" || repository.is_empty() {
            eprintln!("usage: trureturing-lean-warm-donor --repository ROOT");
            return 2;
        }
        if !full_build(
            env::var_os("FULL_BUILD")
                .unwrap_or_default()
                .as_encoded_bytes(),
        ) {
            eprintln!("{BUILD_REQUIRED}");
            return 2;
        }
        let root = match fs::canonicalize(repository) {
            Ok(root) if root.is_dir() => root,
            Ok(_) => {
                eprintln!("--repository must name a checkout directory");
                return 2;
            }
            Err(error) => {
                eprintln!("--repository: {error}");
                return 2;
            }
        };
        let mut checkout = Checkout { root, log: None };
        if !checkout.is_root() {
            eprintln!("--repository must name the root of a Git checkout");
            return 2;
        }
        checkout.log = MaintenanceLog::begin(&checkout.root);
        let outcome = run(|step| checkout.observe(step));
        // The standard stdout writer can hide EBADF. Report the actual result
        // of writing the receipt to the inherited descriptor.
        let stdout = io::stdout();
        let code = report(outcome, ReceiptOutput(stdout.as_fd()));
        if let Some(log) = checkout.log {
            log.finish(code);
        }
        code
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn read_only_receipt_descriptor_preserves_exit_status() {
            let manifest = Path::new(env!("CARGO_MANIFEST_DIR")).join("Cargo.toml");
            let file = fs::File::open(manifest).unwrap();
            let mut output = ReceiptOutput(file.as_fd());
            assert_eq!(
                output.write(b"receipt").unwrap_err().raw_os_error(),
                Some(libc::EBADF)
            );
            for (outcome, code) in [
                (Outcome::Warmed, 1),
                (Outcome::OtherBranch, 0),
                (Outcome::PullFailed(19), 19),
            ] {
                assert_eq!(report(outcome, ReceiptOutput(file.as_fd())), code);
            }
        }

        #[test]
        fn admission_and_phase_order() {
            for request in [b"".as_slice(), b"0", b"01", b"1\n", b" 1", b"true", b"\xff"] {
                assert!(!full_build(request));
            }
            assert!(full_build(b"1"));

            let admitted = || {
                [
                    (Step::Branch, Observation::Branch(true)),
                    (Step::MainCheckout, Observation::MainCheckout(true)),
                    (
                        Step::Status,
                        Observation::Status {
                            code: 0,
                            clean: true,
                        },
                    ),
                    (Step::Pull, Observation::Pull(0)),
                    (Step::Lean, Observation::Lean(0)),
                ]
            };
            let failures = [
                (
                    0,
                    Observation::Branch(false),
                    Outcome::OtherBranch,
                    0,
                    "skipped",
                    "precondition",
                    "\"branch is not dev\"",
                ),
                (
                    1,
                    Observation::MainCheckout(false),
                    Outcome::LinkedCheckout,
                    0,
                    "skipped",
                    "precondition",
                    "\"worktree is not the main checkout\"",
                ),
                (
                    2,
                    Observation::Status {
                        code: 41,
                        clean: true,
                    },
                    Outcome::StatusFailed(41),
                    41,
                    "failed",
                    "precondition",
                    "\"git status failed\"",
                ),
                (
                    2,
                    Observation::Status {
                        code: 0,
                        clean: false,
                    },
                    Outcome::Dirty,
                    0,
                    "skipped",
                    "precondition",
                    "\"worktree is not clean\"",
                ),
                (
                    3,
                    Observation::Pull(42),
                    Outcome::PullFailed(42),
                    42,
                    "failed",
                    "pull",
                    "\"git pull --ff-only origin dev failed\"",
                ),
                (
                    4,
                    Observation::Lean(143),
                    Outcome::LeanFailed(143),
                    143,
                    "failed",
                    "lean",
                    "\"make lean failed\"",
                ),
                (
                    4,
                    Observation::Lean(0),
                    Outcome::Warmed,
                    0,
                    "warmed",
                    "complete",
                    "null",
                ),
            ];
            for (last, observed, outcome, code, status, phase, reason) in failures {
                let mut observations = admitted();
                observations[last].1 = observed;
                let mut expected = observations.into_iter().take(last + 1);
                let actual = run(|step| {
                    let (expected_step, observation) =
                        expected.next().expect("unexpected child command");
                    assert_eq!(step, expected_step);
                    observation
                });
                assert!(expected.next().is_none());
                assert_eq!(actual, outcome);
                let mut receipt = Vec::new();
                assert_eq!(report(actual, &mut receipt), code);
                assert_eq!(String::from_utf8(receipt).unwrap(),
                    format!("LEAN_DONOR_WARM {{\"status\":\"{status}\",\"phase\":\"{phase}\",\"reason\":{reason}}}\n"));
            }
        }
    }
}

#[cfg(not(verus_keep_ghost))]
fn main() {
    std::process::exit(native::main());
}
