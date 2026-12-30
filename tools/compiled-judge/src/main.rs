#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#[path = "../../compiled-judge-runtime/src/byte_match.rs"]
mod byte_match;
mod policy;

#[cfg(verus_keep_ghost)]
#[path = "../tests/driver.rs"]
mod driver_tests;

#[cfg(not(verus_keep_ghost))]
const TARGETS: [&str; 4] = [
    "regInspector/LeanInformationAuditRegTests",
    "regInspector/compiledJudgeTests",
    "leanInspector/reportInspector",
    "leanInspector/inputDiscovery",
];

#[cfg(not(verus_keep_ghost))]
mod driver {
    use crate::policy::{self, advance, Entry, Stage, Transition};
    use std::io;
    use std::os::unix::process::ExitStatusExt;
    use std::path::{Path, PathBuf};
    use std::process::Command;
    use std::{env, fs};

    use super::TARGETS;
    const CAPACITY_ARGS: [&str; 5] = ["-B", "-m", "unittest", "test_typed_capacity", "-v"];
    const USAGE: &str = "Usage: trureturing-compiled-judge --host-root ROOT\n       trureturing-compiled-judge --help | --version";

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

    fn caller_pwd() -> io::Result<PathBuf> {
        let physical = env::current_dir()?;
        if let Some(logical) = env::var_os("PWD").map(PathBuf::from) {
            if logical.is_absolute() && fs::canonicalize(&logical).ok().as_ref() == Some(&physical)
            {
                return Ok(logical);
            }
        }
        Ok(physical)
    }

    fn in_directory(command: &mut Command, directory: &Path, previous: &Path) -> u8 {
        // Change directory before resolving the executable, including relative PATH entries.
        if let Err(error) = env::set_current_dir(directory) {
            diagnostic(&format!("cd {}", directory.display()), error);
            return 1;
        }
        status(command.env("PWD", directory).env("OLDPWD", previous))
    }

    fn run_stage(stage: &Stage, root: &Path, caller: &Path, charge_capacity: bool) -> u8 {
        match stage {
            Stage::Build => status(
                Command::new("make")
                    .arg("-C")
                    .arg(root)
                    .arg("lean")
                    .arg(format!("LEAN_TARGETS={}", TARGETS.join(" "))),
            ),
            Stage::CompiledJudge => in_directory(
                Command::new("bash").args([
                    "tools/scripts/worktree/lean-cache-run.sh",
                    "lake",
                    "-d",
                    "tools/lean-inspector-reg",
                    "env",
                    ".lake/build/lean-inspector/reg/bin/compiledJudgeTests",
                ]),
                root,
                caller,
            ),
            Stage::TypedCapacity => {
                let mut command = Command::new("python3");
                if charge_capacity {
                    command
                        .arg(root.join("tools/scripts/workflow/ci_compute.py"))
                        .args(["run", "--", "python3"]);
                }
                in_directory(
                    command.args(CAPACITY_ARGS),
                    &root.join("tools/lean-inspector/tests"),
                    root,
                )
            }
        }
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
        let caller = match caller_pwd() {
            Ok(caller) => caller,
            Err(error) => {
                diagnostic("resolve caller directory", error);
                return 1;
            }
        };
        let charge_capacity = policy::charge_capacity(
            env::var_os("STRATALINT_CI_COMPUTE_BUDGET")
                .unwrap_or_default()
                .as_encoded_bytes(),
            env::var_os("STRATALINT_CI_COMPUTE_ACTIVE")
                .unwrap_or_default()
                .as_encoded_bytes(),
        );
        let mut stage = Stage::Build;
        loop {
            let status = run_stage(&stage, &root, &caller, charge_capacity);
            match advance(stage, status) {
                Transition::Run(next) => stage = next,
                Transition::Failed(status) => return status,
                Transition::Complete => return 0,
            }
        }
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
