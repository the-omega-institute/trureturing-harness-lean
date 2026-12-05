#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
mod policy;

#[cfg(not(verus_keep_ghost))]
const TARGETS: [&str; 4] = [
    "regInspector/LeanInformationAuditRegTests",
    "regInspector/compiledJudgeTests",
    "leanInspector/reportInspector",
    "leanInspector/inputDiscovery",
];

#[cfg(not(verus_keep_ghost))]
mod driver {
    use crate::policy::{advance, Stage, Transition};
    use std::ffi::OsString;
    use std::io::{self, Write};
    use std::os::unix::process::ExitStatusExt;
    use std::path::{Path, PathBuf};
    use std::process::Command;
    use std::{env, fs};

    use super::TARGETS;
    const CAPACITY_ARGS: [&str; 5] = ["-B", "-m", "unittest", "test_typed_capacity", "-v"];
    const USAGE: &str = "Usage: trureturing-compiled-judge --host-root ROOT [--print-lean-targets]\n       trureturing-compiled-judge --print-lean-targets\n       trureturing-compiled-judge --help | --version";

    enum Options {
        Run(PathBuf),
        PrintTargets,
        Help,
        Version,
    }

    fn options(args: &[OsString]) -> Option<Options> {
        match args {
            [flag] if flag == "--help" => Some(Options::Help),
            [flag] if flag == "--version" => Some(Options::Version),
            [flag] if flag == "--print-lean-targets" => Some(Options::PrintTargets),
            [flag, root] if flag == "--host-root" && valid_root_arg(root) => {
                Some(Options::Run(PathBuf::from(root)))
            }
            [flag, root, print]
                if flag == "--host-root"
                    && valid_root_arg(root)
                    && print == "--print-lean-targets" =>
            {
                Some(Options::PrintTargets)
            }
            [print, flag, root]
                if print == "--print-lean-targets"
                    && flag == "--host-root"
                    && valid_root_arg(root) =>
            {
                Some(Options::PrintTargets)
            }
            _ => None,
        }
    }

    fn valid_root_arg(root: &OsString) -> bool {
        !root.is_empty() && !root.as_encoded_bytes().starts_with(b"--")
    }

    fn diagnostic(subject: &str, error: io::Error) {
        eprintln!("trureturing-compiled-judge: {subject}: {error}");
    }

    fn status(command: &mut Command) -> u8 {
        match command.status() {
            Ok(status) => status
                .code()
                .unwrap_or_else(|| status.signal().map_or(1, |signal| 128 + signal))
                as u8,
            Err(error) => {
                let code = if error.kind() == io::ErrorKind::NotFound {
                    127
                } else {
                    126
                };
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
        let charge_capacity = !env::var_os("STRATALINT_CI_COMPUTE_BUDGET")
            .unwrap_or_default()
            .is_empty()
            && env::var_os("STRATALINT_CI_COMPUTE_ACTIVE").as_deref() != Some("1".as_ref());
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
        match options(&args) {
            Some(Options::Run(root)) => return run(root),
            Some(Options::PrintTargets) => {
                if let Err(error) = writeln!(io::stdout().lock(), "{}", TARGETS.join("\n")) {
                    if error.kind() == io::ErrorKind::BrokenPipe {
                        return 141;
                    }
                    diagnostic("print Lean targets", error);
                    return 1;
                }
            }
            Some(Options::Help) => println!("{USAGE}"),
            Some(Options::Version) => {
                println!("trureturing-compiled-judge {}", env!("CARGO_PKG_VERSION"))
            }
            None => {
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

// The command fixture and Rust suite exercise the same four host targets.
#[cfg(any(test, verus_keep_ghost))]
#[cfg_attr(verus_keep_ghost, verifier::external)]
fn command_suite() -> &'static str {
    include_str!("../../../tests/compiled_judge.py")
}

#[cfg(test)]
mod tests {
    #[test]
    fn target_listing_matches_the_independent_command_fixture() {
        use std::io::Write;
        use std::process::{Command, Stdio};

        let mut child = Command::new("python3")
            .args(["-I", "-B", "-c", "import sys; ns={'__name__': 'fixture'}; exec(sys.stdin.read(), ns); print(*ns['TARGETS'], sep='\\n')"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        child
            .stdin
            .take()
            .unwrap()
            .write_all(super::command_suite().as_bytes())
            .unwrap();
        let result = child.wait_with_output().unwrap();
        assert!(result.status.success());
        assert_eq!(
            String::from_utf8(result.stdout).unwrap(),
            super::TARGETS.join("\n") + "\n"
        );
    }
}
