#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

mod compiler;
mod inventory;
mod lake;
mod link;
mod policy;
#[cfg(verus_keep_ghost)]
#[path = "../tests/prepared.rs"]
mod prepared;
mod receipt;
mod scope;
#[cfg(verus_keep_ghost)]
#[path = "../tests/scope_targets.rs"]
mod scope_targets;
mod writer;
#[cfg(verus_keep_ghost)]
#[path = "../tests/writer.rs"]
mod writer_tests;

#[cfg(not(verus_keep_ghost))]
mod prepare {
    use crate::policy::{needs_producer_build, process_code};
    use std::ffi::OsStr;
    use std::fs::File;
    use std::io::{self, BufRead, BufReader, Seek, Write};
    use std::os::unix::process::ExitStatusExt;
    use std::path::{Path, PathBuf};
    use std::process::{Command, ExitStatus};

    const PROJECT: &str = "tools/StrataLint.Lean/StrataLint.Lean.csproj";
    const DLL: &str = "tools/StrataLint.Lean/bin/Release/net10.0/StrataLint.Lean.dll";

    pub(super) fn code(status: ExitStatus) -> i32 {
        let wait_result = status
            .code()
            .unwrap_or_else(|| -status.signal().unwrap_or(1));
        process_code(wait_result)
    }

    fn show_log(file: &mut File) -> io::Result<()> {
        file.rewind()?;
        let mut reader = BufReader::new(file);
        let mut stderr = io::stderr().lock();
        let mut line = String::new();
        while reader.read_line(&mut line)? != 0 {
            if line.contains('\r') {
                stderr.write_all(line.replace("\r\n", "\n").replace('\r', "\n").as_bytes())?;
            } else {
                stderr.write_all(line.as_bytes())?;
            }
            line.clear();
        }
        Ok(())
    }

    pub fn run(root: &Path, targets: &OsStr) -> io::Result<i32> {
        let configured = std::env::var_os("STRATALINT_LEAN_PRODUCER_DLL").unwrap_or_default();
        let producer = if needs_producer_build(configured.as_encoded_bytes()) {
            let status = Command::new("dotnet")
                .current_dir(root)
                .args(["build", PROJECT, "-c", "Release", "--nologo"])
                .status()?;
            if !status.success() {
                return Ok(code(status));
            }
            root.join(DLL)
        } else {
            PathBuf::from(configured)
        };
        if !producer.is_absolute() || !producer.is_file() {
            return Err(io::Error::other(format!(
                "missing prebuilt Lean producer DLL: {}",
                producer.display()
            )));
        }

        // The cache owner holds its existing lock across discovery and compilation.
        // Keep arbitrarily large stdout and stderr off the heap on the success path.
        let mut stdout = tempfile::tempfile()?;
        let mut stderr = tempfile::tempfile()?;
        let status = Command::new("bash")
            .current_dir(root)
            .args([
                "tools/scripts/worktree/lean-cache-run.sh",
                "--build-report-scope",
            ])
            .arg(targets)
            .env("STRATALINT_LEAN_PRODUCER_DLL", producer)
            .stdout(stdout.try_clone()?)
            .stderr(stderr.try_clone()?)
            .status()?;
        if !status.success() {
            show_log(&mut stdout)?;
            show_log(&mut stderr)?;
        }
        Ok(code(status))
    }
}

#[cfg(not(verus_keep_ghost))]
fn main() {
    let mut args = std::env::args_os().skip(1);
    let first = args.next();
    let second = args.next();
    let third = args.next();
    let valid = |s: &std::ffi::OsStr| !s.is_empty();
    let result: receipt::Result<i32> = match (
        first.as_deref().and_then(std::ffi::OsStr::to_str),
        second.as_deref(),
        third.as_deref(),
        args.next(),
    ) {
        (Some("record-prepared"), None, None, None) => {
            receipt::record(&[], Default::default()).map(|()| 0)
        }
        (Some("compile-scope-with-writer"), Some(flag), Some(roots), None)
            if flag == "--targets" && valid(roots) =>
        {
            writer::run(roots)
        }
        (Some(flag @ ("--targets" | "--scope-targets")), Some(roots), None, None)
            if valid(roots) =>
        {
            std::env::current_dir()
                .and_then(|root| {
                    if flag == "--scope-targets" {
                        scope::run(&root, roots)
                    } else {
                        prepare::run(&root, roots)
                    }
                })
                .map_err(Into::into)
        }
        _ => {
            eprintln!("usage: trureturing-report-prepare (--targets | --scope-targets) ROOTS | record-prepared | compile-scope-with-writer --targets ROOTS");
            std::process::exit(64);
        }
    };
    match result {
        Ok(code) => std::process::exit(code),
        Err(error) => {
            eprintln!("lean-report build: {error}");
            std::process::exit(2);
        }
    }
}

#[cfg(any(test, verus_keep_ghost))]
#[cfg_attr(verus_keep_ghost, verifier::external)]
fn command_cases() -> &'static str {
    include_str!("../../../tests/report_prepare.py")
}

#[cfg(test)]
mod admission_tests {
    #[test]
    fn process_results_match_command_cases() {
        let cases = super::command_cases()
            .lines()
            .find_map(|line| line.strip_prefix("PROCESS_CASES = \""))
            .expect("missing CLI exit cases")
            .strip_suffix('"')
            .unwrap();
        for case in cases.split_ascii_whitespace() {
            let (observed, expected) = case.split_once(':').unwrap();
            assert_eq!(
                super::policy::process_code(observed.parse().unwrap()),
                expected.parse::<i32>().unwrap()
            );
        }
    }
}
