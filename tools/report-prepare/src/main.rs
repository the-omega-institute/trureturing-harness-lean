#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

mod aggregate;
mod compiler;
mod discovery;
#[path = "../../compiled-judge-runtime/src/inspector_directory.rs"]
mod inspector_directory;
#[path = "../../compiled-judge-runtime/src/inspector_material.rs"]
mod inspector_material;
#[path = "../../compiled-judge-runtime/src/inspector_rows.rs"]
mod inspector_rows;
mod inventory;
mod lake;
mod link;
mod materials;
mod policy;
#[cfg(verus_keep_ghost)]
#[path = "../tests/prepared.rs"]
mod prepared;
mod producer;
mod publication;
mod receipt;
mod report;
#[cfg(verus_keep_ghost)]
#[path = "../tests/report.rs"]
mod report_tests;
mod rows;
mod scope;
mod stage;
mod writer;
#[cfg(verus_keep_ghost)]
#[path = "../tests/writer.rs"]
mod writer_tests;

#[cfg(not(verus_keep_ghost))]
mod prepare {
    use crate::policy::{process_code, route, Route};
    use rustix::fs::{access, Access};
    use std::ffi::OsStr;
    use std::fs::File;
    use std::io::{self, BufRead, BufReader, Seek, Write};
    use std::os::unix::process::ExitStatusExt;
    use std::path::{Path, PathBuf};
    use std::process::{Command, ExitStatus};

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

    fn executable(path: &Path) -> bool {
        path.is_absolute() && path.is_file() && access(path, Access::EXEC_OK).is_ok()
    }

    pub fn run(root: &Path, targets: &OsStr) -> io::Result<i32> {
        const RUNTIME: &str = "TRURETURING_FROZEN_RUNTIME";
        const SELECTOR: &str = "STRATALINT_LEAN_SCOPE_SELECTOR";
        let runtime = std::env::var_os(RUNTIME).map(PathBuf::from);
        let selector = std::env::var_os(SELECTOR).map(PathBuf::from);
        let runtime_ok = runtime.as_deref().is_some_and(executable);
        let selector_ok = runtime_ok && selector.as_deref().is_some_and(executable);
        match route(runtime.is_some(), runtime_ok, selector_ok) {
            Route::Host => host(root, targets),
            Route::Reject => {
                let key = if runtime_ok { SELECTOR } else { RUNTIME };
                Err(io::Error::other(format!(
                    "expected an absolute executable for {key}"
                )))
            }
            Route::Frozen => {
                // B54 already owns installation. Do not reselect a runtime on
                // PATH or recurse into this public command under the writer.
                let mut cmd = Command::new(runtime.expect("selected runtime"));
                cmd.current_dir(root)
                    .arg("--host-root")
                    .arg(root)
                    .arg("build-report-scope")
                    .arg(targets)
                    .env(
                        "TRURETURING_REPORT_PREPARE",
                        std::env::current_exe()?.canonicalize()?,
                    )
                    .env_remove("STRATALINT_LEAN_PRODUCER_DLL");
                crate::writer::capture(&mut cmd, &mut tempfile::tempfile()?)
            }
        }
    }

    fn host(root: &Path, targets: &OsStr) -> io::Result<i32> {
        let producer =
            PathBuf::from(std::env::var_os("STRATALINT_LEAN_PRODUCER_DLL").unwrap_or_default());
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
        (Some("produce-scoped-report"), Some(roots), Some(batch), None)
            if valid(roots) && valid(batch) =>
        {
            producer::run(roots, std::path::Path::new(batch))
        }
        (Some("compile-scope-with-writer"), Some(flag), Some(roots), None)
            if flag == "--targets" && valid(roots) =>
        {
            writer::run(roots)
        }
        (Some("--targets"), Some(roots), None, None) if valid(roots) => std::env::current_dir()
            .and_then(|root| prepare::run(&root, roots))
            .map_err(Into::into),
        _ => {
            eprintln!("usage: trureturing-report-prepare --targets ROOTS | compile-scope-with-writer --targets ROOTS | produce-scoped-report ROOTS ABS_BATCH");
            std::process::exit(64);
        }
    };
    match result {
        Ok(code) => std::process::exit(code),
        Err(error) => {
            use std::io::Write;
            let label = if first.as_deref() == Some(std::ffi::OsStr::new("produce-scoped-report")) {
                "lean-report-scoped"
            } else {
                "lean-report build"
            };
            let _ = writeln!(std::io::stderr(), "{label}: {error}");
            std::process::exit(2);
        }
    }
}

#[cfg(verus_keep_ghost)]
#[path = "../tests/targets.rs"]
mod target_tests;

#[cfg(test)]
mod admission_tests {
    #[test]
    fn process_results_match_command_cases() {
        for status in 0..=255 {
            assert_eq!(super::policy::process_code(status), status);
            assert_eq!(
                super::policy::report_exit(status),
                if status <= 125 { status } else { 1 }
            );
        }
        for signal in 1..=127 {
            assert_eq!(super::policy::process_code(-signal), 128 + signal);
            assert_eq!(super::policy::report_exit(-signal), 1);
        }
    }
}
