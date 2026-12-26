#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

mod aggregate;
#[cfg(verus_keep_ghost)]
#[path = "../tests/aggregate.rs"]
mod aggregate_tests;
mod compiled;
#[cfg(verus_keep_ghost)]
#[path = "../tests/prepared/compiled.rs"]
mod compiled_cases;
mod compiler;
mod direct;
#[cfg(verus_keep_ghost)]
#[path = "../tests/prepared/direct.rs"]
mod direct_cases;
mod discovery;
#[cfg(verus_keep_ghost)]
#[path = "../tests/discovery.rs"]
mod discovery_cases;
mod facts;
#[cfg(verus_keep_ghost)]
#[path = "../tests/report/facts.rs"]
mod facts_cases;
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
mod module_inputs;
#[cfg(verus_keep_ghost)]
#[path = "../tests/report/module_inputs.rs"]
mod module_inputs_cases;
mod policy;
#[cfg(verus_keep_ghost)]
#[path = "../tests/prepared.rs"]
mod prepared;
mod producer;
mod projection;
#[cfg(verus_keep_ghost)]
#[path = "../tests/prepared/projection.rs"]
mod projection_cases;
mod publication;
mod receipt;
mod recovery;
#[cfg(verus_keep_ghost)]
#[path = "../tests/prepared/recovery.rs"]
mod recovery_cases;
mod report;
#[cfg(verus_keep_ghost)]
#[path = "../tests/report.rs"]
mod report_tests;
mod rows;
mod scope;
#[cfg(verus_keep_ghost)]
#[path = "../tests/scope_targets.rs"]
mod scope_targets;
mod stage;
mod writer;
#[cfg(verus_keep_ghost)]
#[path = "../tests/writer.rs"]
mod writer_tests;

#[cfg(not(verus_keep_ghost))]
mod prepare {
    use crate::policy::{needs_producer_build, process_code, route, Route};
    use rustix::fs::{access, Access};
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
        (Some("check-scoped-driver"), Some(roots), Some(batch), None)
            if valid(roots) && valid(batch) =>
        {
            producer::check_driver(roots, std::path::Path::new(batch))
        }
        (Some("produce-scoped-report"), Some(roots), Some(batch), None)
            if valid(roots) && valid(batch) =>
        {
            producer::run(roots, std::path::Path::new(batch))
        }
        (Some("publish-scoped-report"), Some(roots), Some(dir), Some(work))
            if valid(roots) && valid(dir) && valid(&work) && args.len() == 1 =>
        {
            let batch = args.next().unwrap();
            if !valid(&batch) {
                std::process::exit(64);
            }
            publication::run(
                roots,
                std::path::Path::new(dir),
                std::path::Path::new(&work),
                std::path::Path::new(&batch),
            )
        }
        (Some("stage-scoped-report"), Some(roots), Some(dir), Some(work))
            if valid(roots) && valid(dir) && valid(&work) && args.next().is_none() =>
        {
            stage::run(
                roots,
                std::path::Path::new(dir),
                std::path::Path::new(&work),
            )
        }
        (Some("protected-facts"), Some(roots), Some(dir), None)
            if roots != "--prepare-inputs" && valid(roots) && valid(dir) =>
        {
            facts::run(roots, std::path::Path::new(dir), false)
        }
        (Some("protected-facts"), Some(flag), Some(roots), Some(dir))
            if flag == "--prepare-inputs"
                && valid(roots)
                && valid(&dir)
                && args.next().is_none() =>
        {
            facts::run(roots, std::path::Path::new(&dir), true)
        }
        (Some("build-scoped-reports"), Some(roots), Some(dir), Some(work))
            if valid(roots) && valid(dir) && valid(&work) && args.next().is_none() =>
        {
            report::run(
                roots,
                std::path::Path::new(dir),
                std::path::Path::new(&work),
            )
        }
        (Some("aggregate-scoped-reports"), Some(work), Some(output), None)
            if valid(work) && valid(output) =>
        {
            aggregate::run(std::path::Path::new(work), std::path::Path::new(output))
        }
        (Some("discover-report-scope"), Some(flag), Some(roots), Some(dir))
            if (flag == "--prebuilt" || flag == "--direct-inputs")
                && valid(roots)
                && valid(&dir)
                && args.next().is_none() =>
        {
            compiled::run(roots, std::path::Path::new(&dir), flag == "--direct-inputs")
        }
        (Some("discover-report-scope"), Some(roots), Some(dir), None)
            if roots != "--prebuilt"
                && roots != "--direct-inputs"
                && valid(roots)
                && valid(dir) =>
        {
            discovery::run(roots, std::path::Path::new(dir))
        }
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
            eprintln!("usage: trureturing-report-prepare (--targets | --scope-targets) ROOTS | record-prepared | compile-scope-with-writer --targets ROOTS | discover-report-scope [--prebuilt | --direct-inputs] ROOTS ABS_PRIVATE_DIR | protected-facts [--prepare-inputs] ROOTS ABS_DISCOVERY | build-scoped-reports ROOTS ABS_DISCOVERY ABS_WORK | aggregate-scoped-reports ABS_WORK ABS_PRIVATE_ZIP | stage-scoped-report ROOTS ABS_DISCOVERY ABS_WORK | publish-scoped-report ROOTS ABS_DISCOVERY ABS_WORK ABS_BATCH | produce-scoped-report ROOTS ABS_BATCH | check-scoped-driver ROOTS ABS_BATCH");
            std::process::exit(64);
        }
    };
    match result {
        Ok(code) => std::process::exit(code),
        Err(error) => {
            use std::io::Write;
            let label = if matches!(
                first.as_deref().and_then(std::ffi::OsStr::to_str),
                Some(
                    "discover-report-scope"
                        | "protected-facts"
                        | "build-scoped-reports"
                        | "aggregate-scoped-reports"
                        | "stage-scoped-report"
                        | "publish-scoped-report"
                        | "check-scoped-driver"
                        | "produce-scoped-report"
                )
            ) {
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
