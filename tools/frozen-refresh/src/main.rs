#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

mod policy;
#[cfg(not(verus_keep_ghost))]
mod refresh {
    use crate::policy::{batch_size, module_segment, requires_host_report};
    use std::env;
    use std::fs;
    use std::io;
    use std::os::unix::process::ExitStatusExt;
    use std::path::Path;
    use std::process::Command;

    const STATE: &str = "Golden/Frozen/state";
    const CLI: &str = "tools/StrataLint.Cli/bin/Release/net10.0/StrataLint.dll";
    const PRODUCER: &str = "tools/StrataLint.Lean/bin/Release/net10.0/StrataLint.Lean.dll";

    fn invalid(entry: &Path) -> io::Error {
        io::Error::other(format!(
            "FROZEN_REFRESH_INVALID state path {}",
            entry.display()
        ))
    }

    fn collect(directory: &Path, selected: &mut Vec<String>) -> io::Result<()> {
        for child in fs::read_dir(directory)? {
            let child = child?;
            let path = child.path();
            let kind = child.file_type()?;
            if kind.is_dir() {
                collect(&path, selected)?;
                continue;
            }
            if !kind.is_file() {
                return Err(invalid(&path));
            }
            let record = path
                .strip_prefix(STATE)
                .expect("walking below the state root");
            let name = record
                .to_str()
                .and_then(|s| s.strip_suffix(".lean.json"))
                .filter(|s| s.split('/').all(|part| module_segment(part.as_bytes())))
                .ok_or_else(|| invalid(&path))?;
            let source = format!("{name}.lean");
            if !Path::new(&source).is_file() {
                return Err(io::Error::other(format!(
                    "FROZEN_REFRESH_INVALID missing source {source}"
                )));
            }
            selected.push(source);
        }
        Ok(())
    }

    fn execute(cmd: &mut Command) -> io::Result<()> {
        let status = cmd.status()?;
        if status.success() {
            return Ok(());
        }
        let code = status
            .code()
            .unwrap_or_else(|| -status.signal().unwrap_or(1));
        Err(io::Error::other(format!(
            "FROZEN_REFRESH_FAILED exit={code}"
        )))
    }

    fn produce_report(targets: &str, report: &Path, producer: &std::ffi::OsStr) -> io::Result<()> {
        let selection = env::var_os("STRATALINT_REPORT_FACT_SELECTION").unwrap_or_default();
        let configured_driver = env::var_os("STRATALINT_SCOPED_REPORT_DRIVER").is_some();
        if requires_host_report(selection.as_encoded_bytes(), configured_driver) {
            return execute(
                Command::new("bash")
                    .args([
                        "tools/scripts/report/lean-report-scoped.sh",
                        "--targets",
                        targets,
                        "--output",
                    ])
                    .arg(report)
                    .env("STRATALINT_LEAN_PRODUCER_DLL", producer),
            );
        }
        let mut command = Command::new("mise");
        command
            .args([
                "exec",
                "http:trureturing-lean-report",
                "--",
                "tools/scripts/report/report-supervisor.sh",
                "--role",
                "lean-producer",
                "--lean-slot",
                "--",
                "trureturing-lean-report",
                "produce",
                "--repository",
            ])
            .arg(env::current_dir()?)
            .args(["--targets", targets, "--report"])
            .arg(report);
        if let Some(logs) = env::var_os("STRATALINT_LEAN_REPORT_LOG_DIR").filter(|p| !p.is_empty())
        {
            command.arg("--log-dir").arg(logs);
        }
        execute(command.env("STRATALINT_LEAN_PRODUCER_DLL", producer))
    }

    pub fn run() -> io::Result<()> {
        let mut paths = Vec::new();
        let state = Path::new(STATE);
        match state.symlink_metadata() {
            Ok(info) if info.is_dir() => collect(state, &mut paths)?,
            Ok(_) => {
                return Err(io::Error::other(format!(
                    "FROZEN_REFRESH_INVALID state root {STATE}"
                )))
            }
            Err(error) if error.kind() == io::ErrorKind::NotFound => (),
            Err(error) => return Err(error),
        }
        paths.sort();
        if !paths.is_empty() {
            execute(Command::new("dotnet").args([
                "build",
                "tools/StrataLint.Cli/StrataLint.Cli.csproj",
                "-c",
                "Release",
                "--nologo",
            ]))?;
            let producer = env::var_os("STRATALINT_LEAN_PRODUCER_DLL")
                .unwrap_or(env::current_dir()?.join(PRODUCER).into_os_string());
            let temporary = tempfile::Builder::new()
                .prefix("frozen-refresh-")
                .tempdir()?;
            let report = temporary.path().join("report.json");
            let mut start = 0;
            while start < paths.len() {
                let end = start + batch_size(paths.len() - start);
                let batch = &paths[start..end];
                let targets = batch
                    .iter()
                    .map(|path| {
                        path.strip_suffix(".lean")
                            .expect("validated Lean source")
                            .replace('/', ".")
                    })
                    .collect::<Vec<_>>()
                    .join(" ");
                println!(
                    "FROZEN_REFRESH_BATCH selectors={}-{end}/{}",
                    start + 1,
                    paths.len()
                );
                execute(
                    Command::new("python3")
                        .args([
                            "-B",
                            "tools/lean-inspector/build_inputs.py",
                            "prepare",
                            "--targets",
                            &targets,
                        ])
                        .env("STRATALINT_LEAN_PRODUCER_DLL", &producer),
                )?;
                produce_report(&targets, &report, &producer)?;
                let mut align = Command::new("dotnet");
                align
                    .args([
                        CLI,
                        "ledger-align",
                        "--refresh-annotations",
                        "--candidate-lean-report",
                    ])
                    .arg(&report)
                    .env("STRATALINT_LEAN_PRODUCER_DLL", &producer);
                for source in batch {
                    align.args(["--selector", source]);
                }
                execute(&mut align)?;
                start = end;
            }
        }
        println!("FROZEN_REFRESH_OK selectors={}", paths.len());
        Ok(())
    }
}

#[cfg(not(verus_keep_ghost))]
fn main() -> std::process::ExitCode {
    if std::env::args_os().len() != 1
        || !std::path::Path::new("lakefile.toml").is_file()
        || !std::path::Path::new("lean-toolchain").is_file()
    {
        eprintln!("usage: trureturing-frozen-refresh (from the consumer root)");
        return std::process::ExitCode::from(2);
    }
    match refresh::run() {
        Ok(()) => std::process::ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("{error}");
            std::process::ExitCode::FAILURE
        }
    }
}

#[cfg(any(test, verus_keep_ghost))]
#[cfg_attr(verus_keep_ghost, verifier::external)]
fn command_cases() -> &'static str {
    include_str!("../../../tests/frozen_refresh.py")
}

#[cfg(test)]
mod admission_tests {
    #[test]
    fn module_names_match_command_cases() {
        for (prefix, expected) in [("VALID_SEGMENTS", true), ("INVALID_SEGMENTS", false)] {
            let inputs = super::command_cases()
                .lines()
                .find_map(|line| line.strip_prefix(&format!("{prefix} = \"")))
                .unwrap()
                .strip_suffix('"')
                .unwrap();
            for name in inputs.split_whitespace() {
                assert_eq!(
                    super::policy::module_segment(name.as_bytes()),
                    expected,
                    "{name}"
                );
            }
        }
    }
}
