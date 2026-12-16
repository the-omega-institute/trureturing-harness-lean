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

    fn prepare(targets: &str, producer: &std::ffi::OsStr) -> io::Result<()> {
        let mut command = if Path::new("Meta/report-prepare/mise.toml").is_file() {
            let mut mise = Command::new("mise");
            mise.args([
                "-C",
                "Meta/report-prepare",
                "exec",
                "http:trureturing-report-prepare",
                "--",
                "/usr/bin/env",
                "-C",
            ])
            .arg(env::current_dir()?)
            .arg("trureturing-report-prepare")
            .env("MISE_ACTIVATE_AGGRESSIVE", "1");
            mise
        } else {
            let mut python = Command::new("python3");
            python.args(["-B", "tools/lean-inspector/build_inputs.py", "prepare"]);
            python
        };
        execute(
            command
                .args(["--targets", targets])
                .env("STRATALINT_LEAN_PRODUCER_DLL", producer),
        )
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
        let repository = env::current_dir()?;
        let mut command = Command::new("mise");
        let mut reporter = std::path::PathBuf::from("trureturing-lean-report");
        if cfg!(feature = "packaged-runtime") {
            let profile = repository.join("Meta/frozen-membership");
            let inspector = pin(
                &profile,
                "trureturing-lean-report",
                "missing frozen report inspector version",
            )?;
            // A nested slot profile may put another package's inspector on PATH.
            let selected = Command::new("mise")
                .args(["--quiet", "-C"])
                .arg(&profile)
                .arg("exec")
                .arg(&inspector)
                .args(["--", "mise", "--quiet", "which", "--tool"])
                .arg(&inspector)
                .arg("trureturing-lean-report")
                .output()?;
            reporter = std::str::from_utf8(&selected.stdout)
                .map_err(io::Error::other)?
                .trim()
                .into();
            if !selected.status.success() || !reporter.is_absolute() || !reporter.is_file() {
                return Err(io::Error::other(
                    "cannot resolve pinned frozen report inspector",
                ));
            }
            command
                .env("MISE_ACTIVATE_AGGRESSIVE", "1")
                .arg("-C")
                .arg(&profile)
                .arg("exec")
                .arg(inspector)
                .args(["--", "/usr/bin/env", "-C"])
                .arg(&repository);
        } else {
            command.args(["exec", "http:trureturing-lean-report", "--"]);
        }
        if Path::new("Meta/lean-report-slot/mise.toml").is_file() {
            command
                .args([
                    "mise",
                    "-C",
                    "Meta/lean-report-slot",
                    "exec",
                    "http:trureturing-lean-slot",
                    "--",
                    "/usr/bin/env",
                    "-C",
                ])
                .arg(&repository)
                .args(["trureturing-lean-slot", "run"]);
        }
        command
            .args([
                "tools/scripts/report/report-supervisor.sh",
                "--role",
                "lean-producer",
                "--lean-slot",
                "--",
            ])
            .arg(reporter)
            .args(["produce", "--repository"])
            .arg(repository)
            .args(["--targets", targets, "--report"])
            .arg(report);
        if let Some(logs) = env::var_os("STRATALINT_LEAN_REPORT_LOG_DIR").filter(|p| !p.is_empty())
        {
            command.arg("--log-dir").arg(logs);
        }
        execute(command.env("STRATALINT_LEAN_PRODUCER_DLL", producer))
    }

    fn pin(profile: &Path, tool: &str, missing: &str) -> io::Result<String> {
        let result = Command::new("mise")
            .args(["--quiet", "config", "get", "--file"])
            .arg(profile.join("mise.toml"))
            .arg(format!(r#"tools."http:{tool}".version"#))
            .output()?;
        let version = std::str::from_utf8(&result.stdout)
            .map_err(io::Error::other)?
            .trim();
        if !result.status.success() || version.is_empty() {
            return Err(io::Error::other(missing.to_owned()));
        }
        Ok(format!("http:{tool}@{version}"))
    }

    /// The ledger reads the response only after the cache guard and every module succeed.
    pub fn measure(request: &Path, output: &Path) -> io::Result<std::process::ExitCode> {
        use serde_json::Value;
        use std::io::Write;

        let request = fs::canonicalize(request)?;
        let output = std::path::absolute(output)?;
        let directory = tempfile::Builder::new()
            .prefix(".frozen-dependencies.")
            .tempdir_in(
                output
                    .parent()
                    .ok_or_else(|| io::Error::other("missing output directory"))?,
            )?;
        let measured = directory.path().join("response.json");
        let root = env::current_dir()?;
        let profile = root.join("Meta/frozen-membership");
        let reader = pin(
            &profile,
            "trureturing-compiled-judge-runtime",
            "missing frozen measurement reader version",
        )?;
        let status = Command::new("mise")
            .env("MISE_ACTIVATE_AGGRESSIVE", "1")
            .arg("-C")
            .arg(profile)
            .arg("exec")
            .arg(reader)
            .args(["--", "trureturing-compiled-judge-runtime", "--host-root"])
            .arg(root)
            .arg("read-frozen-dependencies")
            .arg(request)
            .arg(&measured)
            .status()?;
        if !status.success() {
            return Ok(std::process::ExitCode::from(
                status
                    .code()
                    .unwrap_or_else(|| 128 + status.signal().unwrap_or(1)) as u8,
            ));
        }
        let mut modules: Vec<serde_json::Map<String, Value>> =
            serde_json::from_reader(fs::File::open(&measured)?)?;
        let portable = ["src/D5Checks/portable.py", "src/OmegaChecks/portable.py"]
            .iter()
            .any(|file| Path::new(file).is_file());
        for module in &mut modules {
            let has_boolean = module.get("strictEligible").is_some_and(Value::is_boolean);
            if !crate::policy::accepts_measurement(portable, has_boolean) {
                return Err(io::Error::other(
                    "current portable source requires a paired measurement response",
                ));
            }
            module.entry("strictEligible").or_insert(Value::Bool(false));
        }
        {
            let mut response = io::BufWriter::new(fs::File::create(&measured)?);
            // Preserve the ASCII JSON used by the previous measurement bridge.
            for c in serde_json::to_string(&modules)?.chars() {
                if c <= '~' {
                    response.write_all(&[c as u8])?;
                } else {
                    for unit in c.encode_utf16(&mut [0; 2]) {
                        write!(response, "\\u{unit:04x}")?;
                    }
                }
            }
            response.write_all(b"\n")?;
            response.flush()?;
        }
        fs::rename(measured, output)?;
        Ok(std::process::ExitCode::SUCCESS)
    }

    pub fn membership(module: &std::ffi::OsStr) -> io::Result<std::process::ExitCode> {
        use std::io::Write;
        let reader = env::current_exe()?
            .with_file_name("libexec")
            .join("trureturing-lean-deposit");
        let output = Command::new(reader)
            .arg("membership")
            .arg(module)
            .output()?;
        let status = output.status.code().unwrap_or(-1);
        let has_output = !output.stdout.is_empty() || !output.stderr.is_empty();
        let code = crate::policy::membership_status(status, has_output);
        if code == 2 {
            let mut errors = io::stderr().lock();
            errors.write_all(&output.stdout)?;
            errors.write_all(&output.stderr)?;
            if !has_output {
                writeln!(
                    errors,
                    "LEDGER_FROZEN_INVALID ledger exited with {}",
                    output.status
                )?;
            }
        }
        Ok(std::process::ExitCode::from(code))
    }

    pub fn run(packaged: bool) -> io::Result<()> {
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
        if crate::policy::needs_host_build(paths.len(), packaged) {
            execute(Command::new("dotnet").args([
                "build",
                "tools/StrataLint.Cli/StrataLint.Cli.csproj",
                "-c",
                "Release",
                "--nologo",
            ]))?;
        }
        if !paths.is_empty() {
            let root = env::current_dir()?;
            let profile = root.join("Meta/research-deposit-ledger");
            let (writer, default_producer) = if packaged {
                let writer = pin(
                    &profile,
                    "trureturing-lean-deposit",
                    "missing frozen annotation writer version",
                )?;
                (
                    Some(writer),
                    env::current_exe()?
                        .with_file_name("managed")
                        .join("StrataLint.Lean.dll"),
                )
            } else {
                (None, root.join(PRODUCER))
            };
            let producer = env::var_os("STRATALINT_LEAN_PRODUCER_DLL")
                .unwrap_or_else(|| default_producer.into_os_string());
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
                prepare(&targets, &producer)?;
                produce_report(&targets, &report, &producer)?;
                let mut align = if let Some(writer) = &writer {
                    let mut mise = Command::new("mise");
                    mise.env("MISE_ACTIVATE_AGGRESSIVE", "1")
                        .arg("-C")
                        .arg(&profile)
                        .arg("exec")
                        .arg(writer)
                        .args(["--", "/usr/bin/env", "-C"])
                        .arg(&root)
                        .arg("trureturing-lean-deposit");
                    mise
                } else {
                    let mut dotnet = Command::new("dotnet");
                    dotnet
                        .arg(CLI)
                        .env("STRATALINT_LEAN_PRODUCER_DLL", &producer);
                    dotnet
                };
                align
                    .args([
                        "ledger-align",
                        "--refresh-annotations",
                        "--candidate-lean-report",
                    ])
                    .arg(&report)
                    .env("STRATALINT_FROZEN_REFRESH_MEASURER", env::current_exe()?);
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
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    if let [command, module] = args.as_slice() {
        if command == "membership" {
            return refresh::membership(module).unwrap_or_else(|error| {
                eprintln!("LEDGER_FROZEN_INVALID {error}");
                std::process::ExitCode::from(2)
            });
        }
    }
    if let [command, request, output] = args.as_slice() {
        if command == "measure-dependencies" {
            return refresh::measure(request.as_ref(), output.as_ref()).unwrap_or_else(|error| {
                eprintln!("{error}");
                std::process::ExitCode::FAILURE
            });
        }
    }
    if !args.is_empty()
        || !std::path::Path::new("lakefile.toml").is_file()
        || !std::path::Path::new("lean-toolchain").is_file()
    {
        eprintln!("usage: trureturing-frozen-refresh [membership MODULE.lean | measure-dependencies REQUEST.json RESPONSE.json] (from the consumer root)");
        return std::process::ExitCode::from(2);
    }
    match refresh::run(cfg!(feature = "packaged-runtime")) {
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

#[cfg(any(test, verus_keep_ghost))]
#[cfg_attr(verus_keep_ghost, verifier::external)]
fn package_script() -> &'static str {
    include_str!("../package.py")
}

#[cfg(test)]
mod admission_tests {
    #[test]
    fn package_carries_native_membership_and_lean_producer() {
        let dir = tempfile::tempdir().unwrap();
        let script = dir.path().join("package.py");
        std::fs::write(&script, super::package_script()).unwrap();
        let result = std::process::Command::new("python3")
            .args([
                "-I",
                "-B",
                "-c",
                r#"
from pathlib import Path
import runpy, sys, tarfile

script = Path(sys.argv[1])
root = script.parent
packager = runpy.run_path(str(script))
inputs = root / "managed"
inputs.mkdir()
driver = root / "driver"
driver.write_bytes(b"native")
for name in packager["MANAGED_FILES"]:
    (inputs / name).write_bytes(name.encode())
archive = root / "frozen.tar.gz"
packager["write_bundle"](archive, driver, inputs, driver)
with tarfile.open(archive) as bundle:
    native = bundle.getmember("trureturing-frozen-refresh")
    assert native.mode == 0o755 and bundle.extractfile(native).read() == b"native"
    reader = bundle.getmember("libexec/trureturing-lean-deposit")
    assert reader.mode == 0o755 and bundle.extractfile(reader).read() == b"native"
    assert "managed/StrataLint.dll" not in bundle.getnames()
    for name in ("StrataLint.Lean.dll", "StrataLint.Lean.runtimeconfig.json", "StrataLint.Lean.deps.json"):
        member = bundle.getmember("managed/" + name)
        assert member.mode == 0o644 and bundle.extractfile(member).read() == name.encode()
"#,
            ])
            .arg(script)
            .status()
            .unwrap();
        assert!(result.success());
    }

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
