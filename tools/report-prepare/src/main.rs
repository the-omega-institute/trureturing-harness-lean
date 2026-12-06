#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

mod benchmark;
#[path = "../../benchmark-checkout/checkout.rs"]
mod checkout;
mod inventory;
mod measurement;
mod policy;

#[cfg_attr(verus_keep_ghost, verifier::external)]
fn measurement_inputs() -> &'static str {
    include_str!("measurement_inputs.py")
}

#[cfg(not(verus_keep_ghost))]
mod prepare {
    use crate::policy::{
        full_build_enabled, needs_producer_build, preparation, process_code, program_character,
        Preparation,
    };
    use std::collections::BTreeSet;
    use std::ffi::OsStr;
    use std::fs::File;
    use std::io::{self, BufRead, BufReader, Seek, Write};
    use std::os::unix::process::ExitStatusExt;
    use std::path::{Path, PathBuf};
    use std::process::{Command, ExitStatus, Stdio};

    const PROJECT: &str = "tools/StrataLint.Lean/StrataLint.Lean.csproj";
    const DLL: &str = "tools/StrataLint.Lean/bin/Release/net10.0/StrataLint.Lean.dll";
    const MEASURE_AREA: &str = "TRURETURING_REPORT_PREPARE_MEASURE_AREA";
    const CACHE: &str = "tools/scripts/worktree/lean-cache-run.sh";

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

    const DEFAULT_PROGRAMS: &[&str] = &[
        "leanInspector/LeanInformationAudit",
        "leanInspector/reportInspector",
        "leanInspectorInterface/LeanInformationAuditInterface",
        "reg/Reg",
    ];
    const REQUIRED_PROGRAMS: &[&str] = &[
        "leanInspector/inputDiscovery",
        "leanInspector/reportInspector",
        "leanInspector/reportWorkspace",
    ];

    fn selected_programs() -> io::Result<BTreeSet<String>> {
        if !full_build_enabled(
            std::env::var_os("FULL_BUILD")
                .unwrap_or_default()
                .as_encoded_bytes(),
        ) {
            return Err(io::Error::other(
                "full report preparation requires FULL_BUILD=1 or explicit LEAN_TARGETS",
            ));
        }
        let programs: Vec<String> = match std::env::var_os("STRATALINT_LEAN_BUILD_TARGETS") {
            Some(value) => serde_json::from_slice(value.as_encoded_bytes())
                .map_err(|_| io::Error::other("invalid preparation targets"))?,
            None => DEFAULT_PROGRAMS
                .iter()
                .map(|name| name.to_string())
                .collect(),
        };
        for name in &programs {
            let mut parts = name.split('/');
            if !parts.clone().all(|word| {
                !word.is_empty()
                    && word
                        .bytes()
                        .enumerate()
                        .all(|(index, byte)| program_character(byte, index == 0))
            }) || parts.nth(2).is_some()
            {
                return Err(io::Error::other("invalid preparation targets"));
            }
        }
        Ok(programs
            .into_iter()
            .chain(REQUIRED_PROGRAMS.iter().map(|name| name.to_string()))
            .collect())
    }

    fn full_manifest(root: &Path, producer: &Path, file: &File) -> io::Result<i32> {
        let modules = match crate::inventory::modules(root)? {
            crate::inventory::ModuleInventory::Modules(modules) => modules,
            crate::inventory::ModuleInventory::NonIterableDeclaration => {
                eprintln!(
                    "lean-report build: lean-report-inputs.json must contain a declaration object"
                );
                return Ok(1);
            }
        };
        let utilities = Command::new("dotnet")
            .arg(producer)
            .arg("lean-utility-input")
            .current_dir(root)
            .env("STRATALINT_LEAN_PRODUCER_DLL", producer)
            .stderr(Stdio::inherit())
            .output()?;
        if !utilities.status.success() {
            return Ok(code(utilities.status));
        }
        let paths: BTreeSet<_> = modules.values().map(String::as_str).collect();
        let claims: Vec<serde_json::Value> = serde_json::from_slice(&utilities.stdout)?;
        let mut selected: BTreeSet<_> = modules.keys().map(String::as_str).collect();
        for item in &claims {
            let path = item["modulePath"]
                .as_str()
                .ok_or_else(|| io::Error::other("invalid utility modulePath"))?;
            if paths.contains(path) {
                selected.insert(
                    item["claimModule"]
                        .as_str()
                        .ok_or_else(|| io::Error::other("invalid utility claimModule"))?,
                );
            }
        }
        selected.insert("LeanInformationAudit.TemplateEnrollment");
        serde_json::to_writer(file, &selected)?;
        Ok(0)
    }

    pub fn run(root: &Path, targets: Option<&OsStr>) -> io::Result<i32> {
        let area = std::env::var_os(MEASURE_AREA).filter(|value| !value.is_empty());
        let mode = preparation(targets.is_some(), area.is_some())
            .ok_or_else(|| io::Error::other("report preparation measurement requires --targets"))?;
        let programs = if matches!(mode, Preparation::Full) {
            Some(selected_programs()?)
        } else {
            None
        };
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

        if matches!(mode, Preparation::Measured) {
            let status = Command::new("bash")
                .current_dir(root)
                .arg(CACHE)
                .arg(std::env::current_exe()?)
                .arg("--measure-with-writer")
                .arg(area.unwrap())
                .arg(targets.unwrap())
                .env("FULL_BUILD", "0")
                .env("STRATALINT_LEAN_PRODUCER_DLL", &producer)
                .status()?;
            return Ok(code(status));
        }

        // The cache owner holds its existing lock across discovery and compilation.
        // Keep arbitrarily large stdout and stderr off the heap on the success path.
        let mut stdout = tempfile::tempfile()?;
        let mut stderr = tempfile::tempfile()?;
        let cache = || {
            let mut cmd = Command::new("bash");
            cmd.current_dir(root)
                .arg(CACHE)
                .env("STRATALINT_LEAN_PRODUCER_DLL", &producer)
                .stdout(stdout.try_clone()?)
                .stderr(stderr.try_clone()?);
            Ok::<_, io::Error>(cmd)
        };
        let status = if let Some(roots) = targets {
            cache()?.arg("--build-report-scope").arg(roots).status()?
        } else {
            let manifest = tempfile::NamedTempFile::new()?;
            let result = full_manifest(root, &producer, manifest.as_file())?;
            if result != 0 {
                return Ok(result);
            }
            let status = cache()?
                .arg("--build-report-programs")
                .args(programs.unwrap())
                .status()?;
            if status.success() {
                cache()?
                    .arg("--build-report-modules")
                    .arg(manifest.path())
                    .status()?
            } else {
                status
            }
        };
        if !status.success() {
            show_log(&mut stdout)?;
            show_log(&mut stderr)?;
        }
        Ok(code(status))
    }
}

#[cfg(not(verus_keep_ghost))]
fn main() {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    if let [flag, area, roots] = args.as_slice() {
        if flag == "--measure-with-writer" {
            if let Err(error) = measurement::run(area.as_ref(), roots) {
                eprintln!("lean-report build: {error}");
                std::process::exit(1);
            }
            return;
        }
    }
    let result = match args.as_slice() {
        [command, area_flag, area, workspace_flag, workspace, controller_flag, controller]
            if command == "benchmark"
                && area_flag == "--area"
                && workspace_flag == "--workspace"
                && controller_flag == "--controller" =>
        {
            std::env::current_dir().and_then(|root| {
                benchmark::run(
                    &root,
                    area.as_ref(),
                    workspace.as_ref(),
                    controller.as_ref(),
                )
            })
        }
        [command, area_flag, area, separator, program, arguments @ ..]
            if command == "with-prepared-config" && area_flag == "--area" && separator == "--" =>
        {
            std::env::current_dir().and_then(|root| {
                benchmark::with_prepared_config(&root, area.as_ref(), program, arguments)
            })
        }
        [flag, roots] if flag == "--targets" && !roots.is_empty() => {
            std::env::current_dir().and_then(|root| prepare::run(&root, Some(roots)))
        }
        [flag] if flag == "--full" => {
            std::env::current_dir().and_then(|root| prepare::run(&root, None))
        }
        _ => {
            eprintln!("usage: trureturing-report-prepare --targets ROOTS | --full | benchmark --area AREA --workspace EXE --controller DIR | with-prepared-config --area AREA -- COMMAND [ARGS...]");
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
