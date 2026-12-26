#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

mod observation;
mod policy;
mod slots;
mod supervisor;
#[cfg(not(verus_keep_ghost))]
mod refresh {
    use crate::policy::{batch_end, module_segment, report_route, ReportRoute};
    use std::env;
    use std::fs;
    use std::io;
    use std::os::unix::process::ExitStatusExt;
    use std::path::{Path, PathBuf};
    use std::process::Command;

    const STATE: &str = "Golden/Frozen/state";
    const LEDGER: &str = "trureturing-lean-deposit";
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

    fn pin(profile: &Path, tool: &str, missing: &str) -> io::Result<String> {
        let result = Command::new("mise")
            .args(["--quiet", "config", "get", "--file"])
            .arg(profile.join("mise.toml"))
            .arg(format!(r#"tools."http:{tool}".version"#))
            .output()?;
        let version = std::str::from_utf8(&result.stdout)
            .map_err(io::Error::other)?
            .trim();
        if !crate::policy::usable_pin(result.status.success(), version.as_bytes()) {
            return Err(io::Error::other(missing.to_owned()));
        }
        Ok(format!("http:{tool}@{version}"))
    }

    const RUNTIME: &str = "TRURETURING_FROZEN_RUNTIME";
    const PREPARE: &str = "trureturing-report-prepare";
    const REPORT: &str = "trureturing-lean-report";

    fn executable(path: &Path) -> bool {
        use rustix::fs::{access, Access};
        path.is_absolute() && path.is_file() && access(path, Access::EXEC_OK).is_ok()
    }

    // These two HTTP release profiles use a full numeric version and an
    // optional release suffix. Do not let mise expand an alias or range.
    fn release_version(version: &str) -> bool {
        let core = match version.split_once(['-', '+']) {
            Some((core, suffix))
                if !suffix.is_empty()
                    && suffix
                        .bytes()
                        .all(|c| c.is_ascii_alphanumeric() || matches!(c, b'.' | b'-' | b'+')) =>
            {
                core
            }
            Some(_) => return false,
            None => version,
        };
        let mut parts = core.split('.');
        (0..3).all(|_| {
            parts
                .next()
                .is_some_and(|v| !v.is_empty() && v.bytes().all(|b| b.is_ascii_digit()))
        }) && parts.next().is_none()
    }

    // 'which' can find a different package's executable even with --tool.
    // Ask the selected profile for the installation of this exact version.
    fn installation(profile: &Path, tool: &str) -> io::Result<(String, PathBuf)> {
        let spec = pin(profile, tool, &format!("missing frozen {tool} version"))?;
        let version = spec.split_once('@').map_or("", |(_, version)| version);
        // The first seven published preparers all accept --targets but
        // would launch dotnet instead of handing off to the supervisor.
        let previous = version
            .strip_prefix("0.1.0-alpha.")
            .and_then(|suffix| suffix.split_once(".pr."))
            .is_some_and(|(index, _)| matches!(index, "1" | "2" | "3" | "4" | "5" | "6" | "7"));
        if !crate::policy::allow_installation(release_version(version), tool == PREPARE, previous) {
            return Err(io::Error::other(format!(
                "expected a compatible fixed frozen {tool} version"
            )));
        }
        let result = Command::new("mise")
            .env("MISE_ACTIVATE_AGGRESSIVE", "1")
            .args(["--quiet", "-C"])
            .arg(profile)
            .arg("exec")
            .arg(&spec)
            .args(["--", "mise", "--quiet", "where"])
            .arg(&spec)
            .output()?;
        let output = std::str::from_utf8(&result.stdout).map_err(io::Error::other)?;
        let path = output.strip_suffix('\n').unwrap_or(output);
        if !result.status.success() || path.contains(['\r', '\n']) || !Path::new(path).is_absolute()
        {
            return Err(io::Error::other(format!(
                "cannot resolve frozen {tool} installation"
            )));
        }
        let dir = fs::canonicalize(path)?;
        if dir.file_name() != Some(std::ffi::OsStr::new(version)) {
            return Err(io::Error::other(format!(
                "unexpected frozen {tool} version"
            )));
        }
        Ok((spec, dir))
    }

    fn installed(root: &Path, member: &str) -> io::Result<PathBuf> {
        let path = root.join(member);
        if !executable(&path) || path.canonicalize()? != path {
            return Err(io::Error::other(format!(
                "missing or redirected frozen executable {member}"
            )));
        }
        Ok(path)
    }

    struct FrozenPrepare {
        profile: PathBuf,
        spec: String,
        prepare: PathBuf,
        selector: PathBuf,
        inspector_spec: String,
    }

    // Only the parent supplies the runtime. The membership profile also
    // contains an independent reader with the same command name.
    impl FrozenPrepare {
        fn resolve(root: &Path) -> io::Result<Option<Self>> {
            use crate::policy::{prepare_route, Preparation};
            let runtime = env::var_os(RUNTIME).map(PathBuf::from);
            match prepare_route(
                runtime.is_some(),
                runtime.as_deref().is_some_and(executable),
            ) {
                Preparation::Host => Ok(None),
                Preparation::Reject => Err(io::Error::other(format!(
                    "expected an absolute executable for {RUNTIME}"
                ))),
                Preparation::Frozen => {
                    let profile = root.join("Meta/report-prepare");
                    let (spec, dir) = installation(&profile, PREPARE)?;
                    let prepare = installed(&dir, PREPARE)?;
                    let (inspector_spec, package) =
                        installation(&root.join("Meta/frozen-membership"), REPORT)?;
                    let inspector = package.join("tools/lean-inspector");
                    installed(&inspector, REPORT)?;
                    let selector = installed(&inspector, "bin/trureturing-scoped-report")?;
                    Ok(Some(Self {
                        profile,
                        spec,
                        prepare,
                        selector,
                        inspector_spec,
                    }))
                }
            }
        }

        fn bind(&self, mut command: Command) -> Command {
            command
                .env("STRATALINT_LEAN_SCOPE_SELECTOR", &self.selector)
                .env_remove("STRATALINT_LEAN_PRODUCER_DLL");
            command
        }

        fn activate(root: &Path, profile: &Path, spec: &str) -> Command {
            let mut command = Command::new("mise");
            command
                .env("MISE_ACTIVATE_AGGRESSIVE", "1")
                .arg("-C")
                .arg(profile)
                .arg("exec")
                .arg(spec)
                .args(["--", "/usr/bin/env", "-C"])
                .arg(root);
            command
        }

        fn run(&self, root: &Path, targets: &str) -> io::Result<()> {
            execute(
                self.bind(Self::activate(root, &self.profile, &self.spec))
                    .arg(&self.prepare)
                    .args(["--targets", targets]),
            )
        }

        // Only the ordinary profile activates the Inspector and optional
        // #94 launcher. Explicit Lake inherits the caller's PATH and
        // delegates admission directly to this driver's supervisor.
        fn ordinary(&self, root: &Path, supervisor: &Path) -> Command {
            let mut command = Self::activate(
                root,
                &root.join("Meta/frozen-membership"),
                &self.inspector_spec,
            );
            if root.join("Meta/lean-report-slot/mise.toml").is_file() {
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
                    .arg(root)
                    .args(["trureturing-lean-slot", "run"]);
            }
            command.arg(supervisor);
            command
        }

        fn worker(
            &self,
            command: Command,
            operation: &str,
            targets: &str,
            batch: &Path,
        ) -> io::Result<()> {
            execute(
                self.bind(command)
                    .args(["--role", "lean-producer", "--lean-slot", "--"])
                    .arg(&self.prepare)
                    .args([operation, targets])
                    .arg(batch),
            )
        }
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
        // On macOS current_exe may name the link used to launch the driver.
        let reader = env::current_exe()?
            .canonicalize()?
            .with_file_name("libexec")
            .join(LEDGER);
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

    // The publisher normally removes its private backup. After a
    // failed restoration it reports an in-place .previous-* directory.
    // Do not let the enclosing temporary directory erase that evidence.
    fn recovery_needed(directory: &Path) -> io::Result<bool> {
        for entry in fs::read_dir(directory)? {
            let entry = entry?;
            if entry
                .file_name()
                .as_encoded_bytes()
                .starts_with(b".previous-")
                && entry.file_type()?.is_dir()
            {
                return Ok(true);
            }
        }
        Ok(false)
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
        let mut end = batch_end(0, paths.len());
        if end > 0 {
            // The writer is selected independently of the silent membership
            // reader. Resolve it once, before any preparation or ledger writes.
            let root = env::current_dir()?;
            let profile = root.join("Meta/research-deposit-ledger");
            let writer = pin(&profile, LEDGER, "missing frozen annotation writer version")?;
            let preparation = FrozenPrepare::resolve(&root)?;
            let driver = env::current_exe()?.canonicalize()?;
            let producer = env::var_os("STRATALINT_LEAN_PRODUCER_DLL")
                .unwrap_or_else(|| root.join(PRODUCER).into_os_string());
            let temporary = tempfile::Builder::new()
                .prefix("frozen-refresh-")
                .tempdir()?;
            let selection = env::var_os("STRATALINT_REPORT_FACT_SELECTION").unwrap_or_default();
            let configured = env::var_os("STRATALINT_SCOPED_REPORT_DRIVER");
            let route = report_route(
                preparation.is_some(),
                selection.as_encoded_bytes(),
                configured.as_deref().map(std::ffi::OsStr::as_encoded_bytes),
            );
            let directory = if !matches!(route, ReportRoute::Host) {
                temporary.path().canonicalize()?
            } else {
                temporary.path().to_owned()
            };
            let report = directory.join("report.json");
            let mut start = 0;
            while start < end {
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
                if let Some(preparation) = &preparation {
                    preparation.run(&root, &targets)?;
                } else {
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
                }
                let worker = match (&preparation, &route) {
                    (Some(frozen), ReportRoute::Ordinary) => {
                        Some((frozen, frozen.ordinary(&root, &driver)))
                    }
                    (Some(frozen), ReportRoute::InvalidDriver) => {
                        // A previous preparer must reject the new command. Never
                        // let a successful validation (or stale report) reach align.
                        frozen.worker(
                            Command::new(&driver),
                            "check-scoped-driver",
                            &targets,
                            &directory,
                        )?;
                        return Err(io::Error::other("FROZEN_REFRESH_FAILED exit=2"));
                    }
                    (Some(frozen), ReportRoute::ExplicitLake) => {
                        Some((frozen, Command::new(&driver)))
                    }
                    _ => None,
                };
                if let Some((frozen, command)) = worker {
                    if let Err(error) =
                        frozen.worker(command, "produce-scoped-report", &targets, &directory)
                    {
                        if recovery_needed(&directory).unwrap_or(true) {
                            let _ = temporary.keep();
                            return Err(io::Error::other(format!(
                                "{error}\nFrozen report recovery directory: {}",
                                directory.display()
                            )));
                        }
                        return Err(error);
                    }
                } else {
                    execute(
                        Command::new("bash")
                            .args([
                                "tools/scripts/report/lean-report-scoped.sh",
                                "--targets",
                                &targets,
                                "--output",
                            ])
                            .arg(&report)
                            .env("STRATALINT_LEAN_PRODUCER_DLL", &producer),
                    )?;
                }
                // Run the profile's writer from the consumer checkout. Its
                // measurement callback must re-enter this exact driver.
                let mut align = Command::new("mise");
                align
                    .env("MISE_ACTIVATE_AGGRESSIVE", "1")
                    .env("STRATALINT_FROZEN_REFRESH_MEASURER", &driver)
                    .arg("-C")
                    .arg(&profile)
                    .arg("exec")
                    .arg(&writer)
                    .args(["--", "/usr/bin/env", "-C"])
                    .arg(&root)
                    .arg(LEDGER)
                    .args([
                        "ledger-align",
                        "--refresh-annotations",
                        "--candidate-lean-report",
                    ])
                    .arg(&report);
                for source in batch {
                    align.args(["--selector", source]);
                }
                execute(&mut align)?;
                start = end;
                end = batch_end(start, paths.len());
            }
        }
        println!("FROZEN_REFRESH_OK selectors={}", paths.len());
        Ok(())
    }
}

#[cfg(not(verus_keep_ghost))]
fn main() -> std::process::ExitCode {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    if args.first().is_some_and(|s| s == "--role") {
        return supervisor::entry(&args[1..]);
    }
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
    match refresh::run() {
        Ok(()) => std::process::ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("{error}");
            std::process::ExitCode::FAILURE
        }
    }
}

#[cfg(verus_keep_ghost)]
#[path = "../tests/refresh.rs"]
mod refresh_cases;

#[cfg(verus_keep_ghost)]
#[path = "../tests/supervisor.rs"]
mod supervisor_cases;

#[cfg(verus_keep_ghost)]
#[path = "../tests/measurement.rs"]
mod measurement_cases;

#[cfg(verus_keep_ghost)]
#[path = "../tests/membership.rs"]
mod membership_cases;

#[cfg(test)]
mod admission_tests {
    #[test]
    fn explicit_lake_requires_a_selected_runtime_and_exact_driver_bytes() {
        use super::policy::{report_route, ReportRoute};
        for selected in [false, true] {
            for facts in [b"".as_slice(), b"manifest", b" "] {
                for raw in [
                    None,
                    Some(b"lake".as_slice()),
                    Some(b"direct"),
                    Some(b""),
                    Some(b"lake "),
                    Some(b"Lake"),
                    Some(b"lake\xff"),
                ] {
                    let actual = report_route(selected, facts, raw);
                    let expected = match (selected, raw, facts) {
                        (true, Some(b"lake"), _) => ReportRoute::ExplicitLake,
                        (true, Some(b"direct"), _) => ReportRoute::Host,
                        (true, Some(_), _) => ReportRoute::InvalidDriver,
                        (true, None, b"") => ReportRoute::Ordinary,
                        _ => ReportRoute::Host,
                    };
                    assert_eq!(actual, expected, "{selected} {facts:?} {raw:?}");
                }
            }
        }
    }

    #[test]
    fn module_segment_boundaries() {
        for (inputs, expected) in [
            (&["A", "Z9", "A_b", "AZa09", "D5", "X_Frontier"][..], true),
            (&["", "a", "0A", "_A", "A.z", "A-b", "Aé"][..], false),
        ] {
            for name in inputs {
                assert_eq!(
                    super::policy::module_segment(name.as_bytes()),
                    expected,
                    "{name}"
                );
            }
        }
    }
}
