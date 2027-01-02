#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

#[path = "../../shared/frozen_path.rs"]
mod frozen_path;
#[cfg(verus_keep_ghost)]
mod membership_reader;
mod observation;
mod policy;
mod slots;
mod supervisor;
#[path = "../../shared/unique_json.rs"]
mod unique_json;
#[cfg(not(verus_keep_ghost))]
mod refresh {
    use crate::frozen_path::module_segment;
    use crate::policy::{batch_end, preparer};
    use std::env;
    use std::fs;
    use std::io;
    use std::os::unix::process::ExitStatusExt;
    use std::path::{Path, PathBuf};
    use std::process::Command;

    const STATE: &str = "Golden/Frozen/state";
    const LEDGER: &str = "trureturing-lean-deposit";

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

    // The disk remains the authority for membership. A tracked deletion
    // (H) is allowed, but skip-worktree (S) can hide a whole subtree.
    // Do not pass --sparse: we need individual paths even in a sparse index.
    fn check_index(selected: &[String]) -> io::Result<()> {
        if env::var_os("GIT_DIR").is_none() && env::var_os("GIT_INDEX_FILE").is_none() {
            match fs::symlink_metadata(".git") {
                Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(()),
                Err(e) => return Err(e),
                Ok(_) => (),
            }
        }
        let result = Command::new("git")
            .env("GIT_NO_LAZY_FETCH", "1")
            .env_remove("GIT_LITERAL_PATHSPECS")
            .env_remove("GIT_GLOB_PATHSPECS")
            .env_remove("GIT_NOGLOB_PATHSPECS")
            .env_remove("GIT_ICASE_PATHSPECS")
            .args([
                "--no-optional-locks",
                "ls-files",
                "-t",
                "-z",
                "--full-name",
                "--",
                STATE,
            ])
            .output()
            .map_err(|e| io::Error::other(format!("FROZEN_REFRESH_INVALID Git index: {e}")))?;
        let malformed = || io::Error::other("FROZEN_REFRESH_INVALID malformed Git index listing");
        let mut entries = Vec::new();
        for row in result.stdout.split_inclusive(|&b| b == 0) {
            let [tag @ (b'H' | b'M' | b'S'), b' ', path @ .., 0] = row else {
                return Err(malformed());
            };
            let record = path
                .strip_prefix(STATE.as_bytes())
                .and_then(|p| p.strip_prefix(b"/"))
                .filter(|p| !p.is_empty())
                .ok_or_else(malformed)?;
            let skipped = *tag == b'S';
            let present = skipped
                && record.strip_suffix(b".json").is_some_and(|source| {
                    selected
                        .binary_search_by(|s| s.as_bytes().cmp(source))
                        .is_ok()
                });
            entries.push((skipped, present));
        }
        if !crate::policy::complete_index(result.status.success(), &entries) {
            return Err(io::Error::other(if result.status.success() {
                "FROZEN_REFRESH_INVALID missing skip-worktree record under Golden/Frozen/state"
            } else {
                "FROZEN_REFRESH_INVALID cannot read Git index"
            }));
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
    const READER: &str = "trureturing-compiled-judge-runtime";
    const REPORT: &str = "trureturing-lean-report";
    const SLOT: &str = "trureturing-lean-slot";
    const SLOT_PROFILE: &str = "Meta/lean-report-slot";

    fn executable(path: &Path) -> bool {
        use rustix::fs::{access, Access};
        path.is_absolute() && path.is_file() && access(path, Access::EXEC_OK).is_ok()
    }

    // 'which' can find a different package's executable even with --tool.
    // Ask the selected profile for the installation of this exact version.
    fn installation(profile: &Path, tool: &str) -> io::Result<(String, PathBuf)> {
        let label = if tool == READER {
            "measurement reader"
        } else {
            tool
        };
        let spec = pin(profile, tool, &format!("missing frozen {label} version"))?;
        let dir = installation_root(profile, tool, &spec)?;
        Ok((spec, dir))
    }

    fn installation_root(profile: &Path, tool: &str, spec: &str) -> io::Result<PathBuf> {
        let version = spec.split_once('@').map_or("", |(_, version)| version);
        if !crate::policy::allow_installation(tool.as_bytes(), version.as_bytes()) {
            return Err(io::Error::other(format!(
                "expected a compatible fixed frozen {tool} version"
            )));
        }
        let result = Command::new("mise")
            .env("MISE_ACTIVATE_AGGRESSIVE", "1")
            .args(["--quiet", "-C"])
            .arg(profile)
            .arg("exec")
            .arg(spec)
            .args(["--", "mise", "--quiet", "where"])
            .arg(spec)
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
        Ok(dir)
    }

    // Preserve lookup errors for the supervisor's 126/127 exit contract.
    pub(super) fn physical_member(path: &Path) -> io::Result<()> {
        let resolved = path.canonicalize()?;
        if !crate::policy::installed_member(
            executable(path),
            path.as_os_str().as_encoded_bytes(),
            resolved.as_os_str().as_encoded_bytes(),
        ) {
            return Err(io::ErrorKind::PermissionDenied.into());
        }
        Ok(())
    }

    fn installed(root: &Path, member: &str) -> io::Result<PathBuf> {
        let path = root.join(member);
        physical_member(&path).map_err(|_| {
            io::Error::other(format!("missing or redirected frozen executable {member}"))
        })?;
        Ok(path)
    }

    // Older checkouts delegate admission to the supervisor. A configured
    // holder must come from the same pinned installation for every batch.
    fn slot_installation(root: &Path) -> io::Result<Option<(String, PathBuf)>> {
        let profile = root.join(SLOT_PROFILE);
        match profile.join("mise.toml").symlink_metadata() {
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(None),
            Err(e) => Err(e),
            Ok(_) => installation(&profile, SLOT).map(Some),
        }
    }

    struct FrozenPrepare {
        profile: PathBuf,
        spec: String,
        prepare: PathBuf,
        selector: PathBuf,
        publication: PathBuf,
        inspector_spec: String,
    }

    // Only the parent supplies the runtime. The membership profile also
    // contains an independent reader with the same command name.
    impl FrozenPrepare {
        fn resolve(root: &Path) -> io::Result<Self> {
            let runtime = env::var_os(RUNTIME).map(PathBuf::from);
            let driver = env::var_os("STRATALINT_SCOPED_REPORT_DRIVER");
            let manifest = env::var_os("STRATALINT_REPORT_FACT_SELECTION").unwrap_or_default();
            if !crate::policy::allow_batch(
                runtime.as_deref().is_some_and(executable),
                driver.is_some(),
                !manifest.is_empty(),
            ) {
                return Err(io::Error::other(format!(
                    "frozen refresh requires an absolute executable for {RUNTIME} and no report overrides"
                )));
            }
            let profile = root.join("Meta/report-prepare");
            let (spec, dir) = installation(&profile, preparer())?;
            let prepare = installed(&dir, preparer())?;
            let (inspector_spec, package) =
                installation(&root.join("Meta/frozen-membership"), REPORT)?;
            let inspector = package.join("tools/lean-inspector");
            let (selector, publication) =
                crate::policy::inspector_pair(|name| installed(&inspector, name))?;
            Ok(Self {
                profile,
                spec,
                prepare,
                selector,
                publication,
                inspector_spec,
            })
        }

        // Pin and resolve once. Recheck those same paths after potentially
        // long preparation or alignment, without selecting a new installation.
        fn recheck(&self) -> io::Result<()> {
            for path in [&self.prepare, &self.selector, &self.publication] {
                physical_member(path).map_err(|err| {
                    io::Error::new(err.kind(), format!("{}: {err}", path.display()))
                })?;
            }
            Ok(())
        }

        fn bind(&self, mut command: Command) -> Command {
            command
                .env("STRATALINT_LEAN_SCOPE_SELECTOR", &self.selector)
                .env("TRURETURING_COMPILER_PUBLICATION", &self.publication)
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

        // Activate the same pinned Inspector for both slot admission modes.
        fn produce(
            &self,
            root: &Path,
            supervisor: &Path,
            targets: &str,
            batch: &Path,
            slot: Option<&(String, PathBuf)>,
        ) -> io::Result<()> {
            self.recheck()?;
            let mut command = Self::activate(
                root,
                &root.join("Meta/frozen-membership"),
                &self.inspector_spec,
            );
            if let Some((spec, directory)) = slot {
                command
                    .args([
                        "mise",
                        "-C",
                        SLOT_PROFILE,
                        "exec",
                        spec,
                        "--",
                        "/usr/bin/env",
                        "-C",
                    ])
                    .arg(root)
                    .arg(installed(directory, SLOT)?)
                    .arg("run");
            }
            command.arg(supervisor);
            execute(
                self.bind(command)
                    .args(["--role", "lean-producer", "--lean-slot", "--"])
                    .arg(&self.prepare)
                    .args(["produce-scoped-report", targets])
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
        let (spec, package) = installation(&profile, READER)?;
        let reader = installed(&package, READER)?;
        let status = Command::new("mise")
            .env("MISE_ACTIVATE_AGGRESSIVE", "1")
            .arg("-C")
            .arg(profile)
            .arg("exec")
            .arg(spec)
            .arg("--")
            .arg(reader)
            .arg("--host-root")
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
        // Reject duplicates during decoding. A map would otherwise silently
        // replace a field before either the pairing check or the ledger sees it.
        let rows: Vec<crate::unique_json::Object> =
            serde_json::from_reader(fs::File::open(&measured)?)?;
        let modules: Vec<_> = rows.into_iter().map(|row| row.0).collect();
        // Only the paired reader can establish ineligibility. An official
        // Inspector row on its own has no answer, even on a clean checkout.
        let eligibility: Vec<_> = modules
            .iter()
            .map(|row| row.get("strictEligible").and_then(Value::as_bool))
            .collect();
        if !crate::policy::paired_measurements(&eligibility) {
            return Err(io::Error::other(
                "current portable source requires a paired measurement response",
            ));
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
        // Resolve a launcher link, then require the physical reader in that package.
        let libexec = env::current_exe()?
            .canonicalize()?
            .with_file_name("libexec");
        let reader = installed(&libexec, LEDGER)?;
        let output = Command::new(reader)
            // The reader supplies its own :(literal) prefix. Global literal mode
            // would include that prefix in the filename and report false absence.
            .env_remove("GIT_LITERAL_PATHSPECS")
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
        check_index(&paths)?;
        let mut end = batch_end(0, paths.len());
        if end > 0 {
            // The writer is selected independently of the silent membership
            // reader. Resolve it once, before any preparation or ledger writes.
            let root = env::current_dir()?;
            let profile = root.join("Meta/research-deposit-ledger");
            let writer = pin(&profile, LEDGER, "missing frozen annotation writer version")?;
            let preparation = FrozenPrepare::resolve(&root)?;
            let writer_dir = installation_root(&profile, LEDGER, &writer)?;
            let slot = slot_installation(&root)?;
            let driver = env::current_exe()?.canonicalize()?;
            let temporary = tempfile::Builder::new()
                .prefix("frozen-refresh-")
                .tempdir()?;
            let directory = temporary.path().canonicalize()?;
            let report = directory.join("report.json");
            let mut start = 0;
            while start < end {
                // Refuse an incomplete install before doing any work for this batch.
                installed(&writer_dir, LEDGER)?;
                if let Some((_, directory)) = &slot {
                    installed(directory, SLOT)?;
                }
                preparation.recheck()?;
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
                preparation.run(&root, &targets)?;
                if let Err(error) =
                    preparation.produce(&root, &driver, &targets, &directory, slot.as_ref())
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
                // Preparation can outlive an installation change. Recheck the
                // writer and never let PATH substitute another deposit release.
                let mut align = FrozenPrepare::activate(&root, &profile, &writer);
                align
                    .env("STRATALINT_FROZEN_REFRESH_MEASURER", &driver)
                    .arg(installed(&writer_dir, LEDGER)?)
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
    fn fixed_release_versions() {
        use super::policy::{allow_installation, preparer};
        for version in [
            "0.0.0",
            "001.02.3",
            "1.2.3+build.4",
            "1.2.3-rc.1+build-2",
            "1.2.3--",
            "0.1.0-alpha.1",
            "0.1.0-alpha.0.pr.87",
            "0.1.0-alpha.01.pr.87",
            "0.1.0-alpha.10.pr.1342",
            "0.1.0-alpha.8.pr.1323",
            "0.1.0-alpha.9.pr.1332",
            "1.1.0-alpha.7.pr.233",
        ] {
            assert!(
                allow_installation(preparer().as_bytes(), version.as_bytes()),
                "{version}"
            );
        }
        for version in [
            "",
            "latest",
            "1",
            "1.2",
            ".2.3",
            "1..3",
            "1.2.",
            "1.2.3.4",
            "v1.2.3",
            "1.2.*",
            "1.2.3-",
            "1.2.3+",
            "1.2.3-rc_2",
            "1.2.3+ä",
            "１.2.3",
            "1.2.3/x",
        ] {
            assert!(
                !allow_installation(preparer().as_bytes(), version.as_bytes()),
                "{version}"
            );
        }
    }

    #[test]
    fn only_the_preparer_excludes_the_early_pr_series() {
        use super::policy::{allow_installation, preparer};
        for version in [
            "0.1.0-alpha.1.pr.94",
            "0.1.0-alpha.7.pr.",
            "0.1.0-alpha.3.pr.test+4",
        ] {
            assert!(
                !allow_installation(preparer().as_bytes(), version.as_bytes()),
                "{version}"
            );
            assert!(
                allow_installation(b"trureturing-lean-slot", version.as_bytes()),
                "{version}"
            );
        }
    }

    #[test]
    fn only_ordinary_batches_under_the_frozen_runtime_can_proceed() {
        for runtime in [false, true] {
            for driver in [false, true] {
                for facts in [false, true] {
                    assert_eq!(
                        super::policy::allow_batch(runtime, driver, facts),
                        (runtime, driver, facts) == (true, false, false)
                    );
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
                    super::frozen_path::module_segment(name.as_bytes()),
                    expected,
                    "{name}"
                );
            }
        }
    }
}
