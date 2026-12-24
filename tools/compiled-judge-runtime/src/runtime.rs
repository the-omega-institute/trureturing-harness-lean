#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Archive and host retain their own permission masks. Only execute bits affect dispatch.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == ((expected & 0o111u32) == (actual & 0o111u32))))]
fn same_executable_mode(expected: u32, actual: u32) -> bool {
    (expected & 0o111) == (actual & 0o111)
}

#[cfg(not(verus_keep_ghost))]
pub use native::main;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::same_executable_mode;
    use crate::policy::{entry, needs_report_inputs, select, Action, Entry, Observed};
    use std::collections::BTreeSet;
    use std::env;
    use std::ffi::{OsStr, OsString};
    use std::fs::{self, File, FileType, OpenOptions};
    use std::io::{self, Write};
    use std::os::fd::AsRawFd;
    use std::os::unix::ffi::{OsStrExt, OsStringExt};
    use std::os::unix::fs::{symlink, OpenOptionsExt, PermissionsExt};
    use std::os::unix::process::{CommandExt, ExitStatusExt};
    use std::path::{Path, PathBuf};
    use std::process::{Command, ExitStatus, Stdio};

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    const RUNTIME_FILES: &str = include_str!("../runtime-files.txt");
    const FROZEN_INPUTS: &str = include_str!("../frozen-inputs.txt");
    const REG_CONFIG: &str = "TRURETURING_REG_CONFIG_DIR";
    const REG_TOOLS: [(&str, &str); 2] = [
        (
            "TRURETURING_INTERFACE_INVENTORY",
            "trureturing-interface-inventory",
        ),
        ("TRURETURING_REG_MANIFEST", "trureturing-reg-manifest"),
    ];
    const MARKER: &str = "TRURETURING_COMPILED_JUDGE_RUNTIME";
    const MAKE_ROOT: &str = "_TRURETURING_COMPILED_JUDGE_MAKE_ROOT";
    const MAKE_PATH: &str = "_TRURETURING_COMPILED_JUDGE_MAKE_PATH";
    const OVERRIDES: [&str; 3] = [
        "tools/lean-inspector/.lake/package-overrides.json",
        "tools/lean-inspector-reg/.lake/package-overrides.json",
        "tools/lean-inspector-interface/.lake/package-overrides.json",
    ];
    const DRIVER: &str = "trureturing-compiled-judge";
    const FROZEN: &str = "trureturing-frozen-refresh";
    const BUILD_LAUNCHER: &str = "tools/scripts/worktree/lean-cache-public-build.sh";
    const CACHE_INPUTS: &str = "tools/lean-inspector/cache_prepare_inputs.py";
    const CACHE_NATIVE: &str = "tools/lean-inspector/cache_prepare_native.py";
    const PR_RESTORE: &str = "pr-report-readers/restore_pr_reports.py";
    const PR_FACETS: &str = "pr-report-readers/lean_generation_facets.py";
    const PR_INVENTORY: &str = "pr-report-readers/lean_artifact_inventory.py";
    const ARCHIVE_INPUTS: &str = include_str!("../archive-inputs.txt");
    const PLANNER: &str = "trureturing-lake-build-plan";
    const USAGE: &str =
        "Usage: trureturing-compiled-judge-runtime --host-root HOST [frozen-refresh | build [TARGET ...] | prepare-cache [--regenerate] | ensure-cache | fetch-mathlib | restore-pr-reports SELECTION | restore-published-reports TARGETS_FILE | restore-compilers TARGETS_FILE]";

    fn kind(path: &Path) -> io::Result<Option<FileType>> {
        match fs::symlink_metadata(path) {
            Ok(info) => Ok(Some(info.file_type())),
            Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(None),
            Err(error) => Err(io::Error::new(
                error.kind(),
                format!("{}: {error}", path.display()),
            )),
        }
    }

    fn require_file(path: &Path) -> Result<()> {
        if !kind(path)?.is_some_and(|kind| kind.is_file()) {
            return Err(format!("expected a regular file at {}", path.display()).into());
        }
        Ok(())
    }

    // Walk owned path components without following symlinks. Unrelated host files
    // are outside these paths and do not participate in admission.
    fn directories(root: &Path, relative: &Path, create: bool) -> Result<bool> {
        let mut path = root.to_owned();
        for component in relative.components() {
            path.push(component);
            match kind(&path)? {
                Some(kind) if kind.is_dir() => {}
                Some(_) => return Err(format!("expected a directory at {}", path.display()).into()),
                None if create => match fs::create_dir(&path) {
                    Ok(()) => {}
                    Err(error)
                        if error.kind() == io::ErrorKind::AlreadyExists
                            && kind(&path)?.is_some_and(|kind| kind.is_dir()) => {}
                    Err(error) => {
                        return Err(format!("create directory {}: {error}", path.display()).into())
                    }
                },
                None => return Ok(false),
            }
        }
        Ok(true)
    }

    fn check_host(root: &Path) -> Result<()> {
        if directories(root, Path::new("Meta"), false)?
            && kind(&root.join("Meta/tools-release.json"))?.is_some()
        {
            return Err("Meta/tools-release.json is present, use the aggregate host route".into());
        }
        for input in [
            "Makefile",
            "lakefile.toml",
            "lake-manifest.json",
            "lean-toolchain",
        ] {
            require_file(&root.join(input))?;
        }
        Ok(())
    }

    fn command(program: impl AsRef<OsStr>) -> Command {
        let mut command = Command::new(program);
        command
            .env_remove("TRURETURING_CACHE_RUNTIME_HOST")
            .env_remove("TRURETURING_CACHE_RUNTIME_FILES")
            .env_remove("TRURETURING_CACHE_RUNTIME_PACKAGE")
            .env_remove(MARKER)
            .env_remove(MAKE_ROOT)
            .env_remove(MAKE_PATH);
        command
    }

    fn checked_status(command: &mut Command, operation: &str) -> Result<()> {
        let status = command.status()?;
        if !status.success() {
            return Err(format!("{operation}: {status}").into());
        }
        Ok(())
    }

    fn checked_output(command: &mut Command, operation: &str) -> Result<Vec<u8>> {
        let output = command.stderr(Stdio::inherit()).output()?;
        if !output.status.success() {
            return Err(format!("{operation}: {}", output.status).into());
        }
        Ok(output.stdout)
    }

    fn mise(config: &Path, file: &str) -> Command {
        let mut mise = command("mise");
        mise.env("MISE_OVERRIDE_CONFIG_FILENAMES", file)
            .env("MISE_CEILING_PATHS", config.parent().unwrap_or(config))
            .arg("-C")
            .arg(config);
        mise
    }

    fn which(config: &Path, pin: &str, tool: &str, executable: &str) -> Result<PathBuf> {
        let output = checked_output(
            mise(config, pin).args(["which", executable, "--tool", tool]),
            executable,
        )?;
        let path = PathBuf::from(OsString::from_vec(
            output.strip_suffix(b"\n").unwrap_or(&output).to_vec(),
        ));
        if !path.is_absolute() || !path.is_file() {
            return Err(format!("mise did not resolve {executable} to an absolute file").into());
        }
        Ok(path)
    }

    fn install_tool(config: &Path, pin: &str, tool: &str) -> Result<()> {
        require_file(&config.join(pin))?;
        checked_status(
            mise(config, pin)
                .args(["install", tool])
                .stdout(Stdio::null()),
            tool,
        )
    }

    fn reg_config(root: &Path) -> Result<PathBuf> {
        let config = env::var_os(REG_CONFIG)
            .filter(|value| !value.is_empty())
            .unwrap_or_else(|| ".config/mise/conf.d".into());
        Ok(root.join(config).canonicalize()?)
    }

    fn interface_tools(config: &Path) -> Result<Vec<(&'static str, PathBuf)>> {
        let missing: Vec<_> = REG_TOOLS
            .into_iter()
            .filter(|(name, _)| env::var_os(name).is_none())
            .collect();
        if missing.is_empty() {
            return Ok(Vec::new());
        }
        let pin = "reg-interface.toml";
        let tool = "http:trureturing-interface-inventory";
        install_tool(config, pin, tool)?;
        missing
            .into_iter()
            .map(|(name, executable)| Ok((name, which(config, pin, tool, executable)?)))
            .collect()
    }

    fn stage_package(package: &Path, stage: &Path, entry: &Entry) -> Result<Vec<PathBuf>> {
        if fs::read(package.join("runtime-files.txt"))? != RUNTIME_FILES.as_bytes() {
            return Err("package source manifest differs from the runtime executable".into());
        }
        let mut paths = Vec::new();
        let frozen_inputs = if needs_report_inputs(entry) {
            FROZEN_INPUTS
        } else {
            ""
        };
        let archive_inputs = if matches!(
            entry,
            Entry::EnsureCache
                | Entry::RestorePrReports
                | Entry::RestorePublishedReports
                | Entry::RestoreCompilers
        ) {
            ARCHIVE_INPUTS
        } else {
            ""
        };
        for name in RUNTIME_FILES
            .lines()
            .chain(frozen_inputs.lines())
            .filter(|name| name.starts_with("tools/"))
            .chain(matches!(entry, Entry::Build).then_some(BUILD_LAUNCHER))
            .chain(matches!(entry, Entry::PrepareCache).then_some(CACHE_INPUTS))
            .chain(archive_inputs.lines())
        {
            let relative = Path::new(name);
            let parent = relative.parent().unwrap();
            let source = package.join(relative);
            directories(package, parent, false)?;
            require_file(&source)?;
            directories(stage, parent, true)?;
            fs::copy(&source, stage.join(relative))?;
            paths.push(relative.to_owned());
        }
        Ok(paths)
    }

    fn tracked_paths(root: &Path) -> Result<Vec<PathBuf>> {
        let git = || {
            let mut git = command("git");
            git.args(["-C"])
                .arg(root)
                .env_remove("GIT_DIR")
                .env_remove("GIT_WORK_TREE")
                .env_remove("GIT_INDEX_FILE")
                .env("GIT_NO_LAZY_FETCH", "1");
            git
        };
        if checked_output(
            git().args(["rev-parse", "--show-prefix"]),
            "read host Git root",
        )? != b"\n"
        {
            return Err(format!("{} is not a Git worktree root", root.display()).into());
        }
        let output = checked_output(
            git().args(["ls-files", "--full-name", "--cached", "-z", "--", "tools"]),
            "read host tools index",
        )?;
        Ok(output
            .split(|byte| *byte == 0)
            .filter(|path| !path.is_empty())
            .map(|path| PathBuf::from(OsStr::from_bytes(path)))
            .collect())
    }

    fn observation(root: &Path, path: &Path, expected: Option<&Path>) -> Result<Observed> {
        if !directories(root, path.parent().unwrap(), false)? {
            return Ok(Observed::Absent);
        }
        let destination = root.join(path);
        let Some(kind) = kind(&destination)? else {
            return Ok(Observed::Absent);
        };
        if let Some(expected) = expected.filter(|_| kind.is_file()) {
            let expected_mode = fs::metadata(expected)?.permissions().mode();
            let actual_mode = fs::metadata(&destination)?.permissions().mode();
            if same_executable_mode(expected_mode, actual_mode)
                && fs::metadata(expected)?.len() == fs::metadata(&destination)?.len()
                && fs::read(expected)? == fs::read(&destination)?
            {
                return Ok(Observed::Matching);
            }
        }
        Ok(Observed::Occupied)
    }

    fn activation_plan(root: &Path, stage: &Path, paths: &[PathBuf]) -> Result<Vec<PathBuf>> {
        check_host(root)?;
        let tracked = tracked_paths(root)?;
        let mut additions = Vec::new();
        for path in paths {
            let candidate = stage.join(path);
            let expected = match kind(&candidate)? {
                Some(kind) if kind.is_file() => Some(candidate.as_path()),
                None if OVERRIDES.contains(&path.to_str().unwrap_or_default()) => None,
                _ => return Err(format!("invalid staged input at {}", candidate.display()).into()),
            };
            let observed = observation(root, path, expected)?;
            let indexed = matches!(observed, Observed::Absent)
                && tracked
                    .iter()
                    .any(|entry| path.starts_with(entry) || entry.starts_with(path));
            match select(expected.is_some(), observed, indexed) {
                Action::Keep => {}
                Action::Add => additions.push(path.clone()),
                Action::Refuse if indexed => {
                    return Err(format!(
                        "restore the indexed host path {} before activation",
                        path.display()
                    )
                    .into());
                }
                Action::Refuse => {
                    return Err(
                        format!("runtime file collision at {}", root.join(path).display()).into(),
                    );
                }
            }
        }
        Ok(additions)
    }

    fn install_snapshot(root: &Path, stage: &Path, paths: &[PathBuf], guard: &File) -> Result<()> {
        guard.lock_shared()?;
        if activation_plan(root, stage, paths)?.is_empty() {
            return Ok(());
        }

        guard.unlock()?;
        guard.lock()?;
        for path in activation_plan(root, stage, paths)? {
            directories(root, path.parent().unwrap(), true)?;
            let destination = root.join(&path);
            // Linking a complete staged file is atomic and cannot replace a destination.
            fs::hard_link(stage.join(&path), &destination)
                .map_err(|error| format!("install {}: {error}", destination.display()))?;
        }

        // flock mode conversion need not be atomic. Revalidate under the read lock.
        guard.unlock()?;
        guard.lock_shared()?;
        if !activation_plan(root, stage, paths)?.is_empty() {
            return Err("runtime files changed while acquiring the shared install lock".into());
        }
        Ok(())
    }

    fn shared_guard(root: &Path) -> Result<(PathBuf, File)> {
        let cache = Path::new("build/tools-releases");
        directories(root, cache, true)?;
        let cache = root.join(cache);
        let path = cache.join("install.lock");
        let lock = OpenOptions::new()
            .create(true)
            .append(true)
            .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
            .open(&path)
            .map_err(|error| format!("open {}: {error}", path.display()))?;
        if !lock.metadata()?.is_file() {
            return Err(format!("expected a regular lock file at {}", path.display()).into());
        }
        Ok((cache, lock))
    }

    fn exit_status(status: ExitStatus) -> u8 {
        status
            .code()
            .unwrap_or_else(|| 128 + status.signal().unwrap_or(0)) as u8
    }

    fn exec_error(program: &str, error: io::Error) -> u8 {
        eprintln!("trureturing-compiled-judge-runtime: {program}: {error}");
        if error.kind() == io::ErrorKind::NotFound {
            127
        } else {
            126
        }
    }

    fn make_proxy(args: &[OsString]) -> u8 {
        let nested_lean = matches!(args, [flag, host, target, targets]
        if flag == "-C" && Some(host.as_os_str()) == env::var_os(MAKE_ROOT).as_deref()
            && target == "lean"
            && targets.as_bytes().strip_prefix(b"LEAN_TARGETS=").is_some_and(|names| !names.is_empty()));
        let original_path = env::var_os(MAKE_PATH);
        let search_path = original_path
            .as_deref()
            .unwrap_or_else(|| OsStr::new("/usr/bin:/bin"));
        let mut error = io::Error::from(io::ErrorKind::NotFound);
        for directory in env::split_paths(search_path) {
            let mut make = command(directory.join("./make"));
            if let Some(path) = &original_path {
                make.env("PATH", path);
            } else {
                make.env_remove("PATH");
            }
            if nested_lean {
                make.env(MARKER, "1");
            }
            let candidate_error = make.arg0("make").args(args).exec();
            match candidate_error.kind() {
                io::ErrorKind::NotFound | io::ErrorKind::NotADirectory => {}
                io::ErrorKind::PermissionDenied => error = candidate_error,
                _ => return exec_error("make", candidate_error),
            }
        }
        exec_error("make", error)
    }

    fn judge_command(root: &Path, exe: &Path, stage: &Path, dll: &Path) -> Result<Command> {
        let bin = stage.join("bin");
        fs::create_dir(&bin)?;
        symlink(exe, bin.join("make"))?;
        let inherited_path = env::var_os("PATH");
        let path = inherited_path
            .clone()
            .unwrap_or_else(|| "/usr/bin:/bin".into());
        let paths_for_driver =
            env::join_paths(std::iter::once(bin).chain(env::split_paths(&path)))?;

        let mut driver = command(DRIVER);
        driver
            .arg("--host-root")
            .arg(root)
            .env("PATH", paths_for_driver)
            .env(MAKE_ROOT, root)
            .env("STRATALINT_LEAN_PRODUCER_DLL", dll)
            .env("STRATALINT_NATIVE_DOTNET_CLI", dll);
        if let Some(inherited_path) = inherited_path {
            driver.env(MAKE_PATH, inherited_path);
        }

        Ok(driver)
    }

    fn cache_reader(driver: &mut Command, package: &Path) -> Result<()> {
        if env::var_os("STRATALINT_LEAN_PRODUCER_DLL").is_none_or(|value| value.is_empty()) {
            let dll = package.join("managed/StrataLint.Lean.dll");
            require_file(&dll)?;
            driver.env("STRATALINT_LEAN_PRODUCER_DLL", dll);
        }
        Ok(())
    }

    fn snapshot_report_selection(path: &OsStr) -> Result<tempfile::NamedTempFile> {
        let contents = fs::read(path)?;
        let value: serde_json::Value = serde_json::from_slice(&contents)?;
        let read_names = |key| -> Option<BTreeSet<&str>> {
            value
                .get(key)?
                .as_array()?
                .iter()
                .map(serde_json::Value::as_str)
                .collect()
        };
        let roots = read_names("roots").ok_or("invalid PR Report selection")?;
        let members = read_names("members").ok_or("invalid PR Report selection")?;
        let names_valid = roots
            .union(&members)
            .all(|name| crate::inputs::report_name(name));
        if !crate::policy::accepts_report_selection(names_valid, roots.difference(&members).count())
        {
            return Err("invalid PR Report selection".into());
        }
        let mut snapshot = tempfile::NamedTempFile::new()?;
        snapshot.write_all(&contents)?;
        Ok(snapshot)
    }

    enum ReportInput {
        Selection(tempfile::NamedTempFile),
        Published(PathBuf),
        Compilers(PathBuf),
    }

    fn report_restore_command(
        root: &Path,
        input: &ReportInput,
        package: Option<&Path>,
    ) -> Result<Command> {
        let mut restore = command("python3");
        let script = match package {
            Some(package) => {
                let reader = package.join(PR_RESTORE);
                let dll = package.join("managed/StrataLint.Lean.dll");
                require_file(&reader)?;
                require_file(&package.join(PR_FACETS))?;
                require_file(&package.join(PR_INVENTORY))?;
                require_file(&dll)?;
                restore
                    .arg("-I")
                    .env("STRATALINT_LEAN_PRODUCER_DLL", dll)
                    .env("TRURETURING_CACHE_RUNTIME_HOST", root)
                    .env("TRURETURING_CACHE_RUNTIME_FILES", RUNTIME_FILES)
                    .env("TRURETURING_CACHE_RUNTIME_PACKAGE", package);
                reader
            }
            None => root.join(".github/scripts/restore_report_progress.py"),
        };
        let runtime = env::current_exe()?.canonicalize()?;
        restore
            .current_dir(root)
            .env("TRURETURING_REPORT_FRONTIER", &runtime)
            .env("TRURETURING_REPORT_ARCHIVE", &runtime)
            .env("TRURETURING_REPORT_SHARD", &runtime)
            .env("TRURETURING_REPORT_CONFLICTS", &runtime)
            .env("TRURETURING_REPORT_TRACE", &runtime)
            .env("TRURETURING_REPORT_FINGERPRINT", &runtime)
            .env("TRURETURING_REPORT_SOURCE", &runtime)
            .env("TRURETURING_REPORT_INSTALL", &runtime)
            .env("TRURETURING_REPORT_ROW", &runtime)
            .env("TRURETURING_REPORT_UNIT_ROW", &runtime)
            .env("TRURETURING_REPORT_HASH_STREAM", &runtime)
            .env("TRURETURING_REPORT_INDEX", &runtime)
            .env("TRURETURING_REPORT_OWNERS", &runtime)
            .env("TRURETURING_REPORT_PROJECTIONS", &runtime)
            .env("TRURETURING_REPORT_FACT_INPUTS", &runtime)
            .arg("-B")
            .arg(script);
        match input {
            ReportInput::Selection(selection) => {
                restore
                    .args(["--actions-only", "--report-selection"])
                    .arg(selection.path());
            }
            ReportInput::Published(targets) => {
                restore
                    .arg("--targets-file")
                    .arg(targets)
                    .arg("--with-published")
                    .env("LEAN_MODULE_ACTIONS_CACHE", "0");
            }
            ReportInput::Compilers(targets) => {
                restore
                    .arg("--targets-file")
                    .arg(targets)
                    .arg("--compilers-only")
                    .env("LEAN_MODULE_ACTIONS_CACHE", "1");
                let pull_request = env::var("GITHUB_EVENT_NAME").as_deref() == Ok("pull_request");
                let current_job = env::var("GITHUB_JOB").as_deref() == Ok("current");
                if crate::policy::restore_lake_seeds(pull_request, current_job) {
                    restore.arg("--lake-seed");
                }
            }
        }
        Ok(restore)
    }

    fn run(host: &OsStr, entry: Entry, targets: &[OsString]) -> Result<u8> {
        let root = Path::new(host).canonicalize()?;
        let input = match entry {
            Entry::RestorePrReports => Some(ReportInput::Selection(snapshot_report_selection(
                &targets[0],
            )?)),
            Entry::RestorePublishedReports => Some(ReportInput::Published(root.join(&targets[0]))),
            Entry::RestoreCompilers => Some(ReportInput::Compilers(root.join(&targets[0]))),
            _ => None,
        };
        if let Some(input) = &input {
            if kind(&root.join("Meta/tools-release.json"))?.is_some() {
                require_file(&root.join("Meta/tools-release.json"))?;
                return Ok(exit_status(
                    report_restore_command(&root, input, None)?.status()?,
                ));
            }
        }
        check_host(&root)?;
        let exe = env::current_exe()?.canonicalize()?;
        let package = exe.parent().unwrap();
        let config = reg_config(&root)?;
        let interfaces = interface_tools(&config)?;
        let pin = "reg-workspace.toml";
        let workspace = "trureturing-reg-workspace";
        let tool = "http:trureturing-reg-workspace";
        install_tool(&config, pin, tool)?;
        let workspace = which(&config, pin, tool, workspace)?;

        let (cache, guard) = shared_guard(&root)?;
        let stage = tempfile::Builder::new()
            .prefix(".compiled-judge-runtime-")
            .tempdir_in(cache)?;
        let mut paths = stage_package(package, stage.path(), &entry)?;
        // The workspace owner reads the caller's live locks and writes only to the staged tools tree.
        checked_status(
            command(workspace)
                .arg("prepare")
                .arg(&root)
                .arg(stage.path().join("tools"))
                .env(REG_CONFIG, &config)
                .envs(interfaces.iter().cloned())
                .stdout(Stdio::null()),
            "prepare Reg workspace",
        )?;
        paths.extend(OVERRIDES.map(PathBuf::from));

        let (mut driver, name) = match entry {
            Entry::RestorePrReports | Entry::RestorePublishedReports | Entry::RestoreCompilers => {
                let input = input.as_ref().ok_or("missing report input")?;
                (
                    report_restore_command(&root, input, Some(package))?,
                    "python3",
                )
            }
            Entry::Judge => {
                directories(package, Path::new("managed"), false)?;
                let managed = package.join("managed");
                for file in [
                    "StrataLint.Lean.dll",
                    "StrataLint.Lean.deps.json",
                    "StrataLint.Lean.runtimeconfig.json",
                ] {
                    require_file(&managed.join(file))?;
                }
                (
                    judge_command(
                        &root,
                        &exe,
                        stage.path(),
                        &managed.join("StrataLint.Lean.dll"),
                    )?,
                    DRIVER,
                )
            }
            Entry::Build => {
                let profile = root.join("Meta/lake-build-plan");
                let tool = "http:trureturing-lake-build-plan";
                install_tool(&profile, "mise.toml", tool)?;
                let planner = which(&profile, "mise.toml", tool, PLANNER)?;
                let mut build = command("/bin/bash");
                build
                    .current_dir(&root)
                    .arg(root.join(BUILD_LAUNCHER))
                    .arg("--build")
                    .args(targets)
                    .env("TRURETURING_LAKE_BUILD_PLAN", planner);
                cache_reader(&mut build, package)?;
                (build, "/bin/bash")
            }
            Entry::EnsureCache | Entry::FetchMathlib => {
                let mut cache = command("/bin/bash");
                cache.current_dir(&root);
                if matches!(entry, Entry::EnsureCache) {
                    cache.arg("tools/scripts/worktree/lean-cache-ensure.sh");
                } else {
                    cache.args([
                        "tools/scripts/worktree/lean-cache-run.sh",
                        "lake",
                        "exe",
                        "cache",
                        "get",
                    ]);
                }
                cache_reader(&mut cache, package)?;
                (cache, "/bin/bash")
            }
            Entry::PrepareCache => {
                let mut prepare = command("python3");
                let inputs = if targets.is_empty() {
                    "tools/lean-inspector/build_inputs.py"
                } else {
                    CACHE_INPUTS
                };
                prepare
                    .current_dir(&root)
                    .args(["-B", inputs, "prepare-cache"])
                    .args(targets);
                if !targets.is_empty() {
                    let native = package.join(CACHE_NATIVE);
                    require_file(&native)?;
                    prepare.env("STRATALINT_LEAN_REGENERATION_DRIVER", native);
                }
                cache_reader(&mut prepare, package)?;
                (prepare, "python3")
            }
            Entry::Frozen => {
                let profile = root.join("Meta/frozen-refresh");
                let tool = "http:trureturing-frozen-refresh";
                install_tool(&profile, "mise.toml", tool)?;
                let mut frozen = command(which(&profile, "mise.toml", tool, FROZEN)?);
                frozen.current_dir(&root);
                (frozen, FROZEN)
            }
        };
        driver.env(REG_CONFIG, &config).envs(interfaces);
        install_snapshot(&root, stage.path(), &paths, &guard)?;

        // Keep the shared flock alive if the launcher is killed while its driver
        // is still reading the tools tree. Release by closing, never by unlocking
        // this open file description after it has been inherited.
        let fd = guard.as_raw_fd();
        unsafe {
            driver.pre_exec(move || {
                if libc::fcntl(fd, libc::F_SETFD, 0) == -1 {
                    return Err(io::Error::last_os_error());
                }
                Ok(())
            });
        }
        Ok(match driver.status() {
            Ok(status) => exit_status(status),
            Err(error) => exec_error(name, error),
        })
    }

    pub fn main() -> u8 {
        let mut args = env::args_os();
        let name = args.next().unwrap_or_default();
        let args: Vec<_> = args.collect();
        if Path::new(&name).file_name() == Some(OsStr::new("make")) {
            return make_proxy(&args);
        }
        match args.as_slice() {
            [flag] if flag == "report-archive-checks" => {
                if let Err(error) = crate::archives::run() {
                    eprintln!("report-archive-checks: {error}");
                    return 1;
                }
            }
            [flag] if flag == "report-compose-facts" => {
                if let Err(error) = crate::composition::run() {
                    eprintln!("report-compose-facts: {error}");
                    return 1;
                }
            }
            [flag] if flag == "report-assigned-facts" => {
                if let Err(error) = crate::inputs::assigned() {
                    eprintln!("report-assigned-facts: {error}");
                    return 1;
                }
            }
            [flag] if flag == "report-fact-inputs" => {
                if let Err(error) = crate::inputs::run() {
                    eprintln!("report-fact-inputs: {error}");
                    return 1;
                }
            }
            [flag] if flag == "report-frontiers" => {
                if let Err(error) = crate::frontier::run() {
                    eprintln!("report-frontiers: {error}");
                    return 1;
                }
            }
            [flag] if flag == "--help" => println!(
                "{USAGE}\nJSON commands: report-fact-inputs report-assigned-facts report-frontiers report-compose-facts report-archive-checks report-shard report-conflicts report-traces report-fingerprint report-source report-install report-row report-unit-row report-hash-stream report-index report-owners report-projections"
            ),
            [flag] if flag == "--version" => {
                println!(
                    "trureturing-compiled-judge-runtime {}",
                    env!("CARGO_PKG_VERSION")
                );
            }
            [flag, root, suffix @ ..]
                if flag == "--host-root"
                    && !root.is_empty()
                    && !root.as_bytes().starts_with(b"--") =>
            {
                let requested = match suffix.first().and_then(|arg| arg.to_str()) {
                    Some("build") => Entry::Build,
                    Some("restore-pr-reports") => Entry::RestorePrReports,
                    Some("restore-published-reports") => Entry::RestorePublishedReports,
                    Some("restore-compilers") => Entry::RestoreCompilers,
                    Some("frozen-refresh") => Entry::Frozen,
                    Some("ensure-cache") => Entry::EnsureCache,
                    Some("fetch-mathlib") => Entry::FetchMathlib,
                    Some("prepare-cache") => Entry::PrepareCache,
                    _ => Entry::Judge,
                };
                let regenerate = suffix.get(1).is_some_and(|arg| arg == "--regenerate");
                let Some(selected) = entry(suffix.len(), requested, regenerate) else {
                    eprintln!("{USAGE}");
                    return 2;
                };
                return match run(root, selected, suffix.get(1..).unwrap_or_default()) {
                    Ok(code) => code,
                    Err(error) => {
                        eprintln!("trureturing-compiled-judge-runtime: {error}");
                        1
                    }
                };
            }
            _ => {
                eprintln!("{USAGE}");
                return 2;
            }
        }
        0
    }
}
