#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Archive and host retain their own permission masks. Only execute bits affect dispatch.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == ((expected & 0o111u32) == (actual & 0o111u32))))]
fn same_executable_mode(expected: u32, actual: u32) -> bool {
    (expected & 0o111) == (actual & 0o111)
}

#[cfg(verus_keep_ghost)]
#[path = "runtime/native/frozen.rs"]
mod frozen;
#[cfg(verus_keep_ghost)]
#[path = "runtime/native/inventory.rs"]
mod inventory;
#[cfg(verus_keep_ghost)]
#[path = "runtime/native/prebuilt.rs"]
mod prebuilt;
#[cfg(verus_keep_ghost)]
#[path = "runtime/native/public_build.rs"]
mod public_build;

#[cfg(not(verus_keep_ghost))]
pub use native::main;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::same_executable_mode;
    use crate::policy::{
        accepts_archive, entry, host_route, needs_report_inputs, scoped_mathlib, select, Action,
        Entry, HostRoute, Observed,
    };
    use std::env;
    use std::ffi::{OsStr, OsString};
    use std::fs::{self, File, FileType, OpenOptions};
    use std::io;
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
    const CACHE_LAUNCHER: &str = "tools/scripts/worktree/lean-cache-run.sh";
    const READER_GIT: &str = "STRATALINT_LEAN_READER_GIT";
    const GIT_ADAPTER: &str = "tools/scripts/worktree/lean-git/git";
    const ISSUER: &str = "Meta/tools-release.json";
    const ARCHIVE_STAMP: &str = "tools/.release-sha256";
    const CACHE_INPUTS: &str = "tools/lean-inspector/cache_prepare_inputs.py";
    const CACHE_NATIVE: &str = "tools/lean-inspector/cache_prepare_native.py";
    const ARCHIVE_INPUTS: &str = include_str!("../archive-inputs.txt");
    const PLANNER: &str = "trureturing-lake-build-plan";
    const USAGE: &str =
        "Usage: trureturing-compiled-judge-runtime --host-root HOST [frozen-refresh | build [TARGET ...] | read-dependencies REQUEST_DIR | read-frozen-dependencies REQUEST OUTPUT | prepare-cache [--regenerate] | ensure-cache | fetch-mathlib | fetch-mathlib-roots ROOT ...]";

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

    fn check_host(root: &Path, entry: &Entry) -> Result<HostRoute> {
        let issuer =
            directories(root, Path::new("Meta"), false)? && kind(&root.join(ISSUER))?.is_some();
        let archive = if issuer && accepts_archive(entry) {
            require_file(&root.join(ISSUER))?;
            directories(root, Path::new("tools"), false)?
                && kind(&root.join(ARCHIVE_STAMP))?.is_some()
        } else {
            false
        };
        let route = host_route(entry, issuer, archive);
        if matches!(route, HostRoute::Refuse) {
            if matches!(entry, Entry::EnsureCache) {
                return Err("missing installed Tools archive stamp for ensure-cache".into());
            }
            if matches!(entry, Entry::Build | Entry::ReadDependencies) {
                return Err("missing installed Tools archive stamp for build".into());
            }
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
        Ok(route)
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
        let archive_inputs = if matches!(entry, Entry::EnsureCache) {
            ARCHIVE_INPUTS
        } else {
            ""
        };
        for name in RUNTIME_FILES
            .lines()
            .chain(frozen_inputs.lines())
            .filter(|name| name.starts_with("tools/"))
            .chain(matches!(entry, Entry::PrepareCache).then_some(CACHE_INPUTS))
            .chain(archive_inputs.lines())
        {
            let relative = Path::new(name);
            let parent = relative.parent().unwrap();
            // Other selected runtimes still share this host installation. Keep
            // their registered copies while the managed fetch reads its package.
            let input = if matches!(
                name,
                "tools/scripts/worktree/lean_generation_facets.py"
                    | "tools/scripts/worktree/lean_artifact_inventory.py"
            ) {
                Path::new("workspace").join(relative)
            } else {
                relative.to_owned()
            };
            let source = package.join(&input);
            directories(package, input.parent().unwrap(), false)?;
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

    fn activation_plan(
        root: &Path,
        stage: &Path,
        paths: &[PathBuf],
        entry: &Entry,
    ) -> Result<Vec<PathBuf>> {
        if !matches!(check_host(root, entry)?, HostRoute::Snapshot) {
            return Err(
                "the host tools archive became active during cache activation; retry".into(),
            );
        }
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

    fn read_guard(guard: &File, entry: &Entry) -> Result<()> {
        if accepts_archive(entry) {
            guard.try_lock_shared().map_err(|error| {
                format!("tools installation guard is busy or unavailable: {error}")
            })?;
        } else {
            guard.lock_shared()?;
        }
        Ok(())
    }

    fn install_snapshot(
        root: &Path,
        stage: &Path,
        paths: &[PathBuf],
        guard: &File,
        entry: &Entry,
    ) -> Result<()> {
        read_guard(guard, entry)?;
        if activation_plan(root, stage, paths, entry)?.is_empty() {
            return Ok(());
        }

        guard.unlock()?;
        if scoped_mathlib(entry) {
            guard.try_lock().map_err(|error| {
                format!("tools installation guard is busy or unavailable: {error}")
            })?;
        } else {
            guard.lock()?;
        }
        for path in activation_plan(root, stage, paths, entry)? {
            directories(root, path.parent().unwrap(), true)?;
            let destination = root.join(&path);
            // Linking a complete staged file is atomic and cannot replace a destination.
            fs::hard_link(stage.join(&path), &destination)
                .map_err(|error| format!("install {}: {error}", destination.display()))?;
        }

        // flock mode conversion need not be atomic. Revalidate under the read lock.
        guard.unlock()?;
        read_guard(guard, entry)?;
        if !activation_plan(root, stage, paths, entry)?.is_empty() {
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

    fn explicit_mathlib_root(target: &OsStr) -> bool {
        let Some(target) = target.to_str() else {
            return false;
        };
        if target == "Mathlib" {
            return true;
        }
        target.strip_prefix("Mathlib.").is_some_and(|suffix| {
            suffix.split('.').all(|part| {
                !part.is_empty()
                    && part
                        .chars()
                        .all(|c| c.is_alphanumeric() || c == '_' || c == '\'')
            })
        })
    }

    fn cache_reader(driver: &mut Command, package: &Path) -> Result<()> {
        if env::var_os("STRATALINT_LEAN_PRODUCER_DLL").is_none_or(|value| value.is_empty()) {
            let dll = package.join("managed/StrataLint.Lean.dll");
            require_file(&dll)?;
            driver.env("STRATALINT_LEAN_PRODUCER_DLL", dll);
        }
        Ok(())
    }

    fn mathlib_command(root: &Path, targets: &[OsString]) -> Command {
        let mut cache = command("/bin/bash");
        cache
            .current_dir(root)
            .arg(root.join(CACHE_LAUNCHER))
            .args(["lake", "exe", "cache", "get"])
            .args(targets);
        cache
    }

    fn installed_archive(root: &Path) -> Result<()> {
        let stamp = root.join(ARCHIVE_STAMP);
        require_file(&stamp)?;
        let pin: serde_json::Value = serde_json::from_reader(File::open(root.join(ISSUER))?)?;
        let digest = pin["sha256"]
            .as_str()
            .filter(|digest| {
                digest.len() == 64
                    && digest
                        .bytes()
                        .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
            })
            .ok_or("invalid SHA-256 in Meta/tools-release.json")?;
        if fs::read_to_string(&stamp)?.trim() != digest {
            return Err(
                "the installed tools archive does not match Meta/tools-release.json".into(),
            );
        }
        Ok(())
    }

    fn installed_mathlib(
        root: &Path,
        package: &Path,
        targets: &[OsString],
        guard: &File,
    ) -> Result<u8> {
        installed_archive(root)?;
        let mut reader = lake_reader(root, package)?;
        reader
            .args(["--", "lake", "exe", "cache", "get"])
            .args(targets);
        Ok(run_driver(&mut reader, "dotnet", guard))
    }

    fn managed_reader(root: &Path, package: &Path) -> Result<Command> {
        let adapter = package.join(GIT_ADAPTER);
        require_file(&adapter)?;
        if fs::metadata(&adapter)?.permissions().mode() & 0o111 == 0 {
            return Err(format!(
                "reader Git adapter is not executable: {}",
                adapter.display()
            )
            .into());
        }
        let path = env::var_os("PATH").unwrap_or_else(|| "/usr/bin:/bin".into());
        let native_git = match env::var_os(READER_GIT).filter(|path| !path.is_empty()) {
            Some(path) => PathBuf::from(path),
            None => env::split_paths(&path)
                .map(|path| root.join(path).join("git"))
                .find(|git| {
                    fs::metadata(git)
                        .is_ok_and(|info| info.is_file() && info.permissions().mode() & 0o111 != 0)
                })
                .ok_or("git is required")?,
        };
        let reader_path = env::join_paths(
            std::iter::once(adapter.parent().unwrap().to_owned()).chain(env::split_paths(&path)),
        )?;
        let count = env::var("GIT_CONFIG_COUNT").or_else(|error| match error {
            env::VarError::NotPresent => Ok(String::from("0")),
            error => Err(error),
        })?;
        let index = count
            .parse::<i32>()
            .ok()
            .filter(|_| count.bytes().all(|byte| byte.is_ascii_digit()))
            .filter(|count| *count < i32::MAX)
            .ok_or("invalid GIT_CONFIG_COUNT")?;
        let dll = env::var_os("STRATALINT_LEAN_PRODUCER_DLL")
            .filter(|dll| !dll.is_empty())
            .map(PathBuf::from);
        let dll = match dll {
            Some(dll) => {
                if !dll.is_absolute() || !dll.is_file() {
                    return Err("candidate producer DLL is absent".into());
                }
                dll
            }
            None => {
                let managed = package.join("managed");
                for file in [
                    "StrataLint.Lean.dll",
                    "StrataLint.Lean.deps.json",
                    "StrataLint.Lean.runtimeconfig.json",
                ] {
                    require_file(&managed.join(file))?;
                }
                managed.join("StrataLint.Lean.dll")
            }
        };

        let config = reg_config(root)?;
        let interfaces = interface_tools(&config)?;
        install_tool(
            &config,
            "reg-workspace.toml",
            "http:trureturing-reg-workspace",
        )?;
        let mut reader = command("dotnet");
        reader
            .current_dir(root)
            .env(REG_CONFIG, config)
            .envs(interfaces)
            .env("FULL_BUILD", "0")
            .env("PATH", reader_path)
            .env(READER_GIT, native_git)
            .env("STRATALINT_LEAN_PRODUCER_DLL", &dll)
            .env(format!("GIT_CONFIG_KEY_{index}"), "diff.autoRefreshIndex")
            .env(format!("GIT_CONFIG_VALUE_{index}"), "false")
            .env("GIT_CONFIG_COUNT", (index + 1).to_string())
            .arg(&dll)
            .arg("with-cache-reader");
        Ok(reader)
    }

    fn lake_reader(root: &Path, package: &Path) -> Result<Command> {
        let mut reader = managed_reader(root, package)?;
        if let Some(donor) =
            env::var_os("STRATALINT_LEAN_CACHE_DONOR_REPOSITORY").filter(|path| !path.is_empty())
        {
            reader.arg("--donor-repository").arg(donor);
        }
        Ok(reader)
    }

    mod frozen;
    mod inventory;
    mod prebuilt;
    mod public_build;

    fn read_dependencies(root: &Path, package: &Path, request: &OsStr, guard: &File) -> Result<u8> {
        let dir = Path::new(request);
        if dir.parent() != Some(Path::new(""))
            || !request.as_bytes().starts_with(b"compiled-dependencies-")
        {
            return Err("expected the name of a compiled-dependencies request directory".into());
        }
        let relative = Path::new(".lake").join(dir);
        directories(root, &relative, false)?;
        let input = root.join(&relative).join("request.json");
        let output = root.join(&relative).join("raw.json");
        require_file(&input)?;
        if kind(&output)?.is_some() {
            return Err("dependency readout destination already exists".into());
        }
        let bin = Path::new(".lake/build/lean-inspector/producer/bin");
        directories(root, bin, false)?;
        let program = root.join(bin).join("dependencyReadout");
        require_file(&program)?;
        let mut reader = lake_reader(root, package)?;
        reader
            .args(["--", "lake", "-d", "tools/lean-inspector-reg", "env"])
            .arg(program)
            .arg(input)
            .arg(output);
        Ok(run_driver(&mut reader, "dotnet", guard))
    }

    fn ensure_command(root: &Path, package: &Path, installed: bool) -> Result<Command> {
        let dll = env::var_os("STRATALINT_LEAN_PRODUCER_DLL")
            .filter(|p| !p.is_empty())
            .map(PathBuf::from)
            .unwrap_or_else(|| package.join("managed/StrataLint.Lean.dll"));
        require_file(&dll)?;
        let mut driver = command("dotnet");
        driver
            .current_dir(root)
            .env("STRATALINT_LEAN_PRODUCER_DLL", &dll)
            .arg(&dll)
            .arg("ensure-cache");
        if let Some(donor) =
            env::var_os("STRATALINT_LEAN_CACHE_DONOR_REPOSITORY").filter(|p| !p.is_empty())
        {
            driver.arg("--donor-repository").arg(donor);
        }
        if env::var_os("LEAN_CACHE_RESTORE_DEPENDENCIES").as_deref() == Some(OsStr::new("1")) {
            driver.arg("--restore-dependencies");
        }
        // Only a staged snapshot has the runtime's exact Inspector manifest.
        if !installed {
            driver
                .env("TRURETURING_CACHE_RUNTIME_HOST", root)
                .env("TRURETURING_CACHE_RUNTIME_PACKAGE", package)
                .env("TRURETURING_CACHE_RUNTIME_FILES", RUNTIME_FILES);
        }
        if let Some(parent) =
            env::var_os("TRURETURING_MAINTENANCE_RUN_ID").filter(|id| !id.is_empty())
        {
            driver.env("TRURETURING_MAINTENANCE_PARENT_RUN_ID", parent);
        }
        driver
            .env_remove("TRURETURING_MAINTENANCE_RUN_ID")
            .env("TRURETURING_MAINTENANCE_SCRIPT", "lean-cache-ensure")
            .env("TRURETURING_MAINTENANCE_REPOSITORY", root);
        Ok(driver)
    }

    fn run(host: &OsStr, entry: Entry, targets: &[OsString]) -> Result<u8> {
        let root = Path::new(host).canonicalize()?;
        // Measurements consume the report's prepared workspace. Never activate a new one.
        if matches!(entry, Entry::ReadFrozen) {
            return frozen::read(&root, &targets[0], &targets[1]);
        }
        if !accepts_archive(&entry) {
            check_host(&root, &entry)?;
        }
        let exe = env::current_exe()?.canonicalize()?;
        let package = exe.parent().unwrap();
        let (cache, guard) = shared_guard(&root)?;
        if accepts_archive(&entry) {
            // Read the issuer and installed stamp under the same guard as the launcher.
            read_guard(&guard, &entry)?;
            if matches!(check_host(&root, &entry)?, HostRoute::InstalledArchive) {
                if matches!(entry, Entry::Build | Entry::ReadDependencies) {
                    installed_archive(&root)?;
                    if matches!(entry, Entry::ReadDependencies) {
                        return read_dependencies(&root, package, &targets[0], &guard);
                    }
                    return public_build::run(&root, package, targets, &guard);
                }
                if matches!(entry, Entry::EnsureCache) {
                    installed_archive(&root)?;
                    let config = reg_config(&root)?;
                    let mut reader = ensure_command(&root, package, true)?;
                    reader
                        .env(REG_CONFIG, &config)
                        .envs(interface_tools(&config)?);
                    return Ok(run_driver(&mut reader, "dotnet", &guard));
                }
                return installed_mathlib(&root, package, targets, &guard);
            }
            guard.unlock()?;
        }
        let config = reg_config(&root)?;
        let interfaces = interface_tools(&config)?;
        let pin = "reg-workspace.toml";
        let workspace = "trureturing-reg-workspace";
        let tool = "http:trureturing-reg-workspace";
        install_tool(&config, pin, tool)?;
        let workspace = which(&config, pin, tool, workspace)?;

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
            Entry::ReadFrozen => unreachable!("measurement never stages a runtime snapshot"),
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
            Entry::Build | Entry::ReadDependencies => {
                install_snapshot(&root, stage.path(), &paths, &guard, &entry)?;
                if matches!(entry, Entry::ReadDependencies) {
                    return read_dependencies(&root, package, &targets[0], &guard);
                }
                return public_build::run(&root, package, targets, &guard);
            }
            Entry::EnsureCache => (ensure_command(&root, package, false)?, "dotnet"),
            Entry::FetchMathlib | Entry::FetchMathlibRoots => {
                let mut cache = mathlib_command(&root, targets);
                if scoped_mathlib(&entry) {
                    cache.env("FULL_BUILD", "0");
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
        install_snapshot(&root, stage.path(), &paths, &guard, &entry)?;
        Ok(run_driver(&mut driver, name, &guard))
    }

    fn inherit_guard(driver: &mut Command, guard: &File) {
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
    }

    fn run_driver(driver: &mut Command, name: &str, guard: &File) -> u8 {
        inherit_guard(driver, guard);
        match driver.status() {
            Ok(status) => exit_status(status),
            Err(error) => exec_error(name, error),
        }
    }

    pub fn main() -> u8 {
        let mut args = env::args_os();
        let name = args.next().unwrap_or_default();
        let args: Vec<_> = args.collect();
        if Path::new(&name).file_name() == Some(OsStr::new("make")) {
            return make_proxy(&args);
        }
        if Path::new(&name).file_name() == Some(OsStr::new("git")) {
            return inventory::git(&args).unwrap_or_else(|error| {
                eprintln!("prebuilt interface Git: {error}");
                2
            });
        }
        if Path::new(&name).file_name() == Some(OsStr::new("lake")) {
            return inventory::lake(&args).unwrap_or_else(|error| {
                eprintln!("prebuilt interface Lake: {error}");
                1
            });
        }
        match args.as_slice() {
            [flag, input, output] if flag == "--frozen-lake" => {
                return frozen::lake(input, output).unwrap_or_else(|error| {
                    eprintln!("prebuilt Lake workspace: {error}");
                    1
                });
            }
            [flag] if flag == "--help" => println!("{USAGE}"),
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
                    Some("read-dependencies") => Entry::ReadDependencies,
                    Some("read-frozen-dependencies") => Entry::ReadFrozen,
                    Some("frozen-refresh") => Entry::Frozen,
                    Some("ensure-cache") => Entry::EnsureCache,
                    Some("fetch-mathlib") => Entry::FetchMathlib,
                    Some("fetch-mathlib-roots") => Entry::FetchMathlibRoots,
                    Some("prepare-cache") => Entry::PrepareCache,
                    _ => Entry::Judge,
                };
                let regenerate = suffix.get(1).is_some_and(|arg| arg == "--regenerate");
                let Some(selected) = entry(suffix.len(), requested, regenerate) else {
                    eprintln!("{USAGE}");
                    return 2;
                };
                let targets = suffix.get(1..).unwrap_or_default();
                if matches!(selected, Entry::EnsureCache) {
                    if env::var_os("FULL_BUILD").as_deref() != Some(OsStr::new("1")) {
                        eprintln!("lean-cache-ensure requires explicit FULL_BUILD=1");
                        return 2;
                    }
                    if !matches!(
                        env::var_os("LEAN_CACHE_RESTORE_DEPENDENCIES")
                            .as_deref()
                            .map(OsStr::as_bytes),
                        None | Some(b"" | b"0" | b"1")
                    ) {
                        eprintln!("lean-cache-ensure: RESTORE_DEPENDENCIES must be 0 or 1");
                        return 2;
                    }
                    if let Some(path) =
                        env::var_os("STRATALINT_LEAN_PRODUCER_DLL").filter(|p| !p.is_empty())
                    {
                        let path = Path::new(&path);
                        if !path.is_absolute() || !path.is_file() {
                            eprintln!("lean-cache-ensure: STRATALINT_LEAN_PRODUCER_DLL must be an existing absolute path");
                            return 2;
                        }
                    }
                }
                if matches!(selected, Entry::FetchMathlibRoots)
                    && !targets.iter().all(|target| explicit_mathlib_root(target))
                {
                    eprintln!("fetch-mathlib-roots: expected explicit Mathlib module roots");
                    return 2;
                }
                return match run(root, selected, targets) {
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
