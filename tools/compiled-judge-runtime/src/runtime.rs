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
    use crate::policy::{
        accepts_installed_input, entry, needs_registered_inputs, permitted_issuer, select, Action,
        Entry, Observed,
    };
    use sha2::{Digest, Sha256};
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
    const PREPARE: &str = "trureturing-report-prepare";
    const FROZEN: &str = "trureturing-frozen-refresh";
    const USAGE: &str =
        "Usage: trureturing-compiled-judge-runtime --host-root HOST [frozen-refresh | prepare ROOTS | prepare-full]";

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

    fn check_host(root: &Path, selected: &Entry) -> Result<bool> {
        let pin = if directories(root, Path::new("Meta"), false)? {
            kind(&root.join("Meta/tools-release.json"))?
        } else {
            None
        };
        if !permitted_issuer(
            selected,
            pin.is_some(),
            pin.is_some_and(|kind| kind.is_file()),
        ) {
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
        Ok(pin.is_some())
    }

    fn installed_archive(root: &Path) -> Result<bool> {
        if !directories(root, Path::new("tools"), false)? {
            return Ok(false);
        }
        let stamp = root.join("tools/.release-sha256");
        let Some(stamp_kind) = kind(&stamp)? else {
            return Ok(false);
        };
        if !stamp_kind.is_file() {
            return Err("expected a regular installed archive stamp".into());
        }
        let pin: serde_json::Value =
            serde_json::from_slice(&fs::read(root.join("Meta/tools-release.json"))?)?;
        let issued = pin["sha256"].as_str().filter(|value| {
            value.len() == 64
                && value
                    .bytes()
                    .all(|byte| byte.is_ascii_hexdigit() && !byte.is_ascii_uppercase())
        });
        if issued != Some(fs::read_to_string(&stamp)?.trim()) {
            return Err(
                "the installed tools archive does not match Meta/tools-release.json".into(),
            );
        }
        Ok(true)
    }

    // Installed Tools releases can carry newer contents at these registered paths.
    fn installed_digest(relative: &Path) -> Option<&'static str> {
        match relative.to_str()? {
            "tools/StrataLint.Engine/AssemblyInfo.cs" => {
                Some("d4785c558a99ecd7f24709619a6fb24710271b56cc60d68157cd2c1b656fe982")
            }
            "tools/StrataLint.Engine/RepositoryIo/RegisteredCheckMaterials.cs" => {
                Some("45538c79947ea36f37a269e9f98275e8f274df6b01320cde8716591b957ca9cb")
            }
            "tools/StrataLint.Engine/Snapshot/RawLeanReportArtifact.cs" => {
                Some("06a03a542734c8de67b7442a1a31a05cc30653723e3102b03fc42f0099d51423")
            }
            "tools/StrataLint.Lean/Lean/LeanArchiveFetch.cs" => {
                Some("7bedca65bb2185becd107c53d65c0dd1670c67841190696faa1dfb850406b11d")
            }
            "tools/Trureturing.Truth/StructuredCanonicalWriter.cs" => {
                Some("e6670d241abbbbe8fa9813c1470ec33923bc0927a2ed4c19b38f6f89c8dfaa3e")
            }
            "tools/lean-inspector/build_inputs.py" => {
                Some("2986240c9c3f5341473db968e64466e9602c3cf7844bb970a08e1479e21e6e4a")
            }
            "tools/scripts/report/lean-report-input.sh" => {
                Some("ed209a44193eaf52c0a2ebad341a35e63c298924a15b3e922e4cdaddf08b1cfd")
            }
            "tools/scripts/worktree/lean_artifact_inventory.py" => {
                Some("0497154dab41657f56f43e509ee2469b3af05f27351beb70d10f2eea8cff5f5f")
            }
            _ => None,
        }
    }

    fn compatible_input(
        root: &Path,
        relative: &Path,
        expected: Option<&Path>,
        digest: &str,
    ) -> Result<bool> {
        let actual = root.join(relative);
        let Some(expected) = expected else {
            return Ok(false);
        };
        if !kind(&actual)?.is_some_and(|kind| kind.is_file())
            || !same_executable_mode(
                fs::metadata(expected)?.permissions().mode(),
                fs::metadata(&actual)?.permissions().mode(),
            )
        {
            return Ok(false);
        }
        Ok(format!("{:x}", Sha256::digest(fs::read(actual)?)) == digest)
    }

    fn command(program: impl AsRef<OsStr>) -> Command {
        let mut command = Command::new(program);
        command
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

    fn stage_package(package: &Path, stage: &Path, selected: &Entry) -> Result<Vec<PathBuf>> {
        if fs::read(package.join("runtime-files.txt"))? != RUNTIME_FILES.as_bytes() {
            return Err("package source manifest differs from the runtime executable".into());
        }
        let mut paths = Vec::new();
        let registered_inputs = if needs_registered_inputs(selected) {
            FROZEN_INPUTS
        } else {
            ""
        };
        for name in RUNTIME_FILES
            .lines()
            .chain(registered_inputs.lines())
            .filter(|name| name.starts_with("tools/"))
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

    fn activation_plan(
        root: &Path,
        stage: &Path,
        paths: &[PathBuf],
        entry: &Entry,
    ) -> Result<Vec<PathBuf>> {
        let pin = check_host(root, entry)?;
        let installed = pin && installed_archive(root)?;
        let tracked = tracked_paths(root)?;
        let mut additions = Vec::new();
        for path in paths {
            let candidate = stage.join(path);
            let expected = match kind(&candidate)? {
                Some(kind) if kind.is_file() => Some(candidate.as_path()),
                None if OVERRIDES.contains(&path.to_str().unwrap_or_default()) => None,
                _ => return Err(format!("invalid staged input at {}", candidate.display()).into()),
            };
            let mut observed = observation(root, path, expected)?;
            if matches!(observed, Observed::Occupied) {
                if let Some(digest) = installed_digest(path) {
                    if accepts_installed_input(entry, installed, true)
                        && compatible_input(root, path, expected, digest)?
                    {
                        observed = Observed::Matching;
                    }
                }
            }
            let indexed = matches!(observed, Observed::Absent)
                && tracked
                    .iter()
                    .any(|entry| path.starts_with(entry) || entry.starts_with(path));
            match select(expected.is_some(), observed, indexed) {
                Action::Keep => {}
                Action::Add if installed => {
                    return Err(format!(
                        "installed report workspace input is missing: {}",
                        root.join(path).display()
                    )
                    .into());
                }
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

    fn install_snapshot(
        root: &Path,
        stage: &Path,
        paths: &[PathBuf],
        guard: &File,
        entry: &Entry,
    ) -> Result<()> {
        guard.lock_shared()?;
        if activation_plan(root, stage, paths, entry)?.is_empty() {
            return Ok(());
        }

        guard.unlock()?;
        guard.lock()?;
        for path in activation_plan(root, stage, paths, entry)? {
            directories(root, path.parent().unwrap(), true)?;
            let destination = root.join(&path);
            // Linking a complete staged file is atomic and cannot replace a destination.
            fs::hard_link(stage.join(&path), &destination)
                .map_err(|error| format!("install {}: {error}", destination.display()))?;
        }

        // flock mode conversion need not be atomic. Revalidate under the read lock.
        guard.unlock()?;
        guard.lock_shared()?;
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

    fn pinned_driver(
        root: &Path,
        directory: &str,
        tool: &str,
        executable: &str,
    ) -> Result<Command> {
        let profile = root.join(directory);
        install_tool(&profile, "mise.toml", tool)?;
        let mut driver = command(which(&profile, "mise.toml", tool, executable)?);
        driver.current_dir(root);
        Ok(driver)
    }

    fn run(host: &OsStr, entry: Entry, roots: Option<&OsString>) -> Result<u8> {
        let root = Path::new(host).canonicalize()?;
        check_host(&root, &entry)?;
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
            Entry::Frozen => (
                pinned_driver(
                    &root,
                    "Meta/frozen-refresh",
                    "http:trureturing-frozen-refresh",
                    FROZEN,
                )?,
                FROZEN,
            ),
            Entry::Prepare | Entry::PrepareFull => {
                let mut prepare = pinned_driver(
                    &root,
                    "Meta/report-prepare",
                    "http:trureturing-report-prepare",
                    PREPARE,
                )?;
                if matches!(entry, Entry::PrepareFull) {
                    prepare.arg("--full");
                } else {
                    prepare
                        .arg("--targets")
                        .arg(roots.ok_or("missing explicit report roots")?);
                }
                if env::var_os("STRATALINT_LEAN_PRODUCER_DLL").is_none_or(|value| value.is_empty())
                {
                    directories(package, Path::new("managed"), false)?;
                    let producer = package.join("managed/StrataLint.Lean.dll");
                    require_file(&producer)?;
                    prepare.env("STRATALINT_LEAN_PRODUCER_DLL", producer);
                }
                (prepare, PREPARE)
            }
        };
        driver.env(REG_CONFIG, &config).envs(interfaces);
        install_snapshot(&root, stage.path(), &paths, &guard, &entry)?;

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
                let requested = match suffix.first().map(|arg| arg.as_bytes()) {
                    Some(b"frozen-refresh") => Some(Entry::Frozen),
                    Some(b"prepare-full") => Some(Entry::PrepareFull),
                    Some(b"prepare") => Some(Entry::Prepare),
                    _ => None,
                };
                let has_roots = suffix.get(1).is_some_and(|roots| !roots.is_empty());
                let Some(selected) = entry(suffix.len(), requested, has_roots) else {
                    eprintln!("{USAGE}");
                    return 2;
                };
                return match run(root, selected, suffix.get(1)) {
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
