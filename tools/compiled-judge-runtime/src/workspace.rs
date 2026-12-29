#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub enum Observed {
    Absent,
    Matching,
    Occupied,
}

pub enum Action {
    Keep,
    Add,
    Refuse,
}

/// An indexed path can be used as-is. Missing indexed paths are left to Git.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == Action::Add) <==> (wanted && observed == Observed::Absent && !indexed),
    (result == Action::Keep) <==> (
        (wanted && observed == Observed::Matching) ||
        (!wanted && observed == Observed::Absent)
    ),
    observed == Observed::Occupied ==> result == Action::Refuse,
))]
pub fn select(wanted: bool, observed: Observed, indexed: bool) -> Action {
    match observed {
        Observed::Absent if !wanted => Action::Keep,
        Observed::Absent if !indexed => Action::Add,
        Observed::Matching if wanted => Action::Keep,
        _ => Action::Refuse,
    }
}

/// Archive and host retain their own permission masks. Only execute bits affect dispatch.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == ((expected & 0o111u32) == (actual & 0o111u32))))]
fn same_executable_mode(expected: u32, actual: u32) -> bool {
    (expected & 0o111) == (actual & 0o111)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    (found && r == 126) || (!found && r == 127)
))]
fn launch_failure(found: bool) -> u8 {
    if found {
        126
    } else {
        127
    }
}

// POSIX wait reports either a normal exit code or a terminating signal.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    code.is_some() ==> r == code.unwrap(),
    code.is_none() && signal < 128 ==> r == 128 + signal as int,
    code.is_none() && signal >= 128 ==> r == 128,
))]
fn child_status(code: Option<u8>, signal: u8) -> u8 {
    match code {
        Some(value) => value,
        None if signal < 128 => 128 + signal,
        None => 128,
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod native {
    use super::{same_executable_mode, select, Action, Observed};
    use std::env;
    use std::ffi::{OsStr, OsString};
    use std::fs::{self, File, FileType, OpenOptions};
    use std::io;
    use std::os::fd::AsRawFd;
    use std::os::unix::ffi::{OsStrExt, OsStringExt};
    use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};
    use std::os::unix::process::{CommandExt, ExitStatusExt};
    use std::path::{Path, PathBuf};
    use std::process::{Command, ExitStatus, Stdio};

    pub(crate) type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    pub(crate) const RUNTIME_FILES: &str = include_str!("../runtime-files.txt");
    pub(crate) const REG_CONFIG: &str = "TRURETURING_REG_CONFIG_DIR";
    const REG_TOOLS: [(&str, &str); 2] = [
        (
            "TRURETURING_INTERFACE_INVENTORY",
            "trureturing-interface-inventory",
        ),
        ("TRURETURING_REG_MANIFEST", "trureturing-reg-manifest"),
    ];
    pub(crate) const MARKER: &str = "TRURETURING_COMPILED_JUDGE_RUNTIME";
    pub(crate) const MAKE_ROOT: &str = "_TRURETURING_COMPILED_JUDGE_MAKE_ROOT";
    pub(crate) const MAKE_PATH: &str = "_TRURETURING_COMPILED_JUDGE_MAKE_PATH";
    pub(crate) const OVERRIDES: [&str; 3] = [
        "tools/lean-inspector/.lake/package-overrides.json",
        "tools/lean-inspector-reg/.lake/package-overrides.json",
        "tools/lean-inspector-interface/.lake/package-overrides.json",
    ];
    pub(crate) const CACHE_LAUNCHER: &str = "tools/scripts/worktree/lean-cache-run.sh";
    pub(crate) const GIT_ADAPTER: &str = "tools/scripts/worktree/lean-git/git";
    pub(crate) const ISSUER: &str = "Meta/tools-release.json";
    pub(crate) const ARCHIVE_STAMP: &str = "tools/.release-sha256";

    pub(crate) fn kind(path: &Path) -> io::Result<Option<FileType>> {
        match fs::symlink_metadata(path) {
            Ok(info) => Ok(Some(info.file_type())),
            Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(None),
            Err(error) => Err(io::Error::new(
                error.kind(),
                format!("{}: {error}", path.display()),
            )),
        }
    }

    pub(crate) fn require_file(path: &Path) -> Result<()> {
        if !kind(path)?.is_some_and(|kind| kind.is_file()) {
            return Err(format!("expected a regular file at {}", path.display()).into());
        }
        Ok(())
    }

    // Walk owned path components without following symlinks. Unrelated host files
    // are outside these paths and do not participate in admission.
    pub(crate) fn directories(root: &Path, relative: &Path, create: bool) -> Result<bool> {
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

    pub(crate) fn host_inputs(root: &Path) -> Result<()> {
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

    // execvp may silently hand a malformed executable to /bin/sh. Use the
    // kernel's execve decision for Lake and the private Reg preparation.
    // Command still owns cwd, stdio, the process group and guard inheritance.
    pub(crate) fn spawn_group(cmd: &mut Command) -> io::Result<std::process::Child> {
        use std::collections::BTreeMap;
        use std::ffi::CString;
        let program = cmd.get_program();
        let args = std::iter::once(program)
            .chain(cmd.get_args())
            .map(|s| CString::new(s.as_bytes()))
            .collect::<std::result::Result<Vec<_>, _>>()?;
        let mut vars: BTreeMap<_, _> = env::vars_os().collect();
        for (key, value) in cmd.get_envs() {
            match value {
                Some(v) => {
                    vars.insert(key.to_owned(), v.to_owned());
                }
                None => {
                    vars.remove(key);
                }
            }
        }
        let paths = if Path::new(program).is_absolute() {
            vec![args[0].clone()]
        } else {
            let path = vars
                .get(OsStr::new("PATH"))
                .map(OsString::as_os_str)
                .unwrap_or(OsStr::new("/usr/bin:/bin"));
            env::split_paths(path)
                .map(|d| CString::new(d.join(program).as_os_str().as_bytes()))
                .collect::<std::result::Result<Vec<_>, _>>()?
        };
        let envp = vars
            .into_iter()
            .map(|(mut key, value)| {
                key.push("=");
                key.push(value);
                CString::new(key.as_bytes())
            })
            .collect::<std::result::Result<Vec<_>, _>>()?;
        // All allocations precede fork. The owned strings remain live until
        // execve replaces the image or returns an error to Command::spawn.
        let addresses = |v: &[CString]| {
            v.iter()
                .map(|s| s.as_ptr().expose_provenance())
                .chain([0])
                .collect::<Vec<_>>()
        };
        let argv = addresses(&args);
        let environ = addresses(&envp);
        // SAFETY: Unix pointer-sized addresses refer to immutable, owned C
        // strings. Both lists are null-terminated. Only execve and errno
        // inspection run after fork. Never fall through to execvp.
        unsafe {
            cmd.process_group(0).pre_exec(move || {
                let _keep_alive = (&args, &envp);
                let mut failure = libc::ENOENT;
                for path in &paths {
                    libc::execve(path.as_ptr(), argv.as_ptr().cast(), environ.as_ptr().cast());
                    let error = io::Error::last_os_error();
                    match error.raw_os_error() {
                        Some(libc::ENOENT | libc::ENOTDIR) => (),
                        Some(libc::EACCES) => failure = libc::EACCES,
                        _ => return Err(error),
                    }
                }
                Err(io::Error::from_raw_os_error(failure))
            });
        }
        cmd.spawn()
    }

    #[cfg(target_os = "macos")]
    fn only_leader(pid: i32) -> bool {
        const PROC_PGRP_ONLY: u32 = 2;
        let mut members = [0i32; 2];
        // SAFETY: libproc writes at most the size of this two-pid buffer.
        let bytes = unsafe {
            libc::proc_listpids(
                PROC_PGRP_ONLY,
                pid as u32,
                members.as_mut_ptr().cast(),
                std::mem::size_of_val(&members) as i32,
            )
        };
        bytes == std::mem::size_of::<i32>() as i32 && members[0] == pid
    }

    pub(crate) fn group_exited(child: &std::process::Child) -> io::Result<bool> {
        use rustix::process::{waitid, Pid, WaitId, WaitIdOptions};
        let flags = WaitIdOptions::EXITED | WaitIdOptions::NOHANG | WaitIdOptions::NOWAIT;
        match waitid(WaitId::Pid(Pid::from_child(child)), flags) {
            Ok(value) => Ok(value.is_some()),
            Err(rustix::io::Errno::INTR) => Ok(false),
            Err(e) => Err(e.into()),
        }
    }

    // Only for an unreaped group leader returned by spawn_group.
    pub(crate) fn finish_group(child: &mut std::process::Child) -> io::Result<ExitStatus> {
        use rustix::io::Errno;
        use rustix::process::{kill_process_group, Pid, Signal};
        let pid = Pid::from_child(child);
        let stopped = kill_process_group(pid, Signal::KILL);
        // Darwin returns EPERM for a group containing only its zombie
        // leader. Confirm that there is no other member before accepting it.
        #[cfg(target_os = "macos")]
        let stopped = match stopped {
            Err(Errno::PERM)
                if only_leader(child.id() as i32) && matches!(group_exited(child), Ok(true)) =>
            {
                Ok(())
            }
            other => other,
        };
        if stopped.is_err() {
            let _ = child.kill();
        }
        let status = child.wait()?;
        match stopped {
            Ok(()) | Err(Errno::SRCH) => Ok(status),
            Err(e) => Err(e.into()),
        }
    }

    pub(crate) fn command(program: impl AsRef<OsStr>) -> Command {
        let mut command = Command::new(program);
        for name in crate::CLEAR_CACHE_ENV {
            command.env_remove(name);
        }
        command
            .env_remove(MARKER)
            .env_remove(MAKE_ROOT)
            .env_remove(MAKE_PATH);
        command
    }

    pub(crate) fn exit_status(status: ExitStatus) -> u8 {
        super::child_status(
            status.code().map(|value| value as u8),
            status.signal().unwrap_or(0) as u8,
        )
    }

    pub(crate) fn exec_error(program: &str, error: io::Error) -> u8 {
        eprintln!("{}: {program}: {error}", env!("CARGO_BIN_NAME"));
        super::launch_failure(error.kind() != io::ErrorKind::NotFound)
    }

    pub(crate) fn inherit_guard(driver: &mut Command, guard: &File) {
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

    pub(crate) fn run_driver(driver: &mut Command, name: &str, guard: &File) -> u8 {
        inherit_guard(driver, guard);
        match driver.status() {
            Ok(status) => exit_status(status),
            Err(error) => exec_error(name, error),
        }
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

    pub(crate) fn mise(config: &Path, file: &str) -> Command {
        let mut mise = command("mise");
        mise.env("MISE_OVERRIDE_CONFIG_FILENAMES", file)
            .env("MISE_CEILING_PATHS", config.parent().unwrap_or(config))
            .arg("-C")
            .arg(config);
        mise
    }

    pub(crate) fn which(config: &Path, pin: &str, tool: &str, executable: &str) -> Result<PathBuf> {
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

    pub(crate) fn install_tool(config: &Path, pin: &str, tool: &str) -> Result<()> {
        require_file(&config.join(pin))?;
        checked_status(
            mise(config, pin)
                .args(["install", tool])
                .stdout(Stdio::null()),
            tool,
        )
    }

    pub(crate) fn reg_config(root: &Path) -> Result<PathBuf> {
        let config = env::var_os(REG_CONFIG)
            .filter(|value| !value.is_empty())
            .unwrap_or_else(|| ".config/mise/conf.d".into());
        Ok(root.join(config).canonicalize()?)
    }

    pub(crate) fn interface_tools(config: &Path) -> Result<Vec<(&'static str, PathBuf)>> {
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
        check_host: &impl Fn(&Path) -> Result<()>,
    ) -> Result<Vec<PathBuf>> {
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

    pub(crate) fn read_guard(guard: &File, nonblocking: bool) -> Result<()> {
        if nonblocking {
            guard.try_lock_shared().map_err(|error| {
                format!("tools installation guard is busy or unavailable: {error}")
            })?;
        } else {
            guard.lock_shared()?;
        }
        Ok(())
    }

    pub(crate) fn install_snapshot(
        root: &Path,
        stage: &Path,
        paths: &[PathBuf],
        guard: &File,
        nonblocking: bool,
        check_host: impl Fn(&Path) -> Result<()>,
    ) -> Result<()> {
        read_guard(guard, nonblocking)?;
        if activation_plan(root, stage, paths, &check_host)?.is_empty() {
            return Ok(());
        }

        guard.unlock()?;
        if nonblocking {
            guard.try_lock().map_err(|error| {
                format!("tools installation guard is busy or unavailable: {error}")
            })?;
        } else {
            guard.lock()?;
        }
        for path in activation_plan(root, stage, paths, &check_host)? {
            directories(root, path.parent().unwrap(), true)?;
            let destination = root.join(&path);
            // Linking a complete staged file is atomic and cannot replace a destination.
            fs::hard_link(stage.join(&path), &destination)
                .map_err(|error| format!("install {}: {error}", destination.display()))?;
        }

        // flock mode conversion need not be atomic. Revalidate under the read lock.
        guard.unlock()?;
        read_guard(guard, nonblocking)?;
        if !activation_plan(root, stage, paths, &check_host)?.is_empty() {
            return Err("runtime files changed while acquiring the shared install lock".into());
        }
        Ok(())
    }

    pub(crate) fn shared_guard(root: &Path) -> Result<(PathBuf, File)> {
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

    pub(crate) fn installed_archive(root: &Path) -> Result<()> {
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

    pub(crate) fn prepare_reg(
        workspace: &Path,
        root: &Path,
        stage: &Path,
        config: &Path,
        interfaces: &[(&'static str, PathBuf)],
    ) -> Result<()> {
        checked_status(
            &mut reg_command(workspace, root, &stage.join("tools"), config, interfaces),
            "prepare Reg workspace",
        )
    }

    pub(crate) fn reg_command(
        workspace: &Path,
        root: &Path,
        tools: &Path,
        config: &Path,
        interfaces: &[(&'static str, PathBuf)],
    ) -> Command {
        let mut cmd = command(workspace);
        cmd.arg("prepare")
            .arg(root)
            .arg(tools)
            .env(REG_CONFIG, config)
            .envs(interfaces.iter().cloned())
            .stdout(Stdio::null());
        cmd
    }
}
