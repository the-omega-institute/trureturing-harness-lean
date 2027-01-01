//! Run a checked Lake plan and protect the checkout until its last reader exits.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// The rank is also the bit for the selected workspace. Later bits exceed
// the sum of all preceding bits, so a group cannot recur or move backwards.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (seen < next && (next == 1 || next == 2 || next == 4 || next == 8)
        && (full == (names == 0)) &&
        (full || next != 8 || (seen & 2u8) == 0)),
))]
fn admit_group(seen: u8, next: u8, names: usize, full: bool) -> bool {
    matches!(next, 1 | 2 | 4 | 8)
        && next > seen
        && full == (names == 0)
        && (full || next != 8 || seen & 2 == 0)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (pending == 0 && remaining == 0 &&
        (if full { seen == (if reg { 15u8 } else { 11u8 }) } else { seen > 0 })),
))]
fn complete(pending: usize, remaining: usize, seen: u8, full: bool, reg: bool) -> bool {
    pending == 0
        && remaining == 0
        && if full {
            seen == if reg { 15 } else { 11 }
        } else {
            seen != 0
        }
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid == (target.len() > 0 && target@[0] != 45 &&
        exists|i: int| 0 <= i < target.len() && #[trigger] target@[i] != 32 &&
            (target@[i] < 9 || target@[i] > 13)),
))]
fn named_target(target: &[u8]) -> bool {
    if target.is_empty() || target[0] == 45 {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= target.len(),
            target.len() > 0, target@[0] != 45,
            forall|j: int| 0 <= j < i ==> (#[trigger] target@[j] == 32 || 9 <= target@[j] <= 13),
        decreases target.len() - i,
    ))]
    while i < target.len() {
        let b = target[i];
        if b != 32 && (b < 9 || b > 13) {
            return true;
        }
        i += 1;
    }
    false
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{
    build_command, checked_checkout, guarded_launch, judge, probe, read_dependencies, run,
};

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (prefix && single_name && suffix_len > 0),
))]
fn request_name(prefix: bool, single_name: bool, suffix_len: usize) -> bool {
    prefix && single_name && suffix_len > 0
}

enum Stage {
    Build,
    CompiledJudge,
    TypedCapacity,
}

enum Transition {
    Run(Stage),
    Failed(u8),
    Complete,
}

/// Decide what can run after the current stage's observed exit status.
#[cfg_attr(verus_keep_ghost, verus_spec(next => ensures
    status != 0 ==> next == Transition::Failed(status),
    status == 0 ==> match stage {
        Stage::Build => next == Transition::Run(Stage::CompiledJudge),
        Stage::CompiledJudge => next == Transition::Run(Stage::TypedCapacity),
        Stage::TypedCapacity => next == Transition::Complete,
    },
))]
fn advance(stage: Stage, status: u8) -> Transition {
    if status != 0 {
        return Transition::Failed(status);
    }
    match stage {
        Stage::Build => Transition::Run(Stage::CompiledJudge),
        Stage::CompiledJudge => Transition::Run(Stage::TypedCapacity),
        Stage::TypedCapacity => Transition::Complete,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    signal.is_some() ==> result == signal.unwrap(),
    signal.is_none() ==> result == code,
))]
fn observed_status(code: u8, signal: Option<u8>) -> u8 {
    match signal {
        Some(exit) => exit,
        None => code,
    }
}

// parse() deliberately accepts permutations within a general build group.
// The judge consumes exactly one ordered group in the Reg test workspace.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (groups == 1 && downstream && expected.len() == 4 && actual.len() == 4
        && forall|i: int| 0 <= i < 4 ==> #[trigger] actual@[i]@ == expected@[i]@),
))]
fn judge_plan(groups: usize, downstream: bool, actual: &[&[u8]], expected: &[&[u8]]) -> bool {
    if groups != 1 || !downstream || actual.len() != 4 || expected.len() != 4 {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= 4, actual.len() == 4, expected.len() == 4,
            forall|j: int| 0 <= j < i ==> #[trigger] actual@[j]@ == expected@[j]@,
        decreases 4 - i,
    ))]
    while i < 4 {
        if !crate::runtime::byte_match::same_bytes(actual[i], expected[i]) {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(accept => ensures
    accept == (regular && executable),
))]
fn usable_driver(regular: bool, executable: bool) -> bool {
    regular && executable
}

// As for execve search in workspace, a non-directory PATH entry is a miss.
#[cfg_attr(verus_keep_ghost, verus_spec(skip => ensures
    skip == (missing || not_directory),
))]
fn absent_driver(missing: bool, not_directory: bool) -> bool {
    missing || not_directory
}

// Only the owner charges the child. Signed zero also means exhausted.
#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid == (bits <= 0x40d5180000000000u64 || bits == 0x8000000000000000u64),
))]
fn valid_allowance(bits: u64) -> bool {
    bits <= 0x40d5180000000000 || bits == 0x8000000000000000
}

#[cfg_attr(verus_keep_ghost, verus_spec(charge => ensures
    charge == (present && !active),
))]
fn charge_capacity(present: bool, active: bool) -> bool {
    present && !active
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result.0 == (if child == 0 && !remaining { 124u8 } else { child }),
    result.1 == (remaining && child != 124 && child != 137 && !interrupted),
))]
fn settlement(child: u8, remaining: bool, interrupted: bool) -> (u8, bool) {
    (
        if child == 0 && !remaining { 124 } else { child },
        remaining && child != 124 && child != 137 && !interrupted,
    )
}

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::*;
    use crate::interrupt;
    use crate::workspace::native::*;
    use std::collections::BTreeMap;
    use std::env;
    use std::ffi::{OsStr, OsString};
    use std::fs::{self, File};
    use std::io::{self, Read, Seek, Write};
    use std::os::fd::AsRawFd;
    use std::os::unix::ffi::OsStrExt;
    use std::path::Path;
    use std::process::{Child, Command, ExitStatus, Stdio};
    use std::time::{Duration, Instant};

    const ROOT: u8 = 1;
    const IMPL: u8 = 2;
    const REG: u8 = 4;
    const DOWNSTREAM: u8 = 8;

    const PLANNER: &str = "trureturing-lake-build-plan";
    const INSPECTOR: &str = "lean-inspector";
    const TESTS: &str = "lean-inspector-reg";

    struct Group<'a> {
        workspace: u8,
        names: Vec<&'a OsStr>,
    }

    // The pinned planner owns name routing. Check the entire frame, exact
    // directory allowlist and target multiset before launching even group one.
    fn parse<'a>(root: &Path, bytes: &'a [u8], targets: &[OsString]) -> Option<Vec<Group<'a>>> {
        let mut required = BTreeMap::new();
        for name in targets {
            *required.entry(name.as_os_str()).or_insert(0usize) += 1;
        }
        let full = targets.is_empty();
        let mut groups = Vec::new();
        let mut fields = Vec::new();
        let mut seen = 0;
        for field in bytes.strip_suffix(&[0])?.split(|b| *b == 0) {
            if !field.is_empty() {
                fields.push(OsStr::from_bytes(field));
                continue;
            }
            let (workspace, names) = match fields.as_slice() {
                [verb, names @ ..] if *verb == "build" => (ROOT, names),
                [flag, dir, verb, names @ ..] if *flag == "-d" && *verb == "build" => {
                    let ws = if *dir == root.join("Reg").as_os_str() {
                        REG
                    } else if *dir == root.join("tools").join(INSPECTOR).as_os_str() {
                        IMPL
                    } else if *dir == root.join("tools").join(TESTS).as_os_str() {
                        DOWNSTREAM
                    } else {
                        return None;
                    };
                    (ws, names)
                }
                _ => return None,
            };
            if !admit_group(seen, workspace, names.len(), full) {
                return None;
            }
            for name in names {
                let count = required.get_mut(*name)?;
                *count -= 1;
                if *count == 0 {
                    required.remove(*name);
                }
            }
            seen |= workspace;
            groups.push(Group {
                workspace,
                names: names.to_vec(),
            });
            fields.clear();
        }
        complete(
            fields.len(),
            required.len(),
            seen,
            full,
            full && root.join("Reg/lakefile.toml").is_file(),
        )
        .then_some(groups)
    }

    pub(crate) fn build_command(program: impl AsRef<OsStr>, root: &Path, full: bool) -> Command {
        let mut cmd = command(program);
        cmd.current_dir(root)
            .env("FULL_BUILD", if full { "1" } else { "0" });
        for key in [
            "STRATALINT_LEAN_PRODUCER_DLL",
            "STRATALINT_NATIVE_DOTNET_CLI",
            "STRATALINT_LEAN_CACHE_DONOR_REPOSITORY",
            "STRATALINT_WARM_DONOR",
            "LEAN_SKIP_LOCK",
            "TRURETURING_LAKE_BUILD_PLAN",
        ] {
            cmd.env_remove(key);
        }
        cmd
    }

    // The three packages resolve both the root and the shared Lake output
    // two levels up. Keep that depth without ever installing into host/tools.
    fn stage_inputs(package: &Path, tools: &Path, task: &Task<'_>) -> Result<()> {
        require_file(&package.join("runtime-files.txt"))?;
        let files = fs::read_to_string(package.join("runtime-files.txt"))?;
        let inspector = match task {
            Task::Read(_) => true,
            Task::Build(groups, _) => groups
                .iter()
                .any(|g| matches!(g.workspace, IMPL | DOWNSTREAM)),
        };
        if files != crate::lake_inputs::manifest(false)
            && (files != RUNTIME_FILES || matches!(task, Task::Read(_)))
        {
            return Err("package source manifest differs from the runtime executable".into());
        }
        for name in files.lines().filter(|name| {
            name.starts_with("tools/lean-inspector")
                && (name.ends_with("/lake-manifest.json")
                    || inspector && (name.ends_with(".lean") || name.ends_with("/lakefile.toml")))
        }) {
            let path = Path::new(name);
            let relative = path.strip_prefix("tools")?;
            directories(package, path.parent().unwrap(), false)?;
            require_file(&package.join(path))?;
            directories(tools, relative.parent().unwrap(), true)?;
            if name == crate::lake_inputs::MAIN {
                use sha2::{Digest, Sha256};
                let main = fs::read(package.join(path))?;
                if format!("{:x}", Sha256::digest(&main))
                    != "6a6050a24d9a0140d53352c3341f268b5ebf85e4f1c021334ba77ef1ac57db09"
                {
                    return Err("dependency readout source mismatch".into());
                }
                fs::write(tools.join(relative), main)?;
            } else {
                fs::copy(package.join(path), tools.join(relative))?;
            }
        }
        Ok(())
    }

    #[test]
    fn invalid_groups_never_form_a_plan() {
        let root = Path::new("/host");
        let names = ["A".into(), "B".into()];
        for input in [
            &b""[..],
            b"build\0A\0B\0",
            b"build\0A\0B\0\0\0",
            b"build\0A\0A\0\0",
            b"build\0A\0\0",
            b"build\0A\0\0build\0B\0\0",
            b"build\0\0-d\0/host/Reg\0build\0A\0B\0\0",
            b"-d\0/host/Reg\0build\0A\0\0build\0B\0\0",
            b"-d\0/host/../other\0build\0A\0B\0\0",
            b"-d\0/host/Reg\0env\0A\0B\0\0",
            b"-d\0/host/tools/lean-inspector\0build\0A\0\0-d\0/host/tools/lean-inspector-reg\0build\0B\0\0",
        ] {
            assert!(parse(root,input,&names).is_none(),"{input:?}");
        }
        assert!(parse(root, b"build\0\0", &[]).is_none());
        assert!(parse(root,b"build\0\0-d\0/host/tools/lean-inspector\0build\0\0-d\0/host/tools/lean-inspector-reg\0build\0\0",&[]).is_some());
    }

    pub(crate) fn run(root: &Path, package: &Path, targets: &[OsString]) -> Result<u8> {
        planned(root, targets, |groups, full| {
            run_lake(root, package, Task::Build(groups, full))
        })
    }

    fn planned(
        root: &Path,
        targets: &[OsString],
        consume: impl FnOnce(Vec<Group<'_>>, bool) -> Result<u8>,
    ) -> Result<u8> {
        let full = targets.is_empty();
        if full && env::var_os("FULL_BUILD").as_deref() != Some(OsStr::new("1")) {
            eprintln!("full build requires explicit FULL_BUILD=1");
            return Ok(2);
        }
        if targets.iter().any(|name| !named_target(name.as_bytes())) {
            eprintln!("empty module target or option is forbidden");
            return Ok(2);
        }
        let profile = root.join("Meta/lean-build-workspace");
        let tool = "http:trureturing-lake-build-plan";
        install_tool(&profile, "mise.toml", tool)?;
        let planner = which(&profile, "mise.toml", tool, PLANNER)?;
        let plan = build_command(planner, root, full)
            .arg(root)
            .arg("--")
            .args(targets)
            .stderr(Stdio::inherit())
            .output()?;
        if !plan.status.success() {
            return Ok(exit_status(plan.status));
        }
        let Some(groups) = parse(root, &plan.stdout, targets) else {
            eprintln!("invalid or incomplete Lake invocation plan");
            return Ok(2);
        };
        consume(groups, full)
    }

    pub(crate) fn judge(
        root: &Path,
        config: &Path,
        interfaces: &[(&'static str, std::path::PathBuf)],
        installer: &File,
        private: &Path,
        mut capacity: Command,
    ) -> Result<u8> {
        let targets = [
            "regInspector/LeanInformationAuditRegTests",
            "regInspector/compiledJudgeTests",
            "leanInspector/reportInspector",
            "leanInspector/inputDiscovery",
        ]
        .map(OsString::from);
        planned(root, &targets, |groups, _| {
            let Some(group) = groups.first() else {
                return Ok(2);
            };
            let actual: Vec<_> = group.names.iter().map(|name| name.as_bytes()).collect();
            let expected: Vec<_> = targets.iter().map(|name| name.as_bytes()).collect();
            if !judge_plan(
                groups.len(),
                group.workspace == DOWNSTREAM,
                &actual,
                &expected,
            ) {
                eprintln!("expected the ordered four-target Reg judge plan");
                return Ok(2);
            }
            // All three stages share the checked Reg overrides and the output lock.
            let signals = interrupt::start(interrupt::record)?;
            let result = (|| {
                let checkout = checked_checkout(root)?;
                let launch = |cmd: &mut Command| guarded_launch(cmd, &checkout, Some(installer));
                let reg = || {
                    let mut lake = lake_command(root, false, config, interfaces);
                    lake.arg("-d")
                        .arg(root.join("tools").join(TESTS))
                        .env("PWD", root)
                        .env_remove("TRURETURING_JUDGE_CHECKOUT_FD")
                        .env_remove("LEAN_PATH")
                        .env_remove("LEAN_SRC_PATH")
                        .env_remove("STRATALINT_NATIVE_SOURCE_ROOT");
                    lake
                };
                let mut stage = Stage::Build;
                loop {
                    if let Some(exit) = interrupt::signal_exit() {
                        return Ok(exit);
                    }
                    let code = match stage {
                        Stage::Build => {
                            // Reject linked outputs before Lake can write through them.
                            check_lean_outputs(root, false)?;
                            for (dir, name) in JUDGE_OUTPUTS {
                                let path = output_path(root, dir, name)?;
                                if kind(&path)?.is_some() {
                                    require_file(&path)?;
                                }
                            }
                            launch(reg().arg("build").args(&targets))?
                        }
                        Stage::CompiledJudge => {
                            let program = require_program(root, REG_BIN, "compiledJudgeTests")?;
                            require_program(root, PRODUCER_BIN, "reportInspector")?;
                            check_lean_outputs(root, true)?;
                            let path = match writer_path(root, private, capacity.get_program()) {
                                Ok(path) => path,
                                Err(e) => {
                                    return Ok(exec_error(
                                        &capacity.get_program().to_string_lossy(),
                                        e,
                                    ))
                                }
                            };
                            // Restrict the Inspector's search *after* Lake has
                            // constructed its environment, including package bins.
                            launch(reg().args(["env", "/usr/bin/env"]).arg(path).arg(program))?
                        }
                        Stage::TypedCapacity => {
                            require_program(root, PRODUCER_BIN, "inputDiscovery")?;
                            capacity.env(
                                "TRURETURING_JUDGE_CHECKOUT_FD",
                                checkout.as_raw_fd().to_string(),
                            );
                            launch_capacity(&mut capacity, &checkout, installer)?
                        }
                    };
                    match advance(stage, observed_status(code, interrupt::signal_exit())) {
                        Transition::Run(next) => stage = next,
                        Transition::Failed(code) => return Ok(code),
                        Transition::Complete => return Ok(0),
                    }
                }
            })();
            signals.finish().map_or(result, Ok)
        })
    }

    const REG_BIN: &str = ".lake/build/lean-inspector/reg/bin";
    const PRODUCER_BIN: &str = ".lake/build/lean-inspector/producer/bin";
    const JUDGE_OUTPUTS: [(&str, &str); 3] = [
        (REG_BIN, "compiledJudgeTests"),
        (PRODUCER_BIN, "reportInspector"),
        (PRODUCER_BIN, "inputDiscovery"),
    ];

    // CompiledDiscovery prepends the Reg library to Lean's search path.
    // A linked subtree or module would fall outside this checkout's lock.
    fn check_lean_outputs(root: &Path, built: bool) -> Result<()> {
        for package in ["reg", "producer", "interface"] {
            let dir = Path::new(".lake/build/lean-inspector")
                .join(package)
                .join("lib/lean");
            if !directories(root, &dir, false)? {
                if built && package == "reg" {
                    return Err(format!("missing judge library {}", dir.display()).into());
                }
                continue;
            }
            let mut pending = vec![root.join(dir)];
            while let Some(path) = pending.pop() {
                for entry in fs::read_dir(path)? {
                    let entry = entry?;
                    let kind = entry.file_type()?;
                    if kind.is_dir() {
                        pending.push(entry.path());
                    } else if !kind.is_file() {
                        return Err(format!(
                            "unexpected judge library entry {}",
                            entry.path().display()
                        )
                        .into());
                    }
                }
            }
        }
        Ok(())
    }

    fn output_path(root: &Path, bin: &str, name: &str) -> Result<std::path::PathBuf> {
        directories(root, Path::new(bin), false)?;
        Ok(root.join(bin).join(name))
    }

    fn require_program(root: &Path, bin: &str, name: &str) -> Result<std::path::PathBuf> {
        use std::os::unix::fs::PermissionsExt;
        let path = output_path(root, bin, name)?;
        require_file(&path)?;
        if path.metadata()?.permissions().mode() & 0o111 == 0 {
            return Err(format!("{name} is not executable").into());
        }
        Ok(path)
    }

    pub(crate) fn checked_checkout(root: &Path) -> Result<File> {
        let checkout = checkout_guard(root)?;
        for path in [".lake", ".lake/build", ".lake/packages", "Reg/.lake"] {
            directories(root, Path::new(path), false)?;
        }
        Ok(checkout)
    }

    fn lake_command(
        root: &Path,
        full: bool,
        config: &Path,
        interfaces: &[(&'static str, std::path::PathBuf)],
    ) -> Command {
        let mut lake = build_command("lake", root, full);
        lake.env(REG_CONFIG, config)
            .envs(interfaces.iter().cloned())
            .arg("--log-level=error");
        lake
    }

    // The pinned Inspector starts a writer by this command name, including
    // inside compiledJudgeTests. Bind it privately to the matching Rust driver.
    // The driver accepts only the Inspector stream protocol under that name.
    fn writer_path(root: &Path, private: &Path, program: &OsStr) -> io::Result<OsString> {
        use rustix::fs::{access, Access};
        use std::os::unix::fs::symlink;
        let path = env::var_os("PATH").unwrap_or_else(|| "/usr/bin:/bin".into());
        let name = Path::new(program)
            .file_name()
            .ok_or(io::ErrorKind::InvalidInput)?;
        let mut failure = io::ErrorKind::NotFound;
        for dir in env::split_paths(&path) {
            let driver = root.join(dir).join(name);
            match fs::metadata(&driver) {
                Ok(m) if usable_driver(m.is_file(), access(&driver, Access::EXEC_OK).is_ok()) => {
                    let bin = private.join("writer");
                    let mut binding = OsString::from("PATH=");
                    binding.push(env::join_paths([&bin]).map_err(io::Error::other)?);
                    fs::create_dir(&bin)?;
                    // Both invocations use the very same selected file. No
                    // second PATH search for the driver or interpreter fallback.
                    symlink(&driver, program)?;
                    symlink(name, bin.join("python3"))?;
                    if env::var_os("STRATALINT_INSPECTOR_PROFILE").as_deref()
                        == Some(OsStr::new("1"))
                    {
                        symlink("/bin/ps", bin.join("ps"))?;
                    }
                    return Ok(binding);
                }
                Ok(_) => failure = io::ErrorKind::PermissionDenied,
                Err(e)
                    if absent_driver(
                        e.kind() == io::ErrorKind::NotFound,
                        e.kind() == io::ErrorKind::NotADirectory,
                    ) =>
                {
                    ()
                }
                Err(e) if e.kind() == io::ErrorKind::PermissionDenied => failure = e.kind(),
                Err(e) => return Err(e),
            }
        }
        Err(failure.into())
    }

    fn launch_capacity(cmd: &mut Command, checkout: &File, installer: &File) -> Result<u8> {
        const ACTIVE: &str = "STRATALINT_CI_COMPUTE_ACTIVE";
        let path = env::var_os("STRATALINT_CI_COMPUTE_BUDGET").unwrap_or_default();
        if !charge_capacity(
            !path.is_empty(),
            env::var_os(ACTIVE).as_deref() == Some(OsStr::new("1")),
        ) {
            return guarded_launch(cmd, checkout, Some(installer));
        }
        // Reserve the balance before starting. An interrupted owner cannot
        // leave a reusable allowance. No timeout wrapper or nested group.
        let reserve = || -> Result<(File, String)> {
            let mut file = File::options().read(true).write(true).open(path)?;
            file.try_lock()?;
            let mut text = String::new();
            file.read_to_string(&mut text)?;
            Ok((file, text))
        };
        let (mut file, text) = match reserve() {
            Ok(pair) => pair,
            Err(e) => {
                eprintln!("CI_COMPUTE_ERROR {e}");
                return Ok(2);
            }
        };
        let Some(seconds) = text
            .trim()
            .parse::<f64>()
            .ok()
            .filter(|s| valid_allowance(s.to_bits()))
        else {
            eprintln!("CI_COMPUTE_ERROR invalid remaining compute allowance");
            return Ok(2);
        };
        if seconds == 0.0 {
            eprintln!("CI_COMPUTE_BUDGET_EXHAUSTED");
            return Ok(124);
        }
        let mut save = |n: f64| -> io::Result<()> {
            file.rewind()?;
            file.set_len(0)?;
            write!(file, "{n}")?;
            file.flush()
        };
        if let Err(e) = save(0.0) {
            eprintln!("CI_COMPUTE_ERROR {e}");
            return Ok(2);
        }
        let start = Instant::now();
        let deadline = start + Duration::from_secs_f64(seconds);
        let status = launch_until(
            cmd.env(ACTIVE, "1"),
            checkout,
            Some(installer),
            Some(deadline),
        )?;
        let elapsed = start.elapsed().as_secs_f64();
        let (code, refund) = settlement(
            status,
            elapsed < seconds,
            interrupt::signal_exit().is_some(),
        );
        let left = if refund { seconds - elapsed } else { 0.0 };
        if refund {
            if let Err(e) = save(left) {
                eprintln!("CI_COMPUTE_ERROR {e}");
                return Ok(2);
            }
        }
        eprintln!(
            "CI_COMPUTE elapsed_seconds={elapsed:.3} remaining_seconds={left:.3} exit={code}"
        );
        Ok(code)
    }

    pub(crate) fn guarded_launch(
        cmd: &mut Command,
        checkout: &File,
        installer: Option<&File>,
    ) -> Result<u8> {
        launch_until(cmd, checkout, installer, None)
    }

    fn launch_until(
        cmd: &mut Command,
        checkout: &File,
        installer: Option<&File>,
        deadline: Option<Instant>,
    ) -> Result<u8> {
        if let Some(exit) = interrupt::signal_exit() {
            return Ok(exit);
        }
        inherit_guard(cmd, checkout);
        if let Some(guard) = installer {
            inherit_guard(cmd, guard);
        }
        Ok(match spawn_group(cmd) {
            Ok(child) => match wait(child, deadline)? {
                Some(status) => exit_status(status),
                None => 124,
            },
            Err(error) => exec_error(&cmd.get_program().to_string_lossy(), error),
        })
    }

    fn checkout_guard(root: &Path) -> Result<File> {
        crate::guard::checkout(root).map_err(|failure| match failure {
            crate::guard::Failure::Busy(e) => {
                format!("Lake output is busy or unavailable: {e}").into()
            }
            crate::guard::Failure::Failed(message) => message.into(),
        })
    }

    // Mathlib was prepared by the host's named build. Take ownership again
    // after make exits, since lake env can update this checkout's metadata.
    pub(crate) fn probe(
        root: &Path,
        budget: &OsStr,
        path: &Path,
        log: &File,
        flight: &File,
    ) -> Result<i32> {
        let checkout = checkout_guard(root)?;
        let timer = if cfg!(target_os = "macos") {
            "gtimeout"
        } else {
            "timeout"
        };
        let mut lake = build_command("lake", root, false);
        // Keep the timer and Lean in the Lake group that wait() stops.
        lake.args(["env", timer, "--foreground"])
            .arg(budget)
            .arg("lean")
            .arg(path)
            .env("LC_ALL", "C")
            .stdout(log.try_clone()?)
            .stderr(log.try_clone()?);
        inherit_guard(&mut lake, &checkout);
        inherit_guard(&mut lake, flight);
        let signals = interrupt::start(interrupt::record)?;
        let status = wait(spawn_group(&mut lake)?, None)?.ok_or("unexpected probe timeout")?;
        // Only a completed search can establish that the goal is still open.
        if let Some(exit) = signals.finish() {
            return Err(format!("probe interrupted (exit {exit})").into());
        }
        status
            .code()
            .ok_or_else(|| format!("probe terminated: {status}").into())
    }

    enum Task<'a> {
        Build(Vec<Group<'a>>, bool),
        Read(&'a OsStr),
    }

    pub(crate) fn read_dependencies(root: &Path, package: &Path, dir: &OsStr) -> Result<u8> {
        const PREFIX: &[u8] = b"compiled-dependencies-";
        let name = dir.as_bytes();
        if !request_name(
            name.starts_with(PREFIX),
            !name.contains(&b'/'),
            name.len().saturating_sub(PREFIX.len()),
        ) {
            return Err("expected the name of a compiled-dependencies request directory".into());
        }
        run_lake(root, package, Task::Read(dir))
    }

    fn run_lake(root: &Path, package: &Path, task: Task<'_>) -> Result<u8> {
        let config = reg_config(root)?;
        let interfaces = interface_tools(&config)?;
        let pin = "reg-workspace.toml";
        let tool = "http:trureturing-reg-workspace";
        install_tool(&config, pin, tool)?;
        let owner = which(&config, pin, tool, "trureturing-reg-workspace")?;
        let signals = interrupt::start(interrupt::record)?;
        let result = execute(root, package, task, &owner, &config, &interfaces);
        signals.finish().map_or(result, Ok)
    }

    fn wait(mut child: Child, deadline: Option<Instant>) -> io::Result<Option<ExitStatus>> {
        loop {
            match group_exited(&child) {
                Ok(true) => break,
                Err(error) => {
                    if error.raw_os_error() != Some(libc::ECHILD) {
                        let _ = finish_group(&mut child);
                    }
                    return Err(error);
                }
                Ok(false) if interrupt::signal_exit().is_some() => break,
                Ok(false) => {
                    let mut pause = Duration::from_millis(10);
                    if let Some(end) = deadline {
                        let left = end.saturating_duration_since(Instant::now());
                        if left.is_zero() {
                            finish_group(&mut child)?;
                            return Ok(None);
                        }
                        pause = pause.min(left);
                    }
                    std::thread::sleep(pause)
                }
            }
        }
        finish_group(&mut child).map(Some)
    }

    fn execute(
        root: &Path,
        package: &Path,
        task: Task<'_>,
        owner: &Path,
        config: &Path,
        interfaces: &[(&'static str, std::path::PathBuf)],
    ) -> Result<u8> {
        let stage = tempfile::Builder::new()
            .prefix(".lean-build-")
            .tempdir_in(root)?;
        stage_inputs(package, stage.path(), &task)?;
        if let Some(exit) = interrupt::signal_exit() {
            return Ok(exit);
        }
        let mut prepare = reg_command(owner, root, stage.path(), config, interfaces);
        let status =
            wait(spawn_group(&mut prepare)?, None)?.ok_or("unexpected preparation timeout")?;
        if !status.success() {
            return Err(format!("prepare Reg workspace: {status}").into());
        }
        let checkout = checked_checkout(root)?;
        let (groups, full) = match task {
            Task::Build(groups, full) => (groups, full),
            Task::Read(dir) => {
                let relative = Path::new(".lake").join(dir);
                directories(root, &relative, false)?;
                let request = root.join(relative);
                let input = request.join("request.json");
                require_file(&input)?;
                let dest = request.join("raw.json");
                if kind(&dest)?.is_some() {
                    return Err("dependency readout destination already exists".into());
                }
                let reader = require_program(root, PRODUCER_BIN, "dependencyReadout")?;
                // Keep partial output private and never replace a concurrent result.
                let pending = tempfile::tempdir_in(&request)?;
                let raw = pending.path().join("raw.json");
                let mut lake = lake_command(root, false, config, interfaces);
                lake.arg("-d")
                    .arg(stage.path().join(TESTS))
                    .arg("env")
                    .arg(reader)
                    .arg(input)
                    .arg(&raw);
                let code = guarded_launch(&mut lake, &checkout, None)?;
                if code == 0 && interrupt::signal_exit().is_none() {
                    require_file(&raw)?;
                    fs::hard_link(raw, dest)?;
                }
                return Ok(code);
            }
        };
        for group in groups {
            let mut lake = lake_command(root, full, config, interfaces);
            match group.workspace {
                ROOT => (),
                REG => {
                    lake.arg("-d").arg(root.join("Reg"));
                }
                IMPL | DOWNSTREAM => {
                    let package = if group.workspace == IMPL {
                        INSPECTOR
                    } else {
                        TESTS
                    };
                    lake.arg("-d").arg(stage.path().join(package));
                }
                _ => unreachable!(),
            }
            lake.arg("build").args(group.names);
            let code = guarded_launch(&mut lake, &checkout, None)?;
            if code != 0 {
                return Ok(code);
            }
        }
        Ok(0)
    }
}
