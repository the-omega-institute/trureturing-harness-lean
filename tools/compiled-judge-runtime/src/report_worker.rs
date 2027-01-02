#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

mod byte_match;
mod child_group;
mod interrupt;
mod lake;
#[path = "lake/inputs.rs"]
mod lake_inputs;
#[path = "../../shared/maintenance.rs"]
mod maintenance;
mod reader_git;
mod report_inputs;
mod report_publish;
mod workspace;

#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

// Reject empty roots and the ASCII "--" option prefix before resolving a path.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    r == (host.len() > 0 && (host.len() < 2 || host@[0] != 45 || host@[1] != 45))
))]
fn host_argument(host: &[u8]) -> bool {
    !host.is_empty() && (host.len() < 2 || host[0] != 45 || host[1] != 45)
}

#[cfg_attr(verus_keep_ghost, verus_spec(accepted => ensures
    accepted == (entry@ == "prepare-dependencies".spec_bytes() && authorization@ == "FULL_BUILD=1".spec_bytes()),
))]
fn actions_request(entry: &[u8], authorization: &[u8]) -> bool {
    byte_match::same_bytes(entry, "prepare-dependencies".as_bytes())
        && byte_match::same_bytes(authorization, "FULL_BUILD=1".as_bytes())
}

#[cfg_attr(verus_keep_ghost, verus_spec(selected => ensures
    selected == (args.len() == 1 && args@[0]@ == "extract".spec_bytes()
        && operation@ == "publish".spec_bytes() && targets && same_host),
))]
fn extract_request(args: &[&[u8]], operation: &[u8], targets: bool, same_host: bool) -> bool {
    args.len() == 1
        && byte_match::same_bytes(args[0], "extract".as_bytes())
        && byte_match::same_bytes(operation, "publish".as_bytes())
        && targets
        && same_host
}

enum Request {
    Invalid,
    Historical,
    Prepare,
    Run,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    (r == Request::Invalid) <==> (!prepare && !run),
    (r == Request::Historical) <==> (prepare && pinned),
    (r == Request::Prepare) <==> (prepare && !pinned),
    (r == Request::Run) <==> (!prepare && run),
))]
fn request(prepare: bool, run: bool, pinned: bool) -> Request {
    if prepare {
        if pinned {
            Request::Historical
        } else {
            Request::Prepare
        }
    } else if run {
        Request::Run
    } else {
        Request::Invalid
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    r == (checkout && stage && own_reader && unpinned && companion)
))]
fn bound(checkout: bool, stage: bool, own_reader: bool, unpinned: bool, companion: bool) -> bool {
    checkout && stage && own_reader && unpinned && companion
}

#[cfg_attr(verus_keep_ghost, verus_spec(selected => ensures
    selected <==> (full && own_git && own_python),
))]
fn facet_stage(full: bool, own_git: bool, own_python: bool) -> bool {
    full && own_git && own_python
}

// The protected publisher supplies the target reader for these two commands.
// A native ordinary invocation has no script operand. Do not overload "run":
// an older worker would give the executable to Python as a script.
#[cfg_attr(verus_keep_ghost, verus_spec(native => ensures
    native == (paired && full && targets
        && (((script@ == "report_progress.py".spec_bytes() || script.len() == 0)
            && operation@ == "publish".spec_bytes() && args.len() == 11
            && args@[0]@ == "work".spec_bytes() && args@[1]@ == "--plan".spec_bytes()
            && args@[3]@ == "--compiler-plan".spec_bytes() && args@[5]@ == "--lane".spec_bytes()
            && args@[7]@ == "--parent-run".spec_bytes() && args@[9]@ == "--parent-attempt".spec_bytes())
        || ((script@ == "report_progress.py".spec_bytes()
            || script@ == "trureturing-compiled-judge-runtime".spec_bytes())
            && operation@ == "finalize-lane".spec_bytes() && args.len() == 5
            && args@[0]@ == "cache-final-lane".spec_bytes() && args@[1]@ == "--plan".spec_bytes()
            && args@[3]@ == "--lane".spec_bytes()))),
))]
fn native_lane(
    paired: bool,
    full: bool,
    targets: bool,
    script: &[u8],
    operation: &[u8],
    args: &[&[u8]],
) -> bool {
    use crate::byte_match::same_bytes;
    if !paired || !full || !targets {
        return false;
    }
    let python = same_bytes(script, "report_progress.py".as_bytes());
    ((python || script.is_empty())
        && same_bytes(operation, "publish".as_bytes())
        && report_publish::work(args))
        || ((python || same_bytes(script, "trureturing-compiled-judge-runtime".as_bytes()))
            && args.len() == 5
            && same_bytes(operation, "finalize-lane".as_bytes())
            && same_bytes(args[0], "cache-final-lane".as_bytes())
            && same_bytes(args[1], "--plan".as_bytes())
            && same_bytes(args[3], "--lane".as_bytes()))
}

// The two publishers use direct paths and "python3 -I PATH ...". Keep the
// operand index within argv. In particular, never classify -c text or a
// module's data as a direct script.
#[cfg_attr(verus_keep_ghost, verus_spec(index => ensures
    index matches Some(i) ==> i < args.len(),
    args.len() > 0 && args@[0].len() > 0 && args@[0]@[0] != 45 && args@[0]@[0] != 43
        ==> index == Some(0usize),
    args.len() > 1 && args@[0]@ == "--".spec_bytes() ==> index == Some(1usize),
    args.len() > 1 && !shell && args@[0]@ == "-I".spec_bytes()
        && args@[1].len() > 0 && args@[1]@[0] != 45 ==> index == Some(1usize),
    args.len() > 0 && (args@[0]@ == "-c".spec_bytes()
        || (!shell && args@[0]@ == "-m".spec_bytes())) ==> index is None,
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
fn script_index(args: &[&[u8]], shell: bool) -> Option<usize> {
    use crate::byte_match::same_bytes;
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal_strlit("--");
        vstd::string::is_ascii_spec_bytes("--");
        reveal_strlit("-c");
        vstd::string::is_ascii_spec_bytes("-c");
        reveal_strlit("-m");
        vstd::string::is_ascii_spec_bytes("-m");
        reveal_strlit("-I");
        vstd::string::is_ascii_spec_bytes("-I");
        assert("--".spec_bytes()[1] == 45);
        assert("-c".spec_bytes()[1] == 99);
        assert("-m".spec_bytes()[1] == 109);
        assert("-I".spec_bytes()[1] == 73);
        reveal_strlit("--rcfile");
        vstd::string::is_ascii_spec_bytes("--rcfile");
        reveal_strlit("--init-file");
        vstd::string::is_ascii_spec_bytes("--init-file");
        reveal_strlit("--check-hash-based-pycs");
        vstd::string::is_ascii_spec_bytes("--check-hash-based-pycs");
    }
    // The pinned verifier does not accept Rust byte literals here.
    let plus: u8 = 43; // +
    let dash: u8 = 45; // -
    let command: u8 = 99; // c
    let stdin: u8 = 115; // s
    let module: u8 = 109; // m
    let set_option: u8 = 111; // o
    let shopt: u8 = 79; // O
    let warning: u8 = 87; // W
    let extended: u8 = 88; // X
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= args.len(),
            i > 0 ==> args@[0].len() > 0 && (args@[0]@[0] == 45 || (shell && args@[0]@[0] == 43)),
            i > 0 ==> args@[0]@ != "--".spec_bytes() && args@[0]@ != "-c".spec_bytes()
                && (shell || args@[0]@ != "-m".spec_bytes()),
            i > 1 && !shell && args@[0]@ == "-I".spec_bytes()
                ==> args@[1].len() > 0 && args@[1]@[0] == 45,
        decreases args.len() - i,
    ))]
    while i < args.len() {
        let arg = args[i];
        if arg.is_empty() || (arg[0] != dash && (!shell || arg[0] != plus)) {
            return Some(i);
        }
        if same_bytes(arg, "--".as_bytes()) || (shell && arg.len() == 1 && arg[0] == dash) {
            return if i + 1 < args.len() {
                Some(i + 1)
            } else {
                None
            };
        }
        if !shell && arg.len() == 1 {
            return None;
        }
        let mut value = if shell {
            same_bytes(arg, "--rcfile".as_bytes()) || same_bytes(arg, "--init-file".as_bytes())
        } else {
            same_bytes(arg, "--check-hash-based-pycs".as_bytes())
        };
        if arg.len() > 1 && arg[1] != dash {
            let mut j = 1;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant
                    1 <= j <= arg.len(),
                    j > 1 ==> arg[1] != 99 && (shell || arg[1] != 109),
                    arg@ == "-I".spec_bytes() ==> !value,
                decreases arg.len() - j,
            ))]
            while j < arg.len() {
                let flag = arg[j];
                if flag == command || (shell && flag == stdin) || (!shell && flag == module) {
                    return None;
                }
                if (shell && (flag == set_option || flag == shopt))
                    || (!shell && (flag == warning || flag == extended))
                {
                    value = shell || j + 1 == arg.len();
                    break;
                }
                j += 1;
            }
        }
        i += 1;
        if value {
            if i == args.len() {
                return None;
            }
            i += 1;
        }
    }
    None
}

#[cfg_attr(verus_keep_ghost, verus_spec(search => ensures
    search == (shell && bare && missing),
))]
fn search_script_path(shell: bool, bare: bool, missing: bool) -> bool {
    shell && bare && missing
}

// An interpreter may receive data that looks like a script name. Only its
// script operand is relevant. Compare aliases by Unix file identity too.
#[cfg_attr(verus_keep_ghost, verus_spec(reject => ensures
    reject == (registered || (actual is Some && actual == original)),
))]
fn reserved_script(
    registered: bool,
    actual: Option<(u64, u64)>,
    original: Option<(u64, u64)>,
) -> bool {
    registered
        || matches!((actual, original), (Some((d, i)), Some((dev, ino))) if d == dev && i == ino)
}

// Compare raw Unix arguments. The companion diagnoses missing or extra
// operands for native.py. The materials stream has an exact four-word form.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures ({
    let native = args.len() >= 2 && args@[0]@ == native_path@;
    let stream = args.len() == 4 && args@[0]@ == "-I".spec_bytes()
        && (args@[1]@ == "tools/lean-inspector/materials.py".spec_bytes()
            || args@[1]@ == materials_path@)
        && args@[2]@ == "stream".spec_bytes();
    &&& result == if native && args@[1]@ == "prepare".spec_bytes() {
        Some(("inspector-prepare", 2usize))
    } else if native && args@[1]@ == "batch".spec_bytes() {
        Some(("inspector-batch", 2usize))
    } else if !native && stream {
        Some(("inspector-materials-stream", 3usize))
    } else {
        None
    }
    &&& result matches Some((_, start)) ==> start <= args.len()
})))]
fn inspector(
    args: &[&[u8]],
    native_path: &[u8],
    materials_path: &[u8],
) -> Option<(&'static str, usize)> {
    use crate::byte_match::same_bytes;
    if args.len() >= 2 && same_bytes(args[0], native_path) {
        if same_bytes(args[1], "prepare".as_bytes()) {
            return Some(("inspector-prepare", 2));
        }
        if same_bytes(args[1], "batch".as_bytes()) {
            return Some(("inspector-batch", 2));
        }
    } else if args.len() == 4
        && same_bytes(args[0], "-I".as_bytes())
        && (same_bytes(args[1], "tools/lean-inspector/materials.py".as_bytes())
            || same_bytes(args[1], materials_path))
        && same_bytes(args[2], "stream".as_bytes())
    {
        return Some(("inspector-materials-stream", 3));
    }
    None
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn inspector_keeps_the_original_operands_and_fallback() {
    let native = b"/root \xff/tools/lean-inspector/native.py".as_slice();
    let absolute = b"/root \xff/tools/lean-inspector/materials.py".as_slice();
    let relative = b"tools/lean-inspector/materials.py".as_slice();
    let route = |args: &[&[u8]]| inspector(args, native, absolute);
    for (action, command) in [
        (b"prepare".as_slice(), "inspector-prepare"),
        (b"batch".as_slice(), "inspector-batch"),
    ] {
        for operands in [
            &[][..],
            &[b"\xff".as_slice()],
            &[b"first".as_slice(), b"extra"],
        ] {
            let mut args = vec![native, action];
            args.extend_from_slice(operands);
            let (name, start) = route(&args).unwrap();
            assert_eq!(name, command);
            assert_eq!(&args[start..], operands);
        }
    }
    for script in [absolute, relative] {
        let args: [&[u8]; 4] = [b"-I", script, b"stream", b"\xff"];
        assert_eq!(route(&args), Some(("inspector-materials-stream", 3)));
        for n in 0..args.len() {
            assert_eq!(route(&args[..n]), None);
        }
        assert_eq!(route(&[b"-I", script, b"stream", b"x", b"extra"]), None);
        assert_eq!(route(&[b"-B", script, b"stream", b"x"]), None);
        assert_eq!(route(&[b"-I", script, b"stream\xff", b"x"]), None);
    }
    assert_eq!(route(&[native]), None);
    assert_eq!(route(&[native, b"batch\xff"]), None);
    assert_eq!(
        route(&[b"tools/lean-inspector/native.py", b"prepare"]),
        None
    );
    assert_eq!(
        route(&[
            b"-I",
            b"./tools/lean-inspector/materials.py",
            b"stream",
            b"x"
        ]),
        None
    );
}

// The leader must remain unreaped until we no longer need its group ID.
enum DriverStep {
    Wait,
    Reap,
    Cancel,
}

#[cfg_attr(verus_keep_ghost, verus_spec(step => ensures
    (step is Cancel) == pending,
    (step is Reap) == (exited && !pending),
    (step is Wait) == (!exited && !pending),
))]
fn driver_step(exited: bool, pending: bool) -> DriverStep {
    if pending {
        DriverStep::Cancel
    } else if exited {
        DriverStep::Reap
    } else {
        DriverStep::Wait
    }
}

enum Output {
    InvalidTools,
    InvalidReader,
    MultilineTools,
    MultilineReader,
    Path,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    (r == Output::InvalidTools) <==> (file && !utf8),
    (r == Output::InvalidReader) <==> (!file && !utf8),
    (r == Output::MultilineTools) <==> (file && utf8 && multiline),
    (r == Output::MultilineReader) <==> (!file && utf8 && multiline),
    (r == Output::Path) <==> (utf8 && !multiline),
))]
fn output(file: bool, utf8: bool, multiline: bool) -> Output {
    match (file, utf8, multiline) {
        (true, false, _) => Output::InvalidTools,
        (false, false, _) => Output::InvalidReader,
        (true, true, true) => Output::MultilineTools,
        (false, true, true) => Output::MultilineReader,
        _ => Output::Path,
    }
}

#[cfg(not(verus_keep_ghost))]
const CLEAR_CACHE_ENV: [&str; 0] = [];

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::report_inputs::*;
    use super::{output, request, Output, Request};
    use crate::workspace::native::*;
    use std::env;
    use std::ffi::{OsStr, OsString};
    use std::fs::{self, File, OpenOptions};
    use std::io::Write;
    use std::os::unix::ffi::OsStrExt;
    use std::os::unix::fs::{symlink, MetadataExt, PermissionsExt};
    use std::os::unix::process::CommandExt;
    use std::path::{Path, PathBuf};

    const ARCHIVE_STAMP: &str = "tools/.release-sha256";
    const READERS: &str = "tools/scripts/worktree";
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

    fn source_pin(root: &Path) -> Result<bool> {
        if !directories(root, Path::new("Meta"), false)? || kind(&root.join(ISSUER))?.is_none() {
            return Ok(false);
        }
        require_file(&root.join(ISSUER))?;
        Ok(true)
    }

    fn check_snapshot(root: &Path) -> Result<()> {
        let issuer = source_pin(root)?;
        if issuer
            && (!directories(root, Path::new("tools"), false)?
                || kind(&root.join(ARCHIVE_STAMP))?.is_none())
        {
            return Err(
                "compiler recovery requires the installed tools archive for this issuer".into(),
            );
        }
        host_inputs(root)?;
        if issuer {
            return Err(
                "the host tools archive became active during cache activation; retry".into(),
            );
        }
        Ok(())
    }

    fn stage_file(package: &Path, stage: &Path, name: &str) -> Result<PathBuf> {
        let path = Path::new(name);
        let parent = path.parent().unwrap();
        directories(package, parent, false)?;
        require_file(&package.join(path))?;
        directories(stage, parent, true)?;
        fs::copy(package.join(path), stage.join(path))?;
        Ok(path.to_owned())
    }

    fn prepare(root: &Path, package: &Path) -> Result<()> {
        check_snapshot(root)?;
        let config = reg_config(root)?;
        let interfaces = interface_tools(&config)?;
        let (cache, guard) = shared_guard(root)?;
        read_guard(&guard, true)?;
        let pin = "reg-workspace.toml";
        let tool = "http:trureturing-reg-workspace";
        install_tool(&config, pin, tool)?;
        let workspace = which(&config, pin, tool, "trureturing-reg-workspace")?;
        if fs::read(package.join("recovery-sources.txt"))? != RECOVERY.as_bytes() {
            return Err(
                "package recovery source manifest differs from the runtime executable".into(),
            );
        }
        let stage = tempfile::Builder::new()
            .prefix(".compile-layer-workspace-")
            .tempdir_in(cache)?;
        let stage = stage.path();
        let inputs = report_inputs(RUNTIME_FILES);
        if !crate::byte_match::same_bytes(
            &fs::read(package.join("runtime-files.txt"))?,
            inputs.manifest.as_bytes(),
        ) {
            return Err("package source manifest differs from the runtime executable".into());
        }
        let mut paths = Vec::new();
        for name in inputs.projects.into_iter().chain(RECOVERY.lines()) {
            paths.push(stage_file(package, stage, name)?);
        }
        prepare_reg(&workspace, root, stage, &config, &interfaces)?;
        for name in READER_INPUTS
            .into_iter()
            .chain(inputs.interfaces)
            .chain(inputs.producers)
            .chain(FROZEN_INPUTS.lines())
        {
            paths.push(stage_file(package, stage, name)?);
        }
        paths.extend(OVERRIDES.map(PathBuf::from));
        install_snapshot(root, stage, &paths, &guard, true, check_snapshot)
    }

    fn reader_path(tools: &Path, file: bool) -> Result<&str> {
        let text = tools.to_str();
        match output(
            file,
            text.is_some(),
            text.is_some_and(|s| s.contains(['\r', '\n'])),
        ) {
            Output::InvalidTools => Err("tools path must be UTF-8".into()),
            Output::InvalidReader => Err("Report reader path must be UTF-8".into()),
            Output::MultilineTools => Err("tools path contains a newline".into()),
            Output::MultilineReader => Err("Report reader path contains a newline".into()),
            Output::Path => Ok(text.unwrap()),
        }
    }

    #[test]
    fn invalid_bytes_precede_newlines() {
        use std::ffi::OsStr;
        use std::os::unix::ffi::OsStrExt;
        let path = Path::new(OsStr::from_bytes(b"a\xff\n"));
        for (file, label) in [(true, "tools"), (false, "Report reader")] {
            assert_eq!(
                reader_path(path, file).unwrap_err().to_string(),
                format!("{label} path must be UTF-8")
            );
        }
    }

    fn publish_paths(root: &Path, readers: &Path) -> Result<()> {
        let (_, guard) = shared_guard(root)?;
        read_guard(&guard, true)?;
        let tools = if source_pin(root)? {
            installed_archive(root)?;
            root.join(READERS)
        } else {
            readers.to_path_buf()
        };
        if let Some(file) = env::var_os("GITHUB_OUTPUT") {
            let path = reader_path(&tools, true)?;
            writeln!(
                OpenOptions::new().append(true).create(true).open(file)?,
                "test_tools={path}"
            )?;
        }
        Ok(())
    }

    // compiler-cache installs its six-command report companion under this name.
    const COMPANION: &str = "trureturing-compiler-publication";
    const STAGE: &str = ".report-worker-";
    const READER_HOST: &str = "TRURETURING_SHARD_READER_HOST";
    const READER_DLL: &str = "TRURETURING_SHARD_READER_DLL";
    pub(crate) const READER_GIT: &str = "TRURETURING_SHARD_READER_GIT";
    const PRODUCER_DLL: &str = "STRATALINT_LEAN_PRODUCER_DLL";
    const WORKER_PYTHON: &str = "TRURETURING_REPORT_WORKER_PYTHON";
    pub(crate) const WORKER_STAGE: &str = "TRURETURING_REPORT_WORKER_STAGE";

    fn managed_reader(package: &Path) -> Result<PathBuf> {
        directories(package, Path::new("managed"), false)?;
        let managed = package.join("managed");
        let dll = managed.join("StrataLint.Lean.dll");
        require_file(&dll)?;
        require_file(&managed.join("StrataLint.Lean.deps.json"))?;
        require_file(&managed.join("StrataLint.Lean.runtimeconfig.json"))?;
        Ok(dll)
    }

    fn private_stage(path: &Path) -> bool {
        path.file_name()
            .is_some_and(|name| name.as_bytes().starts_with(STAGE.as_bytes()))
            && path
                .parent()
                .is_some_and(|p| p.ends_with("build/tools-releases"))
    }

    // A nested worker can inherit PATH alone, including another installation's
    // stage. Retain the user's interpreter path (a venv may use a symlink).
    fn search_path(root: &Path, exe: &Path) -> Vec<PathBuf> {
        let path = env::var_os("PATH").unwrap_or_else(|| "/usr/bin:/bin".into());
        env::split_paths(&path)
            .filter(|dir| {
                let dir = root.join(dir);
                !private_stage(&dir)
                    && dir.join("python3").canonicalize().as_deref().ok() != Some(exe)
            })
            .collect()
    }

    fn executable(root: &Path, path: &[PathBuf], name: &str) -> Option<PathBuf> {
        path.iter()
            .map(|dir| root.join(dir).join(name))
            .find(|file| is_executable(file))
    }

    fn is_executable(file: &Path) -> bool {
        fs::metadata(file)
            .is_ok_and(|meta| meta.is_file() && meta.permissions().mode() & 0o111 != 0)
    }

    fn run_report(
        cmd: &mut std::process::Command,
        guard: &File,
        mask: &crate::child_group::InterruptMask,
    ) -> Result<u8> {
        use super::DriverStep;
        use rustix::process::{kill_process_group, Pid};
        use std::time::Duration;

        inherit_guard(cmd, guard);
        mask.restore_in_child(cmd);
        mask.check()?;
        let mut child = match cmd.process_group(0).spawn() {
            Ok(child) => child,
            Err(error) => return Ok(exec_error("Report worker", error)),
        };
        let mut pause = Duration::from_millis(1);
        let observed = loop {
            let exited = match group_exited(&child) {
                Ok(exited) => exited,
                // Without an unreaped child the group ID is no longer ours.
                Err(error) if error.raw_os_error() == Some(libc::ECHILD) => {
                    return Err(error.into())
                }
                Err(error) => break Err(error),
            };
            let pending = match mask.pending() {
                Ok(signal) => signal,
                Err(error) => break Err(error),
            };
            match super::driver_step(exited, pending.is_some()) {
                // A proxy may have died while Lake still owns its inherited locks.
                DriverStep::Reap => return Ok(exit_status(child.wait()?)),
                DriverStep::Cancel => {
                    let signal = pending.expect("pending driver signal");
                    if let Err(error) = kill_process_group(Pid::from_child(&child), signal) {
                        break Err(error.into());
                    }
                    // Even if the driver exits immediately, a proxy may still be
                    // settling a nested group. Keep the stage and installation
                    // guard through the grace period before stopping stragglers.
                    std::thread::sleep(Duration::from_secs(1));
                    break Ok(());
                }
                DriverStep::Wait => {
                    std::thread::sleep(pause);
                    pause = (pause * 2).min(Duration::from_millis(50));
                }
            }
        };
        let status = finish_group(&mut child)?;
        observed?;
        Ok(exit_status(status))
    }

    fn has_targets() -> bool {
        env::var_os("TRURETURING_REPORT_TARGETS")
            .map(PathBuf::from)
            .is_some_and(|file| file.is_absolute() && is_executable(&file))
    }

    fn launch(
        root: &Path,
        exe: &Path,
        package: &Path,
        operand: Option<&OsStr>,
        tail: &[OsString],
    ) -> Result<u8> {
        let ordinary = operand.is_none();
        let script = match operand {
            Some(name) => Path::new(name).canonicalize()?,
            None => {
                let bound = env::var_os("TRURETURING_REPORT_PUBLICATION")
                    .filter(|path| {
                        Some(path) == env::var_os("TRURETURING_REPORT_CACHE").as_ref()
                            && Some(path) == env::var_os("TRURETURING_REPORT_WORKER_OWNER").as_ref()
                    })
                    .map(PathBuf::from)
                    .filter(|path| path.is_absolute() && is_executable(path))
                    .ok_or("missing bound ordinary Report publisher")?;
                let program = bound.canonicalize()?;
                if program == exe
                    || program.file_name() != Some(OsStr::new("trureturing-compiled-judge-runtime"))
                {
                    return Err("unbound ordinary Report publisher".into());
                }
                program
            }
        };
        require_file(&script)?;
        let dll = managed_reader(package)?;
        // Restore pending signals only after the private stage and guard drop.
        let mask = crate::child_group::InterruptMask::block()?;
        let (cache, guard) = shared_guard(root)?;
        read_guard(&guard, true)?;
        let stage = tempfile::Builder::new().prefix(STAGE).tempdir_in(cache)?;
        let path = search_path(root, exe);
        let git = executable(root, &path, "git").ok_or("git is required")?;
        let paired =
            matches!(source_pin(root), Ok(false)) && require_file(&package.join(COMPANION)).is_ok();
        let full = env::var_os("FULL_BUILD").as_deref() == Some(OsStr::new("1"));
        let targets = has_targets();
        let operation = env::var_os("INPUT_OPERATION").unwrap_or_default();
        let words: Vec<_> = tail.iter().map(|arg| arg.as_bytes()).collect();
        if !super::native_lane(
            paired,
            full,
            targets,
            if ordinary {
                b""
            } else {
                script.file_name().unwrap_or_default().as_bytes()
            },
            operation.as_bytes(),
            &words,
        ) {
            return Err("expected a bound Report publisher command".into());
        }
        let mut child = if script
            .file_name()
            .is_some_and(|n| n == "trureturing-compiled-judge-runtime")
        {
            use std::os::fd::AsRawFd;
            let mut child = command(&script);
            if ordinary {
                child.arg("report-publish").args(tail);
            } else {
                let publisher = env::var_os("TRURETURING_REPORT_PUBLICATION")
                    .map(PathBuf::from)
                    .filter(|p| p.is_absolute() && is_executable(p))
                    .ok_or("missing pinned final Report publisher")?;
                if publisher.canonicalize()? != script || script == exe {
                    return Err("unbound final Report publisher".into());
                }
                let plan = Path::new(&tail[2]);
                require_file(plan)?;
                child
                    .arg("report-final-lane")
                    .stdin(File::open(plan)?)
                    .env("MODULE_LANE", &tail[4]);
            }
            child
                .env("TRURETURING_REPORT_WORKER_RUNTIME", exe)
                .env(
                    "TRURETURING_REPORT_INSTALL_FD",
                    guard.as_raw_fd().to_string(),
                )
                .env_remove(WORKER_PYTHON);
            child
        } else {
            let Some(python) = executable(root, &path, "python3") else {
                // Search only the filtered PATH. Like execvp, skip entries
                // that cannot contain a program, including non-directories.
                use std::io::ErrorKind::{NotADirectory, NotFound, PermissionDenied};
                let error = path.iter().find_map(|dir| {
                    match fs::metadata(root.join(dir).join("python3")) {
                        Err(e) if matches!(e.kind(), NotFound | NotADirectory) => None,
                        Err(e) => Some(e),
                        Ok(_) => Some(PermissionDenied.into()),
                    }
                });
                return Ok(exec_error(
                    "Report worker",
                    error.unwrap_or_else(|| NotFound.into()),
                ));
            };
            let mut child = command(&python);
            child
                .arg("-B")
                .arg(&script)
                .args(tail)
                .env(WORKER_PYTHON, python);
            child
        };
        for tool in ["git", "dotnet", "python3", "bash"] {
            symlink(exe, stage.path().join(tool))?;
        }
        child
            .current_dir(root)
            .env(PRODUCER_DLL, &dll)
            .env(READER_DLL, &dll)
            .env(READER_HOST, root)
            .env_remove("STRATALINT_LEAN_CACHE_DONOR_REPOSITORY")
            .env_remove(crate::lake::git::STAGE)
            .env_remove("TRURETURING_SHARD_READER_DOTNET")
            .env(READER_GIT, git)
            .env_remove("TRURETURING_REPORT_CHECKOUT_FD")
            .env(WORKER_STAGE, stage.path());
        child.env(
            "PATH",
            env::join_paths(
                std::iter::once(stage.path()).chain(path.iter().map(PathBuf::as_path)),
            )?,
        );
        let result = run_report(&mut child, &guard, &mask);
        stage.close()?;
        result
    }

    fn selected(
        root: &Path,
        exe: &Path,
        invoked: &OsStr,
        args: &[OsString],
    ) -> Option<std::process::Command> {
        let words: Vec<_> = args.iter().map(|arg| arg.as_bytes()).collect();
        let (name, start) = super::inspector(
            &words,
            root.join(NATIVE).as_os_str().as_bytes(),
            root.join(MATERIALS).as_os_str().as_bytes(),
        )?;
        let (_, companion) = binding(root, exe, invoked, "python3")?;
        let mut child = command(companion);
        child.arg(name).args(&args[start..]);
        Some(child)
    }

    fn binding(root: &Path, exe: &Path, invoked: &OsStr, tool: &str) -> Option<(PathBuf, PathBuf)> {
        let stage = PathBuf::from(env::var_os(WORKER_STAGE)?);
        let shim = stage.join(tool);
        let path: Vec<_> = env::split_paths(&env::var_os("PATH")?).collect();
        let own_stage = private_stage(&stage)
            && stage.parent()? == root.join("build/tools-releases")
            && (invoked == tool || invoked == shim.as_os_str())
            && executable(root, &path, tool)? == shim
            && fs::read_link(&shim).ok()? == exe
            && executable(root, &path, "dotnet")? == stage.join("dotnet")
            && fs::read_link(stage.join("dotnet")).ok()? == exe
            // Lake prepends lean-git to PATH while retaining the worker shim.
            && fs::read_link(stage.join("git")).ok()? == exe;
        let package = exe.parent()?;
        let companion = package.join(COMPANION);
        let dll = env::var_os(PRODUCER_DLL)?;
        let own_reader = Some(&dll) == env::var_os(READER_DLL).as_ref()
            && managed_reader(package).ok()?.as_os_str() == dll;
        if !super::bound(
            env::current_dir().ok()? == root,
            own_stage,
            own_reader,
            matches!(source_pin(root), Ok(false)),
            require_file(&companion).is_ok(),
        ) {
            return None;
        }
        Some((stage, companion))
    }

    fn facet_binding(root: &Path, exe: &Path, invoked: &OsStr) -> Option<(PathBuf, PathBuf)> {
        let (stage, companion) = binding(root, exe, invoked, "bash")?;
        let path: Vec<_> = env::split_paths(&env::var_os("PATH")?).collect();
        let git = PathBuf::from(env::var_os(READER_GIT)?);
        let own_git = executable(root, &path, "git")? == stage.join("git")
            && git.is_absolute()
            && git.canonicalize().ok()? != exe;
        let own_python = executable(root, &path, "python3")? == stage.join("python3")
            && fs::read_link(stage.join("python3")).ok()? == exe;
        let full = env::var_os("FULL_BUILD").as_deref() == Some(OsStr::new("1"));
        if !super::facet_stage(full, own_git, own_python) {
            return None;
        }
        Some((stage, companion))
    }

    // The pinned facets reader launches the shard with a relative script
    // name. Never interpret a general shell command or read the script.
    fn facet(exe: &Path, invoked: &OsStr, args: &[OsString]) -> Option<u8> {
        let root = PathBuf::from(env::var_os(READER_HOST)?);
        let (stage, _) = facet_binding(&root, exe, invoked)?;
        crate::lake::launch_shard(&root, &stage, args)
    }

    fn extract(root: &Path, exe: &Path) -> Result<u8> {
        use std::io::{self, Seek};
        use std::process::Stdio;

        #[derive(serde::Deserialize)]
        #[serde(deny_unknown_fields)]
        struct Members {
            reports: Vec<String>,
            inputs: Vec<String>,
        }

        let (stage, companion) =
            facet_binding(root, exe, OsStr::new("bash")).ok_or("unbound Report extraction")?;
        let request: Members = serde_json::from_reader(io::stdin().lock())?;
        // No named request exists during encoding. A file also avoids
        // blocking on a full pipe while reading the companion's stdout.
        let mut input = tempfile::tempfile()?;
        serde_json::to_writer(&mut input, &(request.reports, request.inputs))?;
        input.rewind()?;
        let output = command(companion)
            .arg("report-facet-members")
            .stdin(input)
            .stderr(Stdio::inherit())
            .output()?;
        if !output.status.success() {
            use std::os::unix::process::ExitStatusExt;
            // The host propagated CalledProcessError.returncode through
            // SystemExit, including the low byte of a negative signal.
            return Ok(match output.status.signal() {
                Some(signal) => (-signal) as u8,
                None => exit_status(output.status),
            });
        }
        if output.stdout.is_empty() || !output.stdout.is_ascii() {
            return Err("invalid Report member document".into());
        }
        Ok(crate::lake::launch_members(root, &stage, &output.stdout))
    }

    // A nested child may change directory and lose the binding variables.
    // The private shim still identifies the checkout for rejection only.
    fn shim_checkout(exe: &Path, invoked: &OsStr) -> Option<PathBuf> {
        let shim = Path::new(invoked);
        let name = shim.file_name()?;
        let path = env::var_os("PATH").unwrap_or_default();
        let stage = shim
            .parent()
            .map(Path::to_owned)
            .into_iter()
            .chain(env::split_paths(&path))
            .find(|dir| {
                private_stage(dir) && fs::read_link(dir.join(name)).ok().as_deref() == Some(exe)
            })?;
        Some(stage.parent()?.parent()?.parent()?.to_owned())
    }

    // Bash first opens the argument in the working directory. Only a
    // missing bare name gets a PATH search, for a readable script (not
    // necessarily executable). Python never does this for a script.
    fn script_identity(script: &Path, shell: bool) -> Option<(u64, u64)> {
        use rustix::fs::{access, Access};
        let local = fs::metadata(script);
        if super::search_script_path(
            shell,
            !script.as_os_str().as_bytes().contains(&b'/'),
            matches!(&local, Err(e) if e.kind() == std::io::ErrorKind::NotFound),
        ) {
            return env::split_paths(&env::var_os("PATH")?).find_map(|dir| {
                let path = dir.join(script);
                let m = fs::metadata(&path).ok()?;
                (m.is_file() && access(&path, Access::READ_OK).is_ok())
                    .then_some((m.dev(), m.ino()))
            });
        }
        local.ok().map(|m| (m.dev(), m.ino()))
    }

    // Native dispatch already had its chance. Do not pass failed bindings
    // or malformed calls back to the scripts kept for the Report fingerprint.
    fn check_forwarding(
        exe: &Path,
        invoked: &OsStr,
        cwd: &Path,
        args: &[OsString],
        shell: bool,
    ) -> Result<()> {
        let words: Vec<_> = args.iter().map(|w| w.as_bytes()).collect();
        let Some(index) = super::script_index(&words, shell) else {
            return Ok(());
        };
        let script = Path::new(&args[index]);
        let actual = script_identity(script, shell);
        let root =
            shim_checkout(exe, invoked).or_else(|| env::var_os(READER_HOST).map(PathBuf::from));
        for name in [CACHE_LAUNCHER, NATIVE, MATERIALS] {
            for base in std::iter::once(cwd)
                .chain(root.as_deref())
                .chain(exe.parent())
            {
                let original = base.join(name);
                if super::reserved_script(
                    script == Path::new(name) || script == original,
                    actual,
                    fs::metadata(&original).ok().map(|m| (m.dev(), m.ino())),
                ) {
                    return Err("unbound Report script".into());
                }
            }
        }
        Ok(())
    }

    pub(super) fn proxy(invoked: &OsStr, args: &[OsString]) -> Result<u8> {
        let exe = env::current_exe()?.canonicalize()?;
        let name = Path::new(invoked).file_name().and_then(OsStr::to_str);
        if name == Some("bash") {
            if let Some(code) = facet(&exe, invoked, args) {
                return Ok(code);
            }
            let cwd = env::current_dir()?;
            check_forwarding(&exe, invoked, &cwd, args, true)?;
            let Some(bash) = executable(&cwd, &search_path(&cwd, &exe), "bash") else {
                return Ok(exec_error("bash", std::io::ErrorKind::NotFound.into()));
            };
            return Ok(exec_error(
                "bash",
                std::process::Command::new(bash)
                    .arg0(invoked)
                    .args(args)
                    .exec(),
            ));
        }
        if name == Some("dotnet") {
            // Keep the shim first on PATH so even a stale request cannot
            // reach a system .NET host.
            return Err("missing shard reader command".into());
        }
        if let Some(name @ "git") = name {
            if let Some(code) = crate::lake::git::proxy(&exe, args) {
                return Ok(code);
            }
            let program =
                PathBuf::from(env::var_os(READER_GIT).ok_or("missing shard reader command")?);
            if !program.is_absolute() || program.canonicalize().as_deref().ok() == Some(&exe) {
                return Err(format!("invalid shard reader {name}").into());
            }
            return Ok(exec_error(
                name,
                command(program).arg0(name).args(args).exec(),
            ));
        }
        let root = env::var_os(READER_HOST).map(PathBuf::from);
        let mut child = match root
            .as_deref()
            .and_then(|root| selected(root, &exe, invoked, args))
        {
            Some(child) => child,
            None => {
                let cwd = env::current_dir()?;
                check_forwarding(&exe, invoked, &cwd, args, false)?;
                let python = env::var_os(WORKER_PYTHON)
                    .map(PathBuf::from)
                    .filter(|p| {
                        !p.parent().is_some_and(private_stage)
                            && p.canonicalize().as_deref().ok() != Some(&exe)
                    })
                    .or_else(|| executable(&cwd, &search_path(&cwd, &exe), "python3"));
                let Some(python) = python else {
                    return Ok(exec_error("python3", std::io::ErrorKind::NotFound.into()));
                };
                let mut child = command(python);
                child.args(args);
                child
            }
        };
        Ok(exec_error("python3", child.exec()))
    }

    pub(super) fn run(host: &OsString, args: &[OsString]) -> Result<u8> {
        let root = Path::new(host).canonicalize()?;
        let exe = env::current_exe()?.canonicalize()?;
        let package = exe.parent().ok_or("missing release directory")?;
        let readers = package.join(READERS);
        require_file(&readers.join("lean_generation_facets.py"))?;
        let exact = matches!(args, [entry] if entry == "prepare");
        if !exact && args.len() == 1 {
            if super::extract_request(
                &[args[0].as_bytes()],
                env::var_os("INPUT_OPERATION")
                    .unwrap_or_default()
                    .as_bytes(),
                has_targets(),
                env::var_os(READER_HOST).as_deref() == Some(root.as_os_str()),
            ) {
                return extract(&root, &exe);
            }
        }
        if let [verb, tail @ ..] = args {
            if verb == "publish" {
                return launch(&root, &exe, package, None, tail);
            }
        }
        let run = matches!(args, [entry, _, ..] if entry == "run");
        match request(exact, run, exact && source_pin(&root)?) {
            Request::Run => return launch(&root, &exe, package, Some(&args[1]), &args[2..]),
            Request::Invalid => {
                return Err(
                    "expected report-worker prepare, extract or run SCRIPT [ARGS...]".into(),
                )
            }
            Request::Historical => {
                return Err("historical Report sources use their pinned workspace".into())
            }
            Request::Prepare => prepare(&root, package)?,
        }
        publish_paths(&root, &readers)?;
        println!("{}", reader_path(&readers, false)?);
        Ok(0)
    }
}

#[cfg(not(verus_keep_ghost))]
fn main() -> std::process::ExitCode {
    use std::os::unix::ffi::OsStrExt;
    let mut cli = std::env::args_os();
    let invoked = cli.next().unwrap_or_default();
    let args: Vec<_> = cli.collect();
    let result = if std::path::Path::new(&invoked)
        .file_name()
        .is_some_and(|name| {
            name == "python3" || name == "git" || name == "dotnet" || name == "bash"
        }) {
        native::proxy(&invoked, &args)
    } else {
        match args.as_slice() {
            [probe] if probe == "--report-publish-protocol" => {
                println!("report-publish-v1");
                Ok(0)
            }
            [flag, root, entry, authorization]
                if flag == "--host-root"
                    && host_argument(root.as_bytes())
                    && actions_request(entry.as_bytes(), authorization.as_bytes()) =>
            {
                return lake::ensure(std::path::Path::new(root)).into();
            }
            [flag, root, entry, args @ ..]
                if flag == "--host-root"
                    && host_argument(root.as_bytes())
                    && entry == "report-worker" =>
            {
                native::run(root, args)
            }
            _ => {
                eprintln!("Usage: trureturing-report-worker --host-root HOST (prepare-dependencies FULL_BUILD=1 | report-worker prepare | report-worker extract | report-worker publish work [ARGS...] | report-worker run SCRIPT [ARGS...])");
                return 2.into();
            }
        }
    };
    result
        .unwrap_or_else(|error| {
            eprintln!("report-worker: {error}");
            1
        })
        .into()
}
