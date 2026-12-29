#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
mod build_work;
#[path = "../../src/byte_match.rs"]
mod byte_match;
mod dispatch;
mod git;
#[path = "../../../../compiler-cache/src/git_inventory.rs"]
mod git_inventory;
mod interface;
// The full shard writer is only dispatched by the Report worker.
#[cfg_attr(
    not(verus_keep_ghost),
    expect(dead_code, reason = "worker-only shard command")
)]
#[path = "../../src/lake/mod.rs"]
mod lake;
#[cfg(not(verus_keep_ghost))]
use lake::guard;
#[path = "../../../../compiler-cache/src/inspector_prepare.rs"]
mod inspector_prepare;
#[path = "../../src/inspector_json.rs"]
mod inspector_rows;
#[path = "../../src/interrupt.rs"]
mod interrupt;
// Use the same registered paths as scoped Report preparation. Output checks
// and material lookups are private to the scoped writer.
#[cfg_attr(not(verus_keep_ghost), expect(unused_imports, dead_code))]
#[expect(
    clippy::manual_range_contains,
    clippy::nonminimal_bool,
    reason = "shared Verus predicates mirror the Report path grammar"
)]
#[path = "../../../report-prepare/src/inventory.rs"]
mod inventory;
#[path = "../../../../compiler-cache/src/observer_file.rs"]
mod observer_io;
mod ordinary;
#[path = "../../../../compiler-cache/src/input_bytes.rs"]
mod publication_policy;
#[path = "../../src/reader_git.rs"]
mod reader_git;
mod regenerate;
#[expect(
    clippy::char_lit_as_u8,
    clippy::ptr_arg,
    reason = "shared Verus glob matches its byte grammar and proves the mutable vector update"
)]
#[path = "../../../../compiler-cache/src/report_glob.rs"]
mod report_glob;
mod scoped_inputs;
mod sparse;
#[path = "../../../../compiler-cache/src/unique_json.rs"]
mod unique_json;
#[cfg_attr(
    not(verus_keep_ghost),
    expect(
        dead_code,
        reason = "no scoped reference closure in ordinary preparation"
    )
)]
#[path = "../../../../compiler-cache/src/utility_inputs.rs"]
mod utility_inputs;
#[path = "../../../../compiler-cache/src/utility_snapshot.rs"]
mod utility_snapshot;
mod view;
mod work_policy;
// The worker and runtime also use archive admission and reader adapters.
// Preparation only accepts a checkout without an aggregate issuer.
#[cfg_attr(
    not(verus_keep_ghost),
    expect(dead_code, reason = "shared workspace archive and reader entry points")
)]
#[path = "../../src/workspace.rs"]
mod workspace;

#[cfg(not(verus_keep_ghost))]
const CLEAR_CACHE_ENV: [&str; 0] = [];

#[path = "../../src/cache_profile.rs"]
mod cache_profile;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(same => ensures
    same == (dev == expected_dev && inode == expected_inode),
))]
fn same_file(dev: u64, inode: u64, expected_dev: u64, expected_inode: u64) -> bool {
    dev == expected_dev && inode == expected_inode
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (host && (count == 0 || count == 1 && regenerate)),
))]
fn prepare_request(host: bool, count: usize, regenerate: bool) -> bool {
    host && (count == 0 || count == 1 && regenerate)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (mode && selected && workspace && reading && writing),
))]
fn admitted(mode: bool, selected: bool, workspace: bool, reading: bool, writing: bool) -> bool {
    reader_request(mode, selected, workspace, reading) && writing
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (mode && selected && workspace && reading),
))]
fn reader_request(mode: bool, selected: bool, workspace: bool, reading: bool) -> bool {
    mode && selected && workspace && reading
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (local && plan && shape && selected),
))]
fn scoped_request(local: bool, plan: bool, shape: bool, selected: bool) -> bool {
    local && plan && shape && selected
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (full && !sparse && selected && (modules || programs)),
))]
fn ordinary_request(
    full: bool,
    sparse: bool,
    selected: bool,
    modules: bool,
    programs: bool,
) -> bool {
    full && !sparse && selected && (modules || programs)
}

#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::{
        cache_profile::{identify, Profile},
        workspace::native::*,
    };
    use std::env;
    use std::ffi::{OsStr, OsString};
    use std::fs::{self, File, TryLockError};
    use std::os::unix::ffi::OsStrExt;
    use std::path::{Path, PathBuf};
    use std::process::Command;

    const FROZEN: &str = include_str!("../../frozen-inputs.txt");
    const INSTALLED: &str = "TRURETURING_CACHE_PREPARE_INSTALLED_ROOT";
    pub(crate) const VIEW: &str = "TRURETURING_CACHE_VIEW_DRIVER";
    const REGENERATOR: &str = "STRATALINT_LEAN_REGENERATION_DRIVER";
    const PRODUCER: &str = "STRATALINT_LEAN_PRODUCER_DLL";

    fn profile(package: &Path) -> Result<Profile> {
        let inputs = |p: Profile| -> Result<bool> {
            let path = package.join(p.inputs());
            if kind(&path)?.is_none() {
                return Ok(false);
            }
            require_file(&path)?;
            Ok(true)
        };
        identify(inputs(Profile::Work)?, inputs(Profile::Prepare)?)
            .ok_or_else(|| "missing or ambiguous cache preparation inputs".into())
    }

    fn snapshot(root: &Path) -> Result<()> {
        if directories(root, Path::new("Meta"), false)? && kind(&root.join(ISSUER))?.is_some() {
            return Err("Meta/tools-release.json is present, use the aggregate host route".into());
        }
        host_inputs(root)
    }

    fn stage(package: &Path, temporary: &Path, profile: Profile) -> Result<Vec<PathBuf>> {
        let files = crate::cache_profile::manifest();
        if fs::read(package.join("runtime-files.txt"))? != files.as_bytes() {
            return Err("package source manifest differs from the runtime executable".into());
        }
        files
            .lines()
            .chain(FROZEN.lines())
            .filter(|name| name.starts_with("tools/"))
            .chain([profile.inputs()])
            .map(|name| {
                let path = Path::new(name);
                let parent = path.parent().unwrap();
                directories(package, parent, false)?;
                require_file(&package.join(path))?;
                directories(temporary, parent, true)?;
                fs::copy(package.join(path), temporary.join(path))?;
                Ok(path.to_owned())
            })
            .collect()
    }

    fn prepare(root: &Path, exe: &Path, profile: Profile, regenerate: bool) -> Command {
        // Only the fixed Report reader runs after the selected preparation phases.
        let mut driver = command(exe);
        driver.current_dir(root);
        if profile == Profile::Work {
            driver.env_remove(INSTALLED);
        }
        driver
            .arg("prebuilt-reader")
            .arg(root)
            .arg(if regenerate { "regenerate" } else { "build" })
            .env(VIEW, exe);
        if regenerate {
            driver.env(REGENERATOR, exe);
        }
        driver
    }

    fn run(host: &OsStr, regenerate: bool) -> Result<u8> {
        let root = Path::new(host).canonicalize()?;
        snapshot(&root)?;
        let exe = env::current_exe()?.canonicalize()?;
        let package = exe.parent().unwrap();
        let selected = profile(package)?;
        let config = reg_config(&root)?;
        let interfaces = interface_tools(&config)?;
        let pin = "reg-workspace.toml";
        let tool = "http:trureturing-reg-workspace";
        install_tool(&config, pin, tool)?;
        let workspace = which(&config, pin, tool, "trureturing-reg-workspace")?;
        let (cache, guard) = shared_guard(&root)?;
        let temp = tempfile::Builder::new()
            .prefix(".compiled-judge-runtime-")
            .tempdir_in(cache)?;
        let mut paths = stage(package, temp.path(), selected)?;
        prepare_reg(&workspace, &root, temp.path(), &config, &interfaces)?;
        paths.extend(OVERRIDES.map(PathBuf::from));
        let mut driver = prepare(&root, &exe, selected, regenerate);
        let producer = if let Some(dll) = env::var_os(PRODUCER).filter(|p| !p.is_empty()) {
            PathBuf::from(dll)
        } else {
            let dll = package.join("managed/StrataLint.Lean.dll");
            require_file(&dll)?;
            dll
        };
        driver.env(PRODUCER, &producer);
        driver.env(REG_CONFIG, &config).envs(interfaces);
        install_snapshot(&root, temp.path(), &paths, &guard, false, snapshot)?;
        let result =
            crate::ordinary::run(&root, &mut driver, &guard, &producer, regenerate, selected);
        drop(temp);
        drop(guard);
        Ok(result.unwrap_or_else(|error| {
            crate::lake::scoped::notice(format_args!("lean-report build: {error}"));
            if error.is::<crate::sparse::FieldError>() {
                1
            } else {
                2
            }
        }))
    }

    // The prebuilt reader owns the writer and the launcher holds the install
    // lock. Never create a lock file here or wait on the enclosing invocation.
    // A conflicting flock alone does not identify its owner. Also bind the
    // callback to the selected package, host and private prebuilt workspace.
    fn guards(root: &Path, home: &Path) -> Result<(bool, bool)> {
        let install = root.join("build/tools-releases/install.lock");
        let lake = root.join(".lake");
        let writer = crate::guard::path(&lake, &home.join(".cache/stratalint-lean-cache-guards"));
        require_file(&install)?;
        require_file(&writer)?;
        let reading = matches!(
            File::open(install)?.try_lock(),
            Err(TryLockError::WouldBlock)
        );
        let writing = matches!(
            File::open(writer)?.try_lock_shared(),
            Err(TryLockError::WouldBlock)
        );
        Ok((reading, writing))
    }

    fn installed(root: &Path, exe: &Path) -> Result<bool> {
        let inputs = profile(exe.parent().unwrap())?.inputs();
        let installed = root.join(inputs);
        require_file(&installed)?;
        Ok(fs::read(installed)? == fs::read(exe.parent().unwrap().join(inputs))?)
    }

    pub(crate) fn full_build() -> bool {
        env::var_os("FULL_BUILD").as_deref() == Some(OsStr::new("1"))
    }

    pub(crate) fn locked(root: &Path, exe: &Path, workspace: bool, mode: bool) -> Result<()> {
        let bound = installed(root, exe)?;
        let home = env::home_dir().ok_or("missing writer guard directory")?;
        let (reading, writing) = guards(root, &home)?;
        if !super::admitted(mode, bound, workspace, reading, writing) {
            return Err("expected a locked Report workspace".into());
        }
        Ok(())
    }

    // There is no generic writer CLI. Recheck the three shapes after crossing
    // each process boundary, before any retirement or child invocation.
    fn scoped_command(root: &Path, argv: &[OsString]) -> bool {
        match argv {
            [lake, level, rest @ ..] if lake == "lake" && level == "--log-level=error" => {
                let names = match rest {
                    [build, names @ ..] if build == "build" => names,
                    [flag, dir, build, names @ ..]
                        if flag == "-d"
                            && build == "build"
                            && ["Reg", "tools/lean-inspector", "tools/lean-inspector-reg"]
                                .iter()
                                .any(|d| root.join(d) == Path::new(dir)) =>
                    {
                        names
                    }
                    _ => return false,
                };
                !names.is_empty()
                    && names
                        .iter()
                        .all(|name| crate::ordinary::target(name.as_bytes()))
            }
            [action] => action == "inputs",
            [python, flag, script, action, targets, roots] => {
                python == "python3"
                    && flag == "-B"
                    && Path::new(script) == root.join("tools/lean-inspector/build_inputs.py")
                    && action == "compile-scope-with-writer"
                    && targets == "--targets"
                    && crate::sparse::scope(roots.is_empty(), roots.len()) == Some(true)
            }
            _ => false,
        }
    }

    fn scoped(args: &[OsString]) -> Result<u8> {
        let [host, command @ ..] = args else {
            return Err("expected a scoped Report request".into());
        };
        let root = env::current_dir()?;
        let exe = env::current_exe()?.canonicalize()?;
        let plan = env::var_os("LEAN_CACHE_SPARSE_PLAN").unwrap_or_default();
        let mode = super::scoped_request(
            env::var_os("FULL_BUILD").as_deref() == Some(OsStr::new("0")),
            !plan.is_empty(),
            scoped_command(&root, command),
            Path::new(host) == root && env::var_os(VIEW).as_deref() == Some(exe.as_os_str()),
        );
        if !mode {
            return Err("expected a scoped cache preparation command".into());
        }
        let workspace = kind(&root.join("tools/lean-inspector-reg"))?.is_some_and(|k| k.is_dir());
        check_reader(&root, &exe, workspace, mode)?;
        let mut argv = command.to_vec();
        if argv[0] == "inputs" {
            // Stay in the admitted writer's local process group and compute
            // allowance. The callback checks both locks before producing data.
            argv = vec![exe.into_os_string(), "scoped-inputs".into(), host.clone()];
        } else if argv[0] == "lake" {
            let lake = env::var_os("LAKE_BIN").ok_or("missing selected Lake executable")?;
            if !Path::new(&lake).is_absolute() || !Path::new(&lake).is_file() {
                return Err("expected an absolute installed Lake executable".into());
            }
            argv[0] = lake;
        }
        let mut owner = None;
        crate::lake::scoped::run(
            &root,
            &argv,
            crate::dispatch::forward_group,
            || crate::sparse::matches_plan(&root, &plan, command),
            |cmd, writer| {
                if command[0] == "inputs" {
                    owner = Some(crate::scoped_inputs::attach(cmd, writer)?);
                }
                Ok(())
            },
        )
    }

    fn scoped_inputs(host: &OsStr) -> Result<u8> {
        let root = env::current_dir()?;
        let exe = env::current_exe()?.canonicalize()?;
        let plan = env::var_os("LEAN_CACHE_SPARSE_PLAN").unwrap_or_default();
        let local = env::var_os("FULL_BUILD").as_deref() == Some(OsStr::new("0"));
        let mode = crate::scoped_inputs::request(
            local,
            !plan.is_empty(),
            Path::new(host) == root,
            env::var_os(VIEW).as_deref() == Some(exe.as_os_str()),
        );
        let workspace = kind(&root.join("tools/lean-inspector-reg"))?.is_some_and(|k| k.is_dir());
        locked(&root, &exe, workspace, mode)?;
        let home = env::home_dir().ok_or("missing writer guard directory")?;
        let path = crate::guard::path(
            &root.join(".lake"),
            &home.join(".cache/stratalint-lean-cache-guards"),
        );
        let _writer = crate::scoped_inputs::inherited(&path, &std::io::stdin())?;
        if !crate::sparse::matches_plan(&root, &plan, &["inputs".into()])? {
            return Err("scoped inputs differ from the selected preparation plan".into());
        }
        let profile = profile(exe.parent().unwrap())?;
        let signals = crate::interrupt::start(crate::interrupt::record)?;
        let result = crate::scoped_inputs::run(&root, profile, env::var_os(PRODUCER).as_deref());
        if let Some(code) = signals.finish() {
            return Ok(code);
        }
        result?;
        Ok(0)
    }

    // This read runs before either writer, inside the parent's timed group.
    fn ordinary_inputs(host: &OsStr) -> Result<u8> {
        let root = env::current_dir()?;
        let exe = env::current_exe()?.canonicalize()?;
        let selected =
            Path::new(host) == root && env::var_os(VIEW).as_deref() == Some(exe.as_os_str());
        let plan = env::var_os("LEAN_CACHE_SPARSE_PLAN").unwrap_or_default();
        let mode = selected && crate::ordinary::ordinary(full_build(), plan.len()) == Some(true);
        let workspace = kind(&root.join("tools/lean-inspector-reg"))?.is_some_and(|k| k.is_dir());
        check_reader(&root, &exe, workspace, mode)?;
        // Git receives the same group signal. Keep its owner alive to reap
        // it, including during timeout's grace period. An interrupted read
        // has priority over both a partial snapshot and an error from Git.
        let signals = crate::interrupt::start(crate::interrupt::record)?;
        let files = crate::utility_snapshot::runtime::capture(false);
        if let Some(code) = signals.finish() {
            return Ok(code);
        }
        let rows = crate::ordinary::claim_rows(files?)?;
        serde_json::to_writer(std::io::stdout().lock(), &rows)?;
        Ok(0)
    }

    fn ordinary(args: &[OsString]) -> Result<u8> {
        let [host, request @ ..] = args else {
            return Err("expected a full preparation request".into());
        };
        let root = env::current_dir()?;
        let exe = env::current_exe()?.canonicalize()?;
        let manifest = match request {
            [action, path, digest] if action == "modules" => Some((Path::new(path), digest)),
            _ => None,
        };
        let selected =
            Path::new(host) == root && env::var_os(VIEW).as_deref() == Some(exe.as_os_str());
        let programs =
            request.first().is_some_and(|name| name == "lake") && scoped_command(&root, request);
        let mode = super::ordinary_request(
            full_build(),
            env::var_os("LEAN_CACHE_SPARSE_PLAN").is_some_and(|s| !s.is_empty()),
            selected,
            manifest.is_some(),
            programs,
        );
        if !mode {
            return Err("expected a full cache preparation command".into());
        }
        let workspace = kind(&root.join("tools/lean-inspector-reg"))?.is_some_and(|k| k.is_dir());
        check_reader(&root, &exe, workspace, mode)?;
        let mut argv = match manifest {
            Some((path, _)) => vec![
                "lake".into(),
                "--log-level=error".into(),
                "-d".into(),
                root.join("tools/lean-inspector-reg").into(),
                "script".into(),
                "run".into(),
                "leanInspector/compileReportModules".into(),
                path.into(),
            ],
            None => request.to_vec(),
        };
        // Use the pinned executable for the actual write as well as for helpers.
        argv[0] = crate::sparse::installed_lake(&root)?.into_os_string();
        crate::lake::scoped::full(&root, &argv, crate::dispatch::forward_group, || {
            if let Some((path, digest)) = manifest {
                return crate::ordinary::verify_modules(path, digest);
            }
            if !crate::dispatch::selected(&root, request, &crate::ordinary::requested()?) {
                return Err("full command differs from the selected preparation group".into());
            }
            Ok(())
        })
    }

    fn cancellation() -> Result<Option<crate::dispatch::Relay>> {
        let mut relay = env::var_os(crate::lake::prebuilt::CANCEL)
            .as_deref()
            .map(crate::dispatch::Relay::open)
            .transpose()?;
        if let Some(channel) = &mut relay {
            channel.poll()?;
        }
        Ok(relay)
    }

    fn check_reader(root: &Path, exe: &Path, workspace: bool, mode: bool) -> Result<()> {
        let install = root.join("build/tools-releases/install.lock");
        require_file(&install)?;
        let reading = matches!(
            File::open(install)?.try_lock(),
            Err(TryLockError::WouldBlock)
        );
        if !super::reader_request(mode, installed(root, exe)?, workspace, reading) {
            return Err("expected installed Report inputs under the installation lock".into());
        }
        Ok(())
    }

    fn prebuilt(args: &[OsString], view: Option<&Path>) -> Result<u8> {
        let [host, mode, lake, targets @ ..] = args else {
            return Err("expected the prebuilt report request".into());
        };
        let root = env::current_dir()?;
        let exe = env::current_exe()?.canonicalize()?;
        let regenerate = mode == "regenerate";
        let selected = env::var_os("LAKE_BIN")
            .filter(|s| !s.is_empty())
            .or_else(|| crate::sparse::which(&root, "lake").map(Into::into));
        if Path::new(host) != root
            || env::var_os(VIEW).as_deref() != Some(exe.as_os_str())
            || (!regenerate && mode != "build")
            || selected.as_ref() != Some(lake)
            || !crate::view::targets(regenerate, targets)
        {
            return Err("expected the cache preparation report request".into());
        }
        let host_dir = root.join("tools/lean-inspector-reg");
        let workspace = kind(&host_dir)?.is_some_and(|k| k.is_dir());
        let Some(view) = view else {
            check_reader(&root, &exe, workspace, full_build())?;
            return crate::lake::prebuilt::run(&root, &exe, args, crate::dispatch::forward);
        };
        locked(&root, &exe, workspace, full_build())?;
        let mut relay = cancellation()?;
        crate::view::run(&root, view, |view| {
            if let Some(channel) = &mut relay {
                channel.poll()?;
                if let Some(code) = crate::interrupt::signal_exit() {
                    return Ok(code);
                }
            }
            let mut args = vec![
                host.clone(),
                lake.clone(),
                "--log-level=error".into(),
                "-d".into(),
                view.into(),
                "build".into(),
            ];
            args.extend_from_slice(targets);
            if regenerate {
                callback(&args)?;
                Ok(crate::regenerate::run(&args, relay.as_mut()))
            } else {
                Ok(exit_status(crate::regenerate::launch(
                    &root,
                    &args[1..],
                    false,
                    relay.as_mut(),
                )?))
            }
        })
    }

    fn callback(args: &[OsString]) -> Result<()> {
        let [host, lake, level, flag, directory, build, target] = args else {
            return Err("expected the prebuilt report build".into());
        };
        let root = env::current_dir()?;
        let exe = env::current_exe()?.canonicalize()?;
        let driver = env::var_os(REGENERATOR);
        let view = Path::new(directory);
        if Path::new(host) != root
            || driver.as_deref() != Some(exe.as_os_str())
            || lake.is_empty()
            || level != "--log-level=error"
            || flag != "-d"
            || build != "build"
            || target != ":moduleReports"
        {
            return Err("expected the cache preparation callback".into());
        }
        let workspace = crate::view::private(&root, view)?;
        locked(&root, &exe, workspace, full_build())
    }

    pub(super) fn main(args: &[OsString]) -> u8 {
        let name = env::args_os().next();
        let invoked = name.as_deref().and_then(|arg| Path::new(arg).file_name());
        if invoked == Some(OsStr::new("git")) {
            return crate::git::run(args).unwrap_or_else(|error| {
                eprintln!("lean-git: {error}");
                2
            });
        }
        if invoked == Some(OsStr::new("lake")) {
            return crate::interface::run(args).unwrap_or_else(|error| {
                eprintln!("lean-inspector-native: {error}");
                1
            });
        }
        const NAME: &str = "trureturing-compiled-judge-runtime";
        match args {
            [op, host] if op == "scoped-inputs" => {
                return scoped_inputs(host).unwrap_or_else(|e| {
                    eprintln!("lean-inspector-native: {e}");
                    1
                });
            }
            [op, host] if op == "ordinary-inputs" => {
                return ordinary_inputs(host).unwrap_or_else(|error| {
                    eprintln!("LEAN_UTILITY_INPUT_INVALID {error}");
                    2
                });
            }
            [op, rest @ ..]
                if op == "prebuilt-reader" || op == "scoped-reader" || op == "full-reader" =>
            {
                return crate::dispatch::foreground(|| {
                    if op == "prebuilt-reader" {
                        prebuilt(rest, None)
                    } else if op == "full-reader" {
                        ordinary(rest)
                    } else {
                        scoped(rest)
                    }
                })
                .unwrap_or_else(|error| {
                    eprintln!("LEAN_PRODUCER_FAILED {error}");
                    2
                });
            }
            [op, directory, rest @ ..] if op == "prebuilt-workspace" => {
                return crate::dispatch::foreground(|| prebuilt(rest, Some(Path::new(directory))))
                    .unwrap_or_else(|error| {
                        eprintln!("lean-inspector-native: {error}");
                        1
                    });
            }
            [op, rest @ ..] if op == "regenerate" => {
                if let Err(error) = callback(rest) {
                    eprintln!("{NAME}: {error}");
                    return 2;
                }
                return crate::regenerate::run(rest, None);
            }
            [flag, root, op, tail @ ..] if flag == "--host-root" && op == "prepare-cache" => {
                let regen = tail.first().is_some_and(|arg| arg == "--regenerate");
                let host = !root.is_empty() && !root.as_bytes().starts_with(b"--");
                if super::prepare_request(host, tail.len(), regen) {
                    return run(root, regen).unwrap_or_else(|error| {
                        eprintln!("{NAME}: {error}");
                        1
                    });
                }
            }
            _ => {}
        }
        eprintln!("Usage: {NAME} --host-root HOST prepare-cache [--regenerate]");
        2
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn ordinary_admission_rejects_sparse_or_unbound_requests() {
            let admit = super::super::ordinary_request;
            for (modules, programs) in [(true, false), (false, true)] {
                assert!(admit(true, false, true, modules, programs));
                assert!(!admit(false, false, true, modules, programs));
                assert!(!admit(true, true, true, modules, programs));
                assert!(!admit(true, false, false, modules, programs));
            }
            assert!(!admit(true, false, true, false, false));
        }

        #[test]
        fn scoped_writer_rejects_default_builds_and_unrelated_commands() {
            let root = Path::new("/project");
            let accepts = |args: &[&str]| {
                let argv = args.iter().map(OsString::from).collect::<Vec<_>>();
                scoped_command(root, &argv)
            };
            let mut lake = vec!["lake", "--log-level=error", "build"];
            assert!(!accepts(&lake));
            for target in ["", "-K", ":moduleReports", "+Foo", "reg/../foo"] {
                lake.push(target);
                assert!(!accepts(&lake));
                lake.pop();
            }
            lake.push("reg/Reg");
            assert!(accepts(&lake));
            assert!(!accepts(&[
                "lake",
                "--log-level=error",
                "-d",
                "/elsewhere",
                "build",
                "Foo"
            ]));
            assert!(accepts(&["inputs"]));
            assert!(!accepts(&["inputs", "other"]));
            assert!(!accepts(&["sh", "-c", "exit 0"]));
            assert!(!accepts(&[
                "python3",
                "-B",
                "tools/lean-inspector/native.py",
                "prepare",
                "/other"
            ]));
            let scope = |roots: &str| {
                accepts(&[
                    "python3",
                    "-B",
                    "/project/tools/lean-inspector/build_inputs.py",
                    "compile-scope-with-writer",
                    "--targets",
                    roots,
                ])
            };
            assert!(!scope(""));
            assert!(scope(&"A".repeat(65536)));
            assert!(!scope(&"A".repeat(65537)));
        }

        #[test]
        fn recording_failures_keep_the_selected_callers_diagnostic() {
            use crate::work_policy::diagnostic;
            assert_eq!(diagnostic(Profile::Prepare), "lean-report build:");
            assert_eq!(diagnostic(Profile::Work), "LEAN_BUILD_WORK_UNKNOWN");
        }

        #[test]
        fn callback_needs_the_install_reader_and_an_exclusive_cache_writer() -> Result<()> {
            let host = tempfile::tempdir()?;
            let root = host.path();
            let (_, install) = shared_guard(root)?;
            let locks = root.join(".cache/stratalint-lean-cache-guards");
            fs::create_dir_all(&locks)?;
            let path = crate::guard::path(&root.join(".lake"), &locks);
            assert!(guards(root, root).is_err());
            assert!(!path.exists());
            let writer = File::create(path)?;
            assert_eq!(guards(root, root)?, (false, false));
            install.lock_shared()?;
            writer.lock_shared()?;
            assert_eq!(guards(root, root)?, (true, false));
            writer.unlock()?;
            writer.lock()?;
            assert_eq!(guards(root, root)?, (true, true));
            install.unlock()?;
            assert_eq!(guards(root, root)?, (false, true));
            Ok(())
        }

        #[test]
        fn direct_regenerate_cannot_delete_or_run_a_command() -> Result<()> {
            let root = tempfile::tempdir()?;
            let state = root.path().join(".lake/build/lean-inspector");
            fs::create_dir_all(&state)?;
            let report = state.join("report.zip");
            fs::write(&report, b"prior")?;
            let args = [
                "regenerate".into(),
                root.path().as_os_str().to_owned(),
                root.path().join("no-such-program").into_os_string(),
            ];
            assert_eq!(main(&args), 2);
            assert_eq!(fs::read(report)?, b"prior");
            Ok(())
        }

        #[test]
        fn package_owns_the_choice_even_when_the_host_has_both_snapshots() -> Result<()> {
            let host = tempfile::tempdir()?;
            let package = tempfile::tempdir()?;
            let exe = package.path().join("runtime");
            let profiles = [Profile::Work, Profile::Prepare];
            for dir in [host.path(), package.path()] {
                fs::create_dir_all(dir.join("tools/lean-inspector"))?;
            }
            for p in profiles {
                fs::write(host.path().join(p.inputs()), b"previous")?;
            }
            assert!(profile(package.path()).is_err());
            for p in profiles {
                let input = package.path().join(p.inputs());
                fs::write(&input, b"selected")?;
                let selected = profile(package.path())?;
                assert_eq!(selected, p);
                for regen in [false, true] {
                    let cmd = prepare(host.path(), &exe, selected, regen);
                    assert_eq!(cmd.get_program(), exe);
                    let args = vec![
                        OsStr::new("prebuilt-reader"),
                        host.path().as_os_str(),
                        OsStr::new(if regen { "regenerate" } else { "build" }),
                    ];
                    assert_eq!(cmd.get_args().collect::<Vec<_>>(), args);
                    assert_eq!(cmd.get_current_dir(), Some(host.path()));
                    let var = |key: &str| {
                        cmd.get_envs()
                            .find(|(name, _)| *name == key)
                            .map(|(_, v)| v)
                    };
                    assert_eq!(var(VIEW), Some(Some(exe.as_os_str())));
                    assert_eq!(var(REGENERATOR), regen.then_some(Some(exe.as_os_str())));
                    assert_eq!(var(INSTALLED), (p == Profile::Work).then_some(None));
                }
                fs::remove_file(input)?;
            }
            for p in profiles {
                fs::write(package.path().join(p.inputs()), b"mixed")?;
            }
            assert!(profile(package.path()).is_err());
            Ok(())
        }
    }
}

#[cfg(not(verus_keep_ghost))]
fn main() -> std::process::ExitCode {
    native::main(&std::env::args_os().skip(1).collect::<Vec<_>>()).into()
}
