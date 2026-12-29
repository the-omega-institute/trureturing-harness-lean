#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
mod build_work;
#[path = "../../src/byte_match.rs"]
mod byte_match;
mod dispatch;
// The full shard writer is only dispatched by the Report worker.
#[cfg_attr(
    not(verus_keep_ghost),
    expect(dead_code, reason = "worker-only shard command and cache provisioning")
)]
#[path = "../../src/lake/mod.rs"]
mod lake;
#[cfg(not(verus_keep_ghost))]
use lake::guard;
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
mod ordinary;
#[path = "../../src/reader_git.rs"]
mod reader_git;
mod regenerate;
mod sparse;
#[path = "../../../../compiler-cache/src/unique_json.rs"]
mod unique_json;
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

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (host && (count == 0 || count == 1 && regenerate)),
))]
fn prepare_request(host: bool, count: usize, regenerate: bool) -> bool {
    host && (count == 0 || count == 1 && regenerate)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (full && selected && workspace && reading && writing),
))]
fn admitted(full: bool, selected: bool, workspace: bool, reading: bool, writing: bool) -> bool {
    reader_request(full, selected, workspace, reading) && writing
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (full && selected && workspace && reading),
))]
fn reader_request(full: bool, selected: bool, workspace: bool, reading: bool) -> bool {
    full && selected && workspace && reading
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
    const VIEW: &str = "TRURETURING_CACHE_VIEW_DRIVER";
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
        Ok(
            crate::ordinary::run(&root, &mut driver, &guard, &producer, regenerate, selected)
                .unwrap_or_else(|error| {
                    eprintln!("lean-report build: {error}");
                    if error.is::<crate::sparse::FieldError>() {
                        1
                    } else {
                        2
                    }
                }),
        )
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

    fn locked(root: &Path, exe: &Path, workspace: bool) -> Result<()> {
        let bound = installed(root, exe)?;
        let home = env::home_dir().ok_or("missing writer guard directory")?;
        let (reading, writing) = guards(root, &home)?;
        let full = env::var_os("FULL_BUILD").as_deref() == Some(OsStr::new("1"));
        if !super::admitted(full, bound, workspace, reading, writing) {
            return Err("expected a locked prebuilt report workspace".into());
        }
        Ok(())
    }

    fn prebuilt(args: &[OsString], reader: bool) -> Result<u8> {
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
        if reader {
            let install = root.join("build/tools-releases/install.lock");
            require_file(&install)?;
            let reading = matches!(
                File::open(install)?.try_lock(),
                Err(TryLockError::WouldBlock)
            );
            let full = env::var_os("FULL_BUILD").as_deref() == Some(OsStr::new("1"));
            if !super::reader_request(full, installed(&root, &exe)?, workspace, reading) {
                return Err("expected installed Report inputs under the installation lock".into());
            }
            return crate::lake::prebuilt::run(&root, &exe, args, crate::dispatch::forward);
        }
        locked(&root, &exe, workspace)?;
        let mut relay = env::var_os(crate::lake::prebuilt::CANCEL)
            .as_deref()
            .map(crate::dispatch::Relay::open)
            .transpose()?;
        if let Some(channel) = &mut relay {
            channel.poll()?;
        }
        crate::view::run(&root, |view| {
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
        let workspace = view.parent() == Some(root.join("tools").as_path())
            && view
                .file_name()
                .is_some_and(|name| name.as_bytes().starts_with(b".report-workspace-"))
            && kind(view)?.is_some_and(|k| k.is_dir());
        locked(&root, &exe, workspace)
    }

    pub(super) fn main(args: &[OsString]) -> u8 {
        const NAME: &str = "trureturing-compiled-judge-runtime";
        match args {
            [op, rest @ ..] if op == "prebuilt-reader" => {
                return crate::dispatch::foreground(|| prebuilt(rest, true)).unwrap_or_else(
                    |error| {
                        eprintln!("LEAN_PRODUCER_FAILED {error}");
                        2
                    },
                );
            }
            [op, rest @ ..] if op == "prebuilt-workspace" => {
                return crate::dispatch::foreground(|| prebuilt(rest, false)).unwrap_or_else(
                    |error| {
                        eprintln!("lean-inspector-native: {error}");
                        1
                    },
                );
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
