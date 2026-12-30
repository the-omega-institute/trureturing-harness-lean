#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[path = "byte_match.rs"]
mod byte_match;
use self::byte_match::same_bytes;

enum Entry {
    Judge,
    Frozen,
    Build,
    ReadDependencies,
    EnsureCache,
    FetchMathlib,
    RestorePrReports,
    RestorePublishedReports,
}

// Historical restore commands select their own reader before snapshot admission.
#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures allowed == !issuer))]
fn snapshot_allowed(issuer: bool) -> bool {
    !issuer
}

/// Report production and archive restoration validate the registered producer sources.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (*selected == Entry::Frozen || *selected == Entry::EnsureCache || *selected == Entry::RestorePrReports || *selected == Entry::RestorePublishedReports)))]
fn needs_report_inputs(selected: &Entry) -> bool {
    matches!(
        selected,
        Entry::Frozen
            | Entry::EnsureCache
            | Entry::RestorePrReports
            | Entry::RestorePublishedReports
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == Some(Entry::Judge)) <==> (count == 0),
    (result == Some(Entry::Build)) <==> (count > 0 && verb@ == "build".spec_bytes()),
    (result == Some(Entry::ReadDependencies)) <==> (count == 2 && verb@ == "read-dependencies".spec_bytes()),
    (result == Some(Entry::EnsureCache)) <==> (count == 1 && verb@ == "ensure-cache".spec_bytes()),
    (result == Some(Entry::FetchMathlib)) <==> (count == 1 && verb@ == "fetch-mathlib".spec_bytes()),
    (result == Some(Entry::RestorePrReports)) <==> (count == 2 && verb@ == "restore-pr-reports".spec_bytes()),
    (result == Some(Entry::RestorePublishedReports)) <==> (count == 2 && verb@ == "restore-published-reports".spec_bytes()),
    (result == Some(Entry::Frozen)) <==> (count == 1 && verb@ == "frozen-refresh".spec_bytes()),
    (result is None) <==> (count > 0 && verb@ != "build".spec_bytes()
        && !(count == 2 && (verb@ == "read-dependencies".spec_bytes()
            || verb@ == "restore-pr-reports".spec_bytes() || verb@ == "restore-published-reports".spec_bytes()))
        && !(count == 1 && (verb@ == "ensure-cache".spec_bytes()
            || verb@ == "fetch-mathlib".spec_bytes() || verb@ == "frozen-refresh".spec_bytes()))),
))]
fn entry(count: usize, verb: &[u8]) -> Option<Entry> {
    // Each accepted verb has a distinct byte length.
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal_strlit("build");
        vstd::string::is_ascii_spec_bytes("build");
        reveal_strlit("read-dependencies");
        vstd::string::is_ascii_spec_bytes("read-dependencies");
        reveal_strlit("ensure-cache");
        vstd::string::is_ascii_spec_bytes("ensure-cache");
        reveal_strlit("fetch-mathlib");
        vstd::string::is_ascii_spec_bytes("fetch-mathlib");
        reveal_strlit("restore-pr-reports");
        vstd::string::is_ascii_spec_bytes("restore-pr-reports");
        reveal_strlit("restore-published-reports");
        vstd::string::is_ascii_spec_bytes("restore-published-reports");
        reveal_strlit("frozen-refresh");
        vstd::string::is_ascii_spec_bytes("frozen-refresh");
    }
    match count {
        0 => Some(Entry::Judge),
        _ if same_bytes(verb, "build".as_bytes()) => Some(Entry::Build),
        2 if same_bytes(verb, "read-dependencies".as_bytes()) => Some(Entry::ReadDependencies),
        1 if same_bytes(verb, "ensure-cache".as_bytes()) => Some(Entry::EnsureCache),
        1 if same_bytes(verb, "fetch-mathlib".as_bytes()) => Some(Entry::FetchMathlib),
        2 if same_bytes(verb, "restore-pr-reports".as_bytes()) => Some(Entry::RestorePrReports),
        2 if same_bytes(verb, "restore-published-reports".as_bytes()) => {
            Some(Entry::RestorePublishedReports)
        }
        1 if same_bytes(verb, "frozen-refresh".as_bytes()) => Some(Entry::Frozen),
        _ => None,
    }
}

#[cfg(not(verus_keep_ghost))]
pub use native::main;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{entry, needs_report_inputs, snapshot_allowed, Entry};
    use crate::workspace::native::*;
    use std::collections::BTreeSet;
    use std::env;
    use std::ffi::{OsStr, OsString};
    use std::fs;
    use std::io::{self, Write};
    use std::os::unix::ffi::OsStrExt;
    use std::os::unix::fs::symlink;
    use std::os::unix::process::CommandExt;
    use std::path::{Path, PathBuf};
    use std::process::Command;

    const FROZEN_INPUTS: &str = include_str!("../frozen-inputs.txt");
    const DRIVER: &str = "trureturing-compiled-judge";
    const FROZEN: &str = "trureturing-frozen-refresh";
    const PR_RESTORE: &str = "pr-report-readers/restore_pr_reports.py";
    const PR_FACETS: &str = "pr-report-readers/lean_generation_facets.py";
    const ARCHIVE_INPUTS: &str = include_str!("../archive-inputs.txt");
    const USAGE: &str =
        "Usage: trureturing-compiled-judge-runtime --host-root HOST [bindonly-probe STATEMENT [FLIGHT [SECONDS]] | oom-guard | frozen-refresh | build [TARGET ...] | read-dependencies REQUEST_DIR | ensure-cache | fetch-mathlib | restore-pr-reports SELECTION | restore-published-reports TARGETS_FILE]";

    fn check_host(root: &Path) -> Result<()> {
        let meta = directories(root, Path::new("Meta"), false)?;
        let issuer = meta && kind(&root.join(ISSUER))?.is_some();
        if !snapshot_allowed(issuer) {
            return Err("Meta/tools-release.json is present, use the aggregate host route".into());
        }
        host_inputs(root)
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
            Entry::EnsureCache | Entry::RestorePrReports | Entry::RestorePublishedReports
        ) {
            ARCHIVE_INPUTS
        } else {
            ""
        };
        for name in RUNTIME_FILES
            .lines()
            .chain(frozen_inputs.lines())
            .filter(|name| name.starts_with("tools/"))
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
                require_file(&dll)?;
                restore.arg("-I").env("STRATALINT_LEAN_PRODUCER_DLL", dll);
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
        if matches!(entry, Entry::ReadDependencies) {
            return crate::public_build::read_dependencies(&root, package, &targets[0]);
        }
        if matches!(entry, Entry::Build) {
            return crate::public_build::run(&root, package, targets);
        }
        let (cache, guard) = shared_guard(&root)?;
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
        prepare_reg(&workspace, &root, stage.path(), &config, &interfaces)?;
        paths.extend(OVERRIDES.map(PathBuf::from));

        let (mut driver, name) = match entry {
            Entry::RestorePrReports | Entry::RestorePublishedReports => {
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
            Entry::Build | Entry::ReadDependencies => {
                unreachable!("public builds run before shared installation")
            }
            Entry::EnsureCache | Entry::FetchMathlib => {
                let mut cache = if matches!(entry, Entry::EnsureCache) {
                    let mut ensure = command("/bin/bash");
                    ensure
                        .current_dir(&root)
                        .arg("tools/scripts/worktree/lean-cache-ensure.sh")
                        .env("TRURETURING_CACHE_RUNTIME_HOST", &root)
                        .env("TRURETURING_CACHE_RUNTIME_PACKAGE", package)
                        .env("TRURETURING_CACHE_RUNTIME_FILES", RUNTIME_FILES);
                    ensure
                } else {
                    let mut fetch = command("/bin/bash");
                    fetch
                        .current_dir(&root)
                        .arg(root.join(CACHE_LAUNCHER))
                        .args(["lake", "exe", "cache", "get"]);
                    fetch
                };
                cache_reader(&mut cache, package)?;
                (cache, "/bin/bash")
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
        install_snapshot(&root, stage.path(), &paths, &guard, false, check_host)?;
        Ok(run_driver(&mut driver, name, &guard))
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
                "{USAGE}\nJSON commands: report-fact-inputs report-assigned-facts report-frontiers report-compose-facts report-archive-checks report-shard report-conflicts report-traces report-fingerprint report-source report-install report-row report-unit-row report-unit-writes report-backfill-units report-publication report-dispatch report-workers report-worker-owner report-wave report-lanes report-owner-lanes report-paired-shard report-prebuilt-misses report-repair-missing report-repair-members report-ready-wave report-address-page report-group-reads report-plan-job report-plan-source report-session report-phase report-writer report-plan-artifact report-hash-stream report-index report-owners report-projections"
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
                if suffix.first().is_some_and(|arg| arg == "bindonly-probe") {
                    return crate::bindonly::native::run(Path::new(root), &suffix[1..]);
                }
                if matches!(suffix, [command] if command == "oom-guard") {
                    return crate::oom_guard::run(Path::new(root));
                }
                let verb = suffix.first().map_or(&[][..], |arg| arg.as_bytes());
                let Some(selected) = entry(suffix.len(), verb) else {
                    eprintln!("{USAGE}");
                    return 2;
                };
                let targets = suffix.get(1..).unwrap_or_default();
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
