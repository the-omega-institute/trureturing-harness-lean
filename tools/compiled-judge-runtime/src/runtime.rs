#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[path = "byte_match.rs"]
pub(crate) mod byte_match;
use self::byte_match::same_bytes;

enum Entry {
    Judge,
    Frozen,
    Build,
    ReadDependencies,
    ReadFrozen,
    RestorePrReports,
    RestorePublishedReports,
}

// Historical restore commands select their own reader before snapshot admission.
#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures allowed == !issuer))]
fn snapshot_allowed(issuer: bool) -> bool {
    !issuer
}

// The judge ships with the public Lake archive. Never fall back to a
// different manifest on a missing file or a mismatched installation.
#[cfg_attr(verus_keep_ghost, verus_spec(chosen => ensures
    *entry == Entry::Judge ==> chosen@ == lake@,
    *entry != Entry::Judge ==> chosen@ == general@,
))]
fn snapshot_manifest<'a>(entry: &Entry, lake: &'a str, general: &'a str) -> &'a str {
    match entry {
        Entry::Judge => lake,
        _ => general,
    }
}

// The readout executable has its own private Lake workspace. Its imported
// library and the Reg discovery tests remain part of the judge.
#[cfg_attr(verus_keep_ghost, verus_spec(install => ensures
    install == (tool && (*entry != Entry::Judge || name@ != readout@)),
))]
fn snapshot_input(entry: &Entry, tool: bool, name: &[u8], readout: &[u8]) -> bool {
    tool && (!matches!(entry, Entry::Judge) || !same_bytes(name, readout))
}

/// Frozen refresh uses producer inputs. Only restoration also needs the archive readers.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result.0 == (*selected == Entry::Frozen || *selected == Entry::RestorePrReports || *selected == Entry::RestorePublishedReports),
    result.1 == (*selected == Entry::RestorePrReports || *selected == Entry::RestorePublishedReports),
))]
fn package_inputs(selected: &Entry) -> (bool, bool) {
    match selected {
        Entry::RestorePrReports | Entry::RestorePublishedReports => (true, true),
        Entry::Frozen => (true, false),
        _ => (false, false),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == Some(Entry::Judge)) <==> (count == 0),
    (result == Some(Entry::Build)) <==> (count > 0 && verb@ == "build".spec_bytes()),
    (result == Some(Entry::ReadFrozen)) <==> (count == 3 && verb@ == "read-frozen-dependencies".spec_bytes()),
    (result == Some(Entry::ReadDependencies)) <==> (count == 2 && verb@ == "read-dependencies".spec_bytes()),
    (result == Some(Entry::RestorePrReports)) <==> (count == 2 && verb@ == "restore-pr-reports".spec_bytes()),
    (result == Some(Entry::RestorePublishedReports)) <==> (count == 2 && verb@ == "restore-published-reports".spec_bytes()),
    (result == Some(Entry::Frozen)) <==> (count == 1 && verb@ == "frozen-refresh".spec_bytes()),
    (result is None) <==> (count > 0 && verb@ != "build".spec_bytes()
        && !(count == 2 && (verb@ == "read-dependencies".spec_bytes()
            || verb@ == "restore-pr-reports".spec_bytes() || verb@ == "restore-published-reports".spec_bytes()))
        && !(count == 3 && verb@ == "read-frozen-dependencies".spec_bytes())
        && !(count == 1 && verb@ == "frozen-refresh".spec_bytes())),
))]
fn entry(count: usize, verb: &[u8]) -> Option<Entry> {
    // Each accepted verb has a distinct byte length.
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal_strlit("build");
        vstd::string::is_ascii_spec_bytes("build");
        reveal_strlit("read-frozen-dependencies");
        vstd::string::is_ascii_spec_bytes("read-frozen-dependencies");
        reveal_strlit("read-dependencies");
        vstd::string::is_ascii_spec_bytes("read-dependencies");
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
        3 if same_bytes(verb, "read-frozen-dependencies".as_bytes()) => Some(Entry::ReadFrozen),
        2 if same_bytes(verb, "read-dependencies".as_bytes()) => Some(Entry::ReadDependencies),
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
    use super::{
        entry, package_inputs, same_bytes, snapshot_allowed, snapshot_input, snapshot_manifest,
        Entry,
    };
    use crate::workspace::native::*;
    use std::collections::BTreeSet;
    use std::env;
    use std::ffi::{OsStr, OsString};
    use std::fs;
    use std::io::Write;
    use std::os::unix::ffi::OsStrExt;
    use std::path::{Path, PathBuf};
    use std::process::Command;

    const FROZEN_INPUTS: &str = include_str!("../frozen-inputs.txt");
    const DRIVER: &str = "trureturing-compiled-judge";
    const FROZEN: &str = "trureturing-frozen-refresh";
    const PR_RESTORE: &str = "pr-report-readers/restore_pr_reports.py";
    const PR_FACETS: &str = "pr-report-readers/lean_generation_facets.py";
    const ARCHIVE_INPUTS: &str = include_str!("../archive-inputs.txt");
    const USAGE: &str =
        "Usage: trureturing-compiled-judge-runtime --host-root HOST [bindonly-probe STATEMENT [FLIGHT [SECONDS]] | oom-guard | frozen-refresh | build [TARGET ...] | read-dependencies REQUEST_DIR | read-frozen-dependencies REQUEST OUTPUT | restore-pr-reports SELECTION | restore-published-reports TARGETS_FILE]";

    fn check_host(root: &Path) -> Result<()> {
        let meta = directories(root, Path::new("Meta"), false)?;
        let issuer = meta && kind(&root.join(ISSUER))?.is_some();
        if !snapshot_allowed(issuer) {
            return Err("Meta/tools-release.json is present, use the aggregate host route".into());
        }
        host_inputs(root)
    }

    fn stage_package(package: &Path, stage: &Path, entry: &Entry) -> Result<Vec<PathBuf>> {
        let manifest = package.join("runtime-files.txt");
        require_file(&manifest)?;
        let lake = crate::lake_inputs::manifest(false);
        let expected = snapshot_manifest(entry, &lake, RUNTIME_FILES);
        if !same_bytes(&fs::read(manifest)?, expected.as_bytes()) {
            return Err("package source manifest differs from the runtime executable".into());
        }
        let mut paths = Vec::new();
        let (producer, archive) = package_inputs(entry);
        let frozen_inputs = if producer { FROZEN_INPUTS } else { "" };
        let archive_inputs = if archive { ARCHIVE_INPUTS } else { "" };
        for name in expected
            .lines()
            .chain(frozen_inputs.lines())
            .chain(archive_inputs.lines())
            .filter(|name| {
                snapshot_input(
                    entry,
                    name.starts_with("tools/"),
                    name.as_bytes(),
                    crate::lake_inputs::MAIN.as_bytes(),
                )
            })
        {
            let relative = Path::new(name);
            let parent = relative.parent().unwrap();
            // Other selected runtimes still share these installed reader copies.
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

    fn judge_command(root: &Path, stage: &Path) -> Command {
        let mut driver = command(stage.join("writer").join(DRIVER));
        driver
            .current_dir(root)
            .arg("--typed-capacity-root")
            .arg(root)
            .env("PWD", root)
            .env_remove("STRATALINT_NATIVE_SOURCE_ROOT")
            .env_remove("LEAN_PATH")
            .env_remove("LEAN_SRC_PATH")
            .env_remove("STRATALINT_LEAN_PRODUCER_DLL")
            .env_remove("STRATALINT_NATIVE_DOTNET_CLI")
            .env("TRURETURING_JUDGE_SCRATCH", stage.join("capacity"));
        driver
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
        if matches!(entry, Entry::Judge)
            && env::var_os("STRATALINT_NATIVE_SOURCE_ROOT").is_some_and(|source| {
                Path::new(&source).canonicalize().as_deref().ok() != Some(root.as_path())
            })
        {
            return Err("STRATALINT_NATIVE_SOURCE_ROOT must resolve to the judge host".into());
        }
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
        if matches!(entry, Entry::ReadFrozen) {
            return crate::frozen::read(&root, &targets[0], &targets[1]);
        }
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
            Entry::Judge => (judge_command(&root, stage.path()), DRIVER),
            Entry::Build | Entry::ReadDependencies | Entry::ReadFrozen => {
                unreachable!("public builds run before shared installation")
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
        driver
            .env(REG_CONFIG, &config)
            .envs(interfaces.iter().cloned());
        install_snapshot(&root, stage.path(), &paths, &guard, false, check_host)?;
        if matches!(entry, Entry::Judge) {
            return crate::public_build::judge(
                &root,
                &config,
                &interfaces,
                &guard,
                stage.path(),
                driver,
            );
        }
        Ok(run_driver(&mut driver, name, &guard))
    }

    pub fn main() -> u8 {
        let args: Vec<_> = env::args_os().skip(1).collect();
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
