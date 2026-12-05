use super::*;
use crate::policy::{
    module_shard_forward, module_shard_restore_accepted, module_shard_route, module_shard_valid,
    ModuleShardRoute,
};
use std::collections::BTreeSet;
use std::io::Write;

const INSTALL_TOOLS: &str = ".github/scripts/install-tools.py";
const INSTALL_RELEASE_TOOLS: &str = ".github/scripts/install-release-tools.sh";
const SHARD_ACTION: &str = ".github/actions/lean-cache-shards/run.mjs";
const SHARD_READER: &str = "tools/scripts/worktree/lean_module_cache.py";
const INSPECTOR: &str = "tools/lean-inspector/";
const READER_HOST: &str = "TRURETURING_SHARD_READER_HOST";
const READER_GIT: &str = "TRURETURING_SHARD_READER_GIT";
const READER_DOTNET: &str = "TRURETURING_SHARD_READER_DOTNET";
const READER_DLL: &str = "TRURETURING_SHARD_READER_DLL";
const UTILITY_PROJECT: &str = "tools/StrataLint.Lean/StrataLint.Lean.csproj";
const UTILITY_DLL: &str = "tools/StrataLint.Lean/bin/Release/net10.0/StrataLint.Lean.dll";

fn source_pin(root: &Path) -> Result<bool> {
    if !directories(root, Path::new("Meta"), false)? || kind(&root.join(ISSUER))?.is_none() {
        return Ok(false);
    }
    require_file(&root.join(ISSUER))?;
    Ok(true)
}

fn prepare(root: &Path, workflow: &Path, exact: bool, package: &Path) -> Result<u8> {
    match module_shard_route(source_pin(root)?, exact) {
        ModuleShardRoute::SourceArchive => {
            require_file(&root.join(INSTALL_TOOLS))?;
            checked_status(
                command("python3").current_dir(root).arg(INSTALL_TOOLS),
                "install selected source tools",
            )?;
        }
        ModuleShardRoute::WorkflowTransport => {
            let installer = workflow.join(INSTALL_RELEASE_TOOLS);
            require_file(&installer)?;
            checked_status(
                command("bash").current_dir(root).arg(installer),
                "install source tools and workflow transport",
            )?;
        }
        ModuleShardRoute::Standalone => {
            let selected = Entry::RecoverCompileLayer;
            check_host(root, &selected)?;
            let config = reg_config(root)?;
            let interfaces = interface_tools(&config)?;
            let (cache, guard) = shared_guard(root)?;
            read_guard(&guard, &selected)?;
            prepare_recovery_workspace(root, package, &config, &interfaces, &cache, &guard)?;
            println!("Prepared independent module shard workspace");
        }
    }
    let (_, guard) = shared_guard(root)?;
    read_guard(&guard, &Entry::RecoverCompileLayer)?;
    let test_tools = if source_pin(root)? {
        installed_archive(root)?;
        root.join("tools/scripts/worktree")
    } else {
        package.join("tools/scripts/worktree")
    };
    if let Some(output) = env::var_os("GITHUB_OUTPUT") {
        let test_tools = test_tools.to_str().ok_or("tools path must be UTF-8")?;
        if test_tools.contains(['\r', '\n']) {
            return Err("tools path contains a newline".into());
        }
        writeln!(
            OpenOptions::new().append(true).create(true).open(output)?,
            "test_tools={test_tools}"
        )?;
    }
    Ok(0)
}

fn managed_reader(package: &Path) -> Result<PathBuf> {
    let managed = Path::new("managed");
    directories(package, managed, false)?;
    for file in [
        "StrataLint.Lean.dll",
        "StrataLint.Lean.deps.json",
        "StrataLint.Lean.runtimeconfig.json",
    ] {
        require_file(&package.join(managed).join(file))?;
    }
    Ok(package.join(managed).join("StrataLint.Lean.dll"))
}

fn utility_inputs(root: &Path, package: &Path, target: &OsStr) -> Result<u8> {
    let archive = source_pin(root)?;
    let (_, guard) = shared_guard(root)?;
    read_guard(&guard, &Entry::RecoverCompileLayer)?;
    let dll = if archive {
        installed_archive(root)?;
        checked_status(
            command("make")
                .current_dir(root)
                .args([
                    "-C",
                    "tools",
                    "dotnet",
                    "DOTNET_PROJECT=tools/StrataLint.Lean/StrataLint.Lean.csproj",
                ])
                .stdout(Stdio::null()),
            "build the selected source's utility parser",
        )?;
        root.join(UTILITY_DLL)
    } else {
        managed_reader(package)?
    };
    let mut reader = command("dotnet");
    reader
        .current_dir(root)
        .arg(dll)
        .args(["lean-utility-input", "--modules", "--targets"])
        .arg(target);
    Ok(run_driver(&mut reader, "dotnet", &guard))
}

fn restore(
    root: &Path,
    package: &Path,
    kind: &OsStr,
    staged: bool,
    version: &OsStr,
    mode: &OsStr,
    targets: &OsStr,
) -> Result<u8> {
    let addressed = !version.is_empty();
    if !module_shard_valid(
        staged,
        addressed,
        !kind.is_empty(),
        matches!(kind.to_str(), Some("" | "compiler" | "report")),
        matches!(mode.to_str(), Some("targets" | "targets-file")),
    ) {
        return Err("invalid module shard restore inputs".into());
    }
    let archive = source_pin(root)?;
    let (cache, guard) = shared_guard(root)?;
    read_guard(&guard, &Entry::RecoverCompileLayer)?;
    if archive {
        installed_archive(root)?;
        let mut node = command("node");
        node.current_dir(root)
            .env("GITHUB_WORKSPACE", root)
            .env("INPUT_KIND", kind)
            .env("INPUT_STAGED", staged.to_string())
            .env("INPUT_VERSION", version)
            .env_remove("INPUT_LAKE-SEED")
            .env_remove("INPUT_TARGETS")
            .env_remove("INPUT_TARGETS-FILE")
            .env(
                if mode == "targets" {
                    "INPUT_TARGETS"
                } else {
                    "INPUT_TARGETS-FILE"
                },
                targets,
            )
            .args([SHARD_ACTION, "restore-published"]);
        return Ok(run_driver(&mut node, "node", &guard));
    }

    let file = (mode == "targets-file").then(|| root.join(targets));
    let inline = if file.is_none() {
        targets.to_str().ok_or("module targets must be UTF-8")?
    } else {
        ""
    };
    let modules: Vec<_> = inline.split_whitespace().collect();
    let empty_file = match &file {
        Some(file) => fs::read_to_string(file)?.trim().is_empty(),
        None => false,
    };
    let selection = module_shard_forward(file.is_some(), empty_file, !modules.is_empty());
    if matches!(selection, crate::policy::ShardTargets::Skip) {
        return Ok(0);
    }

    let config = reg_config(root)?;
    let interfaces = interface_tools(&config)?;
    let script = package.join(SHARD_READER);
    require_file(&script)?;
    let stage = tempfile::Builder::new()
        .prefix(".shard-reader-")
        .tempdir_in(cache)?;
    let mut reader = command("python3");
    reader
        .current_dir(root)
        .env(REG_CONFIG, config)
        .envs(interfaces)
        .env("LEAN_MODULE_ACTIONS_CACHE", "1")
        .args(["-E", "-s", "-B"])
        .arg(script)
        .arg("restore");
    bind_commands(&mut reader, root, package, stage.path())?;
    if !kind.is_empty() {
        reader.arg("--kind").arg(kind);
    }
    if staged {
        reader.arg("--staged");
    }
    if !version.is_empty() {
        reader.arg("--version").arg(version);
    }
    match selection {
        crate::policy::ShardTargets::File => {
            reader.arg("--targets-file").arg(file.unwrap());
        }
        crate::policy::ShardTargets::Inline => {
            reader.arg("--targets").args(modules);
        }
        crate::policy::ShardTargets::Default => {}
        crate::policy::ShardTargets::Skip => unreachable!(),
    }
    let status = run_driver(&mut reader, "python3", &guard);
    if status == 3 && module_shard_restore_accepted(status, addressed) {
        println!("No published module cache yet. Continuing with the local Lean build.");
        return Ok(0);
    }
    Ok(status)
}

fn executable(root: &Path, path: &OsStr, name: &str) -> Result<PathBuf> {
    env::split_paths(path)
        .map(|dir| root.join(dir).join(name))
        .find(|file| {
            fs::metadata(file)
                .is_ok_and(|meta| meta.is_file() && meta.permissions().mode() & 0o111 != 0)
        })
        .ok_or_else(|| format!("{name} is required").into())
}

// Bind the original reader's two executable contracts inside its process tree.
// The release reader, comparison logic and JSON encodings are used verbatim.
fn bind_commands(reader: &mut Command, root: &Path, package: &Path, stage: &Path) -> Result<()> {
    let path = env::var_os("PATH").unwrap_or_else(|| "/usr/bin:/bin".into());
    let runtime = env::current_exe()?.canonicalize()?;
    for name in ["git", "dotnet"] {
        symlink(&runtime, stage.join(name))?;
    }
    reader
        .env(READER_HOST, root)
        .env(READER_GIT, executable(root, &path, "git")?)
        .env(READER_DOTNET, executable(root, &path, "dotnet")?)
        .env(READER_DLL, managed_reader(package)?)
        .env(
            "PATH",
            env::join_paths(std::iter::once(stage.to_owned()).chain(env::split_paths(&path)))?,
        );
    Ok(())
}

fn source_inventory(root: &Path, git: &Path) -> Result<()> {
    let tracked = checked_output(
        command(git).current_dir(root).args([
            "ls-files",
            "-z",
            "--",
            "D5",
            "Reg",
            "src",
            "Trureturing.lean",
        ]),
        "read the tracked Lean source inventory",
    )?;
    let mut sources = BTreeSet::new();
    for file in tracked
        .split(|byte| *byte == 0)
        .filter(|path| !path.is_empty())
    {
        let source = Path::new(OsStr::from_bytes(file));
        if source.extension() == Some(OsStr::new("lean"))
            && (source.starts_with("D5")
                || source.starts_with("Reg")
                || source == Path::new("Trureturing.lean"))
            && !root.join(source).is_file()
        {
            return Err(format!("release compiler source is absent: {}", source.display()).into());
        }
        sources.insert(file);
    }
    for file in RUNTIME_FILES
        .lines()
        .chain(RECOVERY_SOURCES.lines())
        .filter(|path| {
            path.starts_with(INSPECTOR)
                && path.ends_with(".lean")
                && !path.ends_with("/lakefile.lean")
        })
    {
        if root.join(file).is_file() {
            require_file(&root.join(file))?;
            sources.insert(file.as_bytes());
        }
    }
    let mut stdout = io::stdout().lock();
    for source in sources {
        stdout.write_all(source)?;
        stdout.write_all(&[0])?;
    }
    Ok(())
}

fn transport_command(name: &str, args: &[OsString], root: &Path) -> Result<u8> {
    let in_checkout = env::current_dir()? == root;
    if name == "git" {
        let git = PathBuf::from(env::var_os(READER_GIT).ok_or("missing shard reader Git")?);
        if in_checkout
            && args
                == [
                    "ls-files",
                    "-z",
                    "--cached",
                    "--others",
                    "--exclude-standard",
                    "--",
                    "D5",
                    "Reg",
                    "src",
                    "Trureturing.lean",
                    "tools/lean-inspector",
                ]
        {
            source_inventory(root, &git)?;
            return Ok(0);
        }
        return Err(command(git).arg0("git").args(args).exec().into());
    }
    let dotnet = env::var_os(READER_DOTNET).ok_or("missing shard reader .NET")?;
    if in_checkout
        && args
            == [
                "build",
                UTILITY_PROJECT,
                "-c",
                "Release",
                "--nologo",
                "--verbosity",
                "quiet",
            ]
    {
        managed_reader(
            Path::new(&env::var_os(READER_DLL).ok_or("missing utility reader")?)
                .parent()
                .and_then(Path::parent)
                .ok_or("invalid utility reader path")?,
        )?;
        return Ok(0);
    }
    let mut child = command(dotnet);
    child.arg0("dotnet");
    if in_checkout
        && args.first().is_some_and(|arg| arg == UTILITY_DLL)
        && args.get(1).is_some_and(|arg| arg == "lean-utility-input")
    {
        child
            .arg(env::var_os(READER_DLL).ok_or("missing utility reader")?)
            .args(&args[1..]);
    } else {
        child.args(args);
    }
    Err(child.exec().into())
}

pub(super) fn transport(executable: &OsStr, args: &[OsString]) -> Option<u8> {
    let name = Path::new(executable).file_name()?.to_str()?;
    if !matches!(name, "git" | "dotnet") {
        return None;
    }
    let root = PathBuf::from(env::var_os(READER_HOST)?);
    Some(transport_command(name, args, &root).unwrap_or_else(|err| {
        eprintln!("module-shard-recovery {name}: {err}");
        1
    }))
}

fn boolean(value: &OsStr) -> Result<bool> {
    match value.to_str() {
        Some("true") => Ok(true),
        Some("false") => Ok(false),
        _ => Err("expected true or false".into()),
    }
}

pub(super) fn run(host: &OsStr, arguments: &[OsString]) -> Result<u8> {
    let root = Path::new(host).canonicalize()?;
    let exe = env::current_exe()?.canonicalize()?;
    let package = exe.parent().ok_or("missing release directory")?;
    match arguments {
            [entry, workflow, exact] if entry == "prepare" => {
                prepare(&root, &root.join(workflow), boolean(exact)?, package)
            }

            [entry, target] if entry == "utility-inputs" => utility_inputs(&root, package, target),
            [entry, kind, staged, version, mode, targets] if entry == "restore" => {
                restore(&root, package, kind, boolean(staged)?, version, mode, targets)
            }
            _ => Err("expected prepare WORKFLOW EXACT, utility-inputs MODULE or restore KIND STAGED VERSION MODE TARGETS".into()),
        }
}
