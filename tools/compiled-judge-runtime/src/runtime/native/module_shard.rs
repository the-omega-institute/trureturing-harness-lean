#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub enum ModuleShardRoute {
    Standalone,
    SourceArchive,
    WorkflowTransport,
}

#[cfg_attr(verus_keep_ghost, verus_spec(route => ensures
    (route == ModuleShardRoute::Standalone) <==> !source_pin,
    (route == ModuleShardRoute::SourceArchive) <==> (source_pin && !exact),
    (route == ModuleShardRoute::WorkflowTransport) <==> (source_pin && exact),
))]
pub fn module_shard_route(source_pin: bool, exact: bool) -> ModuleShardRoute {
    match (source_pin, exact) {
        (false, _) => ModuleShardRoute::Standalone,
        (true, false) => ModuleShardRoute::SourceArchive,
        (true, true) => ModuleShardRoute::WorkflowTransport,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(accepted => ensures
    accepted <==> (status == 0 || (status == 3 && !addressed)),
))]
pub fn module_shard_restore_accepted(status: u8, addressed: bool) -> bool {
    status == 0 || (status == 3 && !addressed)
}

pub enum ShardTargets {
    Skip,
    File,
    Inline,
    Default,
}

#[cfg_attr(verus_keep_ghost, verus_spec(route => ensures
    (route == ShardTargets::Skip) <==> (file && empty_file),
    (route == ShardTargets::File) <==> (file && !empty_file),
    (route == ShardTargets::Inline) <==> (!file && inline),
    (route == ShardTargets::Default) <==> (!file && !inline),
))]
pub fn module_shard_forward(file: bool, empty_file: bool, inline: bool) -> ShardTargets {
    match (file, empty_file, inline) {
        (true, true, _) => ShardTargets::Skip,
        (true, false, _) => ShardTargets::File,
        (false, _, true) => ShardTargets::Inline,
        (false, _, false) => ShardTargets::Default,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid <==> (known_kind && known_mode && (!staged || (addressed && explicit_kind))),
))]
pub fn module_shard_valid(
    staged: bool,
    addressed: bool,
    explicit_kind: bool,
    known_kind: bool,
    known_mode: bool,
) -> bool {
    known_kind && known_mode && (!staged || (addressed && explicit_kind))
}

pub enum InspectorCall {
    Python,
    Prepare,
    Module,
    Batch,
    Stream,
}

#[cfg_attr(verus_keep_ghost, verus_spec(call => ensures
    (call == InspectorCall::Prepare) <==> (checkout && native && prepare),
    (call == InspectorCall::Module) <==> (checkout && native && !prepare && module),
    (call == InspectorCall::Batch) <==> (checkout && native && !prepare && !module && batch),
    (call == InspectorCall::Stream) <==> (checkout && !native && stream),
    (call == InspectorCall::Python) <==> (!checkout || (native && !prepare && !module && !batch)
        || (!native && !stream)),
))]
fn inspector_call(
    checkout: bool,
    native: bool,
    prepare: bool,
    module: bool,
    batch: bool,
    stream: bool,
) -> InspectorCall {
    match (checkout, native, prepare, module, batch, stream) {
        (true, true, true, _, _, _) => InspectorCall::Prepare,
        (true, true, _, true, _, _) => InspectorCall::Module,
        (true, true, _, _, true, _) => InspectorCall::Batch,
        (true, false, _, _, _, true) => InspectorCall::Stream,
        _ => InspectorCall::Python,
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) use commands::{run, transport};

#[cfg(not(verus_keep_ghost))]
mod commands {
    use super::super::*;
    use super::{
        inspector_call, module_shard_forward, module_shard_restore_accepted, module_shard_route,
        module_shard_valid, InspectorCall, ModuleShardRoute, ShardTargets,
    };
    use crate::policy::{
        report_managed_call, report_reader_allowed, report_route, ReportRequest, ReportRoute,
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
    const WORKER_PYTHON: &str = "TRURETURING_REPORT_WORKER_PYTHON";
    const WORKER_STAGE: &str = "TRURETURING_REPORT_WORKER_STAGE";
    const NATIVE: &str = "tools/lean-inspector/native.py";
    const MATERIALS: &str = "tools/lean-inspector/materials.py";
    const PUBLISHER: &str = "trureturing-compiler-publication";
    const READER_DLL: &str = "TRURETURING_SHARD_READER_DLL";
    const PRODUCER_DLL: &str = "STRATALINT_LEAN_PRODUCER_DLL";
    const REPORT_STAGE: &str = ".report-worker-";
    const UTILITY_PROJECT: &str = "tools/StrataLint.Lean/StrataLint.Lean.csproj";
    const UTILITY_DLL: &str = "tools/StrataLint.Lean/bin/Release/net10.0/StrataLint.Lean.dll";

    fn source_pin(root: &Path) -> Result<bool> {
        if !directories(root, Path::new("Meta"), false)? || kind(&root.join(ISSUER))?.is_none() {
            return Ok(false);
        }
        require_file(&root.join(ISSUER))?;
        Ok(true)
    }

    fn prepare_snapshot(root: &Path, package: &Path, report: bool) -> Result<File> {
        let selected = Entry::RecoverCompileLayer;
        check_host(root, &selected)?;
        let config = reg_config(root)?;
        let interfaces = interface_tools(&config)?;
        let (cache, guard) = shared_guard(root)?;
        read_guard(&guard, &selected)?;
        prepare_recovery_workspace(root, package, &config, &interfaces, &cache, &guard, report)?;
        Ok(guard)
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
                let _guard = prepare_snapshot(root, package, false)?;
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
        write_test_tools(&test_tools)?;
        Ok(0)
    }

    fn write_test_tools(test_tools: &Path) -> Result<()> {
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
        Ok(())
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
        if matches!(selection, ShardTargets::Skip) {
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
        bind_commands(&mut reader, root, package, stage.path(), None)?;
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
            ShardTargets::File => {
                reader.arg("--targets-file").arg(file.unwrap());
            }
            ShardTargets::Inline => {
                reader.arg("--targets").args(modules);
            }
            ShardTargets::Default => {}
            ShardTargets::Skip => unreachable!(),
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

    // Nested workers can inherit a private python3 proxy. Never exec it as
    // the backing interpreter, even if the caller kept only PATH.
    fn original_python(root: &Path) -> Option<PathBuf> {
        let path = env::var_os("PATH").unwrap_or_else(|| "/usr/bin:/bin".into());
        let runtime = env::current_exe().ok()?.canonicalize().ok()?;
        let search = env::split_paths(&path).filter(|dir| {
            let stage = root.join(dir);
            let Ok(target) = fs::read_link(stage.join("python3")) else {
                return true;
            };
            // A second installation has a different runtime path. Its private
            // stage binds both tools to the same binary, unlike a Python venv.
            let other_worker = stage
                .file_name()
                .is_some_and(|name| name.as_bytes().starts_with(REPORT_STAGE.as_bytes()))
                && fs::read_link(stage.join("dotnet")).ok().as_ref() == Some(&target);
            target != runtime && !other_worker
        });
        executable(root, &env::join_paths(search).ok()?, "python3").ok()
    }

    // Only Report workers with a companion publisher bind Python.
    fn bind_commands(
        reader: &mut Command,
        root: &Path,
        package: &Path,
        stage: &Path,
        python: Option<&Path>,
    ) -> Result<()> {
        let path = env::var_os("PATH").unwrap_or_else(|| "/usr/bin:/bin".into());
        let runtime = env::current_exe()?.canonicalize()?;
        for name in ["git", "dotnet"] {
            symlink(&runtime, stage.join(name))?;
        }
        if let Some(python) = python {
            symlink(&runtime, stage.join("python3"))?;
            reader.env(WORKER_PYTHON, python).env(WORKER_STAGE, stage);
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

    fn source_inventory(root: &Path, git: &Path, args: &[OsString]) -> Result<()> {
        let listing = checked_output(
            command(git).current_dir(root).args(args),
            "read the workspace Lean source inventory",
        )?;
        let mut sources: BTreeSet<&[u8]> = listing
            .split(|byte| *byte == 0)
            .filter(|path| !path.is_empty())
            .collect();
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

    // A historical checkout or an independently supplied DLL owns its parser.
    // Resolve the companion from the running worker, never from PATH or the DLL.
    fn worker_publisher(root: &Path, producer: &OsStr, python: Option<&OsStr>) -> Option<PathBuf> {
        let runtime = env::current_exe().ok()?.canonicalize().ok()?;
        let package = runtime.parent()?;
        let publisher = package.join(PUBLISHER);
        // Restore binds the same commands and can inherit the producer. Only
        // the worker's own transport directory selects a native utility.
        let path = env::var_os("PATH")?;
        let proxy = executable(root, &path, "dotnet").ok()?;
        let stage = proxy.parent()?;
        if let Some(invoked) = python {
            let shim = stage.join("python3");
            if env::var_os(WORKER_STAGE)?.as_os_str() != stage.as_os_str()
                || (invoked != "python3" && invoked != shim.as_os_str())
                || executable(root, &path, "python3").ok()? != shim
                || fs::read_link(shim).ok()? != runtime
            {
                return None;
            }
        }
        let worker = stage.parent()? == root.join("build/tools-releases")
            && stage
                .file_name()?
                .as_bytes()
                .starts_with(REPORT_STAGE.as_bytes())
            && fs::read_link(&proxy).ok()? == runtime;
        let own_reader = env::var_os(READER_DLL).as_deref() == Some(producer)
            && managed_reader(package).ok()?.as_os_str() == producer;
        crate::policy::report_utility_call(
            worker,
            matches!(source_pin(root), Ok(false)),
            own_reader,
            require_file(&publisher).is_ok(),
        )
        .then_some(publisher)
    }

    fn inspector_args<'a>(
        root: &Path,
        args: &'a [OsString],
    ) -> Option<(&'static str, &'a [OsString])> {
        // Compare argv bytes directly: Path equality would also accept ./ and //.
        let native = args
            .first()
            .is_some_and(|p| p == root.join(NATIVE).as_os_str());
        let operation = args.get(1).map(OsString::as_os_str);
        let stream = matches!(args, [flag, script, action, _]
            if flag == "-I" && action == "stream"
                && (script == MATERIALS || script == root.join(MATERIALS).as_os_str()));
        match inspector_call(
            env::current_dir().is_ok_and(|cwd| cwd == root),
            native,
            operation == Some(OsStr::new("prepare")),
            operation == Some(OsStr::new("module")),
            operation == Some(OsStr::new("batch")),
            stream,
        ) {
            InspectorCall::Python => None,
            InspectorCall::Prepare => Some(("inspector-prepare", &args[2..])),
            InspectorCall::Module => Some(("inspector-module", &args[2..])),
            InspectorCall::Batch => Some(("inspector-batch", &args[2..])),
            InspectorCall::Stream => Some(("inspector-materials-stream", &args[3..])),
        }
    }

    fn python_transport(invoked: &OsStr, args: &[OsString]) -> Option<u8> {
        let python = env::var_os(WORKER_PYTHON)
            .map(PathBuf::from)
            .or_else(|| original_python(&env::current_dir().ok()?))?;
        let selected = env::var_os(READER_HOST).and_then(|host| {
            let root = Path::new(&host);
            let (command, tail) = inspector_args(root, args)?;
            let producer = env::var_os(PRODUCER_DLL)?;
            let publisher = worker_publisher(root, &producer, Some(invoked))?;
            Some((publisher, command, tail))
        });
        let error = if let Some((publisher, command, tail)) = selected {
            Command::new(publisher).arg(command).args(tail).exec()
        } else {
            // CPython uses argv[0] to locate pyvenv.cfg and sys.executable.
            // Keep the original interpreter path, including its venv symlink.
            Command::new(python).args(args).exec()
        };
        Some(exec_error("python3", error))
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
                source_inventory(root, &git, args)?;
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
        let utility = args.get(1).is_some_and(|arg| arg == "lean-utility-input");
        let producer = env::var_os(PRODUCER_DLL);
        let selected = producer
            .as_ref()
            .is_some_and(|dll| args.first() == Some(dll));
        let reader = report_writer::shard_reader(args);
        if crate::policy::report_writer_call(
            in_checkout,
            selected && producer == env::var_os(READER_DLL),
            env::var_os("FULL_BUILD").as_deref() == Some(OsStr::new("1")),
            reader.is_some(),
        ) {
            let (donor, command) = reader.expect("selected shard reader");
            return Ok(report_writer::shard(root, donor, command));
        }
        if report_managed_call(in_checkout, utility, selected) {
            let status = match worker_publisher(root, &args[0], None) {
                Some(publisher) => command(publisher).args(&args[1..]).status()?,
                None => child.args(args).status()?,
            };
            if status.success() {
                eprintln!(
                    "Report utility input read by StrataLint.Lean at {}",
                    Path::new(&args[0]).display()
                );
            }
            return Ok(exit_status(status));
        }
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

    pub(in crate::runtime::native) fn transport(
        executable: &OsStr,
        args: &[OsString],
    ) -> Option<u8> {
        let name = Path::new(executable).file_name()?.to_str()?;
        if name == "python3" {
            return python_transport(executable, args);
        }
        if !matches!(name, "git" | "dotnet") {
            return None;
        }
        let root = PathBuf::from(env::var_os(READER_HOST)?);
        Some(transport_command(name, args, &root).unwrap_or_else(|err| {
            eprintln!("module-shard-recovery {name}: {err}");
            1
        }))
    }

    fn report_reader_path(tools: &Path, route: HostRoute, output: bool) -> Result<&str> {
        let path = tools.to_str().ok_or(if output {
            "tools path must be UTF-8"
        } else {
            "Report reader path must be UTF-8"
        })?;
        let multiline = path.contains(['\r', '\n']);
        if !report_reader_allowed(route, multiline) {
            if !multiline {
                return Err("invalid Report workspace or reader path".into());
            }
            return Err(if output {
                "tools path contains a newline"
            } else {
                "Report reader path contains a newline"
            }
            .into());
        }
        Ok(path)
    }

    #[test]
    fn reader_path_uses_the_first_output_diagnostic() {
        for (output, label) in [(true, "tools"), (false, "Report reader")] {
            let check = |path| report_reader_path(path, HostRoute::Snapshot, output);
            assert_eq!(check(Path::new("a b")).unwrap(), "a b");
            for path in ["a\nb", "a\rb"] {
                assert_eq!(
                    check(Path::new(path)).unwrap_err().to_string(),
                    format!("{label} path contains a newline")
                );
            }
            assert_eq!(
                check(Path::new(OsStr::from_bytes(b"a\xff")))
                    .unwrap_err()
                    .to_string(),
                format!("{label} path must be UTF-8")
            );
        }
    }

    fn report_worker(root: &Path, package: &Path, arguments: &[OsString]) -> Result<u8> {
        let tools = package.join("tools/scripts/worktree");
        require_file(&tools.join("lean_generation_facets.py"))?;
        let selected = Entry::RecoverCompileLayer;
        let (request, script) = match arguments {
            [entry] if entry == "prepare" => (ReportRequest::Prepare, None),
            [entry, script, args @ ..] if entry == "run" => {
                (ReportRequest::Run, Some((script, args)))
            }
            _ => (ReportRequest::Invalid, None),
        };
        // Historical sources are rejected before opening the installation lock.
        let archived = matches!(request, ReportRequest::Prepare) && source_pin(root)?;
        match report_route(request, archived) {
            ReportRoute::HistoricalSource => {
                Err("historical Report sources use their pinned workspace".into())
            }
            ReportRoute::PrepareWorkspace => {
                let _guard = prepare_snapshot(root, package, true)?;
                directories(package, Path::new("tools/scripts/worktree"), false)?;
                require_file(&tools.join("lean_generation_facets.py"))?;
                let path = report_reader_path(
                    &tools,
                    check_host(root, &selected)?,
                    env::var_os("GITHUB_OUTPUT").is_some(),
                )?;
                write_test_tools(&tools)?;
                println!("{path}");
                Ok(0)
            }
            ReportRoute::RunManaged => {
                let (script, args) = script.ok_or("missing report worker script")?;
                let script = Path::new(script).canonicalize()?;
                require_file(&script)?;
                let dll = managed_reader(package)?;
                let (cache, guard) = shared_guard(root)?;
                read_guard(&guard, &selected)?;
                let stage = tempfile::Builder::new()
                    .prefix(REPORT_STAGE)
                    .tempdir_in(cache)?;
                let python = if matches!(source_pin(root), Ok(false))
                    && require_file(&package.join(PUBLISHER)).is_ok()
                {
                    original_python(root)
                } else {
                    None
                };
                let mut worker = command(python.as_deref().unwrap_or(Path::new("python3")));
                worker
                    .current_dir(root)
                    .arg("-B")
                    .arg(script)
                    .args(args)
                    .env(PRODUCER_DLL, dll);
                bind_commands(&mut worker, root, package, stage.path(), python.as_deref())?;
                Ok(run_driver(&mut worker, "Report worker", &guard))
            }
            ReportRoute::Refuse => {
                Err("expected report-worker prepare or report-worker run SCRIPT [ARGS...]".into())
            }
        }
    }

    fn boolean(value: &OsStr) -> Result<bool> {
        match value.to_str() {
            Some("true") => Ok(true),
            Some("false") => Ok(false),
            _ => Err("expected true or false".into()),
        }
    }

    pub(in crate::runtime::native) fn run(
        host: &OsStr,
        report: bool,
        arguments: &[OsString],
    ) -> Result<u8> {
        let root = Path::new(host).canonicalize()?;
        let exe = env::current_exe()?.canonicalize()?;
        let package = exe.parent().ok_or("missing release directory")?;
        if report {
            return report_worker(&root, package, arguments);
        }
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
}
