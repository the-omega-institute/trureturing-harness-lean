#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

mod byte_match;
mod interrupt;
mod lake;
#[path = "lake/inputs.rs"]
mod lake_inputs;
#[path = "../../shared/maintenance.rs"]
mod maintenance;
mod reader_git;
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

enum Inspector {
    Prepare,
    Batch,
    Stream,
    Python,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    (r == Inspector::Prepare) <==> (native && prepare),
    (r == Inspector::Batch) <==> (native && !prepare && batch),
    (r == Inspector::Stream) <==> (!native && stream),
    (r == Inspector::Python) <==> ((native && !prepare && !batch) || (!native && !stream)),
))]
fn inspector(native: bool, prepare: bool, batch: bool, stream: bool) -> Inspector {
    match (native, prepare, batch, stream) {
        (true, true, _, _) => Inspector::Prepare,
        (true, _, true, _) => Inspector::Batch,
        (false, _, _, true) => Inspector::Stream,
        _ => Inspector::Python,
    }
}

// The Reg owner needs the Inspector projects first. Reader helpers and
// interface sources are copied only after that owner has returned.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    r == ((inspector && (lean || manifest)) || reg || interface_lake)
))]
fn before_reg(
    inspector: bool,
    lean: bool,
    manifest: bool,
    reg: bool,
    interface_lake: bool,
) -> bool {
    inspector && (lean || manifest) || reg || interface_lake
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == (interface && lean)))]
fn after_reg(interface: bool, lean: bool) -> bool {
    interface && lean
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
    use super::{after_reg, before_reg, output, request, Output, Request};
    use crate::workspace::native::*;
    use std::env;
    use std::ffi::{OsStr, OsString};
    use std::fs::{self, OpenOptions};
    use std::io::Write;
    use std::os::unix::ffi::OsStrExt;
    use std::os::unix::fs::{symlink, PermissionsExt};
    use std::os::unix::process::CommandExt;
    use std::path::{Path, PathBuf};

    const READERS: &str = "tools/scripts/worktree";
    const RECOVERY: &str = include_str!("../recovery-sources.txt");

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
        if fs::read(package.join("runtime-files.txt"))? != RUNTIME_FILES.as_bytes() {
            return Err("package source manifest differs from the runtime executable".into());
        }
        let mut paths = Vec::new();
        for name in RUNTIME_FILES.lines().chain(RECOVERY.lines()) {
            if before_reg(
                name.starts_with("tools/lean-inspector/"),
                name.ends_with(".lean"),
                name.ends_with("lake-manifest.json"),
                name.starts_with("tools/lean-inspector-reg/"),
                name.starts_with("tools/lean-inspector-interface/lake"),
            ) {
                paths.push(stage_file(package, stage, name)?);
            }
        }
        prepare_reg(&workspace, root, stage, &config, &interfaces)?;
        let interfaces = RUNTIME_FILES.lines().filter(|name| {
            after_reg(
                name.starts_with("tools/lean-inspector-interface/"),
                name.ends_with(".lean"),
            )
        });
        for name in [
            CACHE_LAUNCHER,
            GIT_ADAPTER,
            "tools/lean-inspector/cached_roots.py",
        ]
        .into_iter()
        .chain(interfaces)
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
    const READER_GIT: &str = "TRURETURING_SHARD_READER_GIT";
    const READER_DOTNET: &str = "TRURETURING_SHARD_READER_DOTNET";
    const PRODUCER_DLL: &str = "STRATALINT_LEAN_PRODUCER_DLL";
    const WORKER_PYTHON: &str = "TRURETURING_REPORT_WORKER_PYTHON";
    const WORKER_STAGE: &str = "TRURETURING_REPORT_WORKER_STAGE";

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
            .find(|file| {
                fs::metadata(file)
                    .is_ok_and(|meta| meta.is_file() && meta.permissions().mode() & 0o111 != 0)
            })
    }

    fn launch(
        root: &Path,
        exe: &Path,
        package: &Path,
        script: &OsStr,
        tail: &[OsString],
    ) -> Result<u8> {
        let script = Path::new(script).canonicalize()?;
        require_file(&script)?;
        let dll = managed_reader(package)?;
        let (cache, guard) = shared_guard(root)?;
        read_guard(&guard, true)?;
        let stage = tempfile::Builder::new().prefix(STAGE).tempdir_in(cache)?;
        let path = search_path(root, exe);
        let python = executable(root, &path, "python3");
        let mut child = command(python.as_deref().unwrap_or(Path::new("python3")));
        child
            .current_dir(root)
            .arg("-B")
            .arg(script)
            .args(tail)
            .env(PRODUCER_DLL, &dll)
            .env(READER_DLL, &dll)
            .env(READER_HOST, root)
            .env_remove("STRATALINT_LEAN_CACHE_DONOR_REPOSITORY")
            .env_remove(WORKER_STAGE)
            .env_remove(WORKER_PYTHON);
        // The private shims pin the original Git and .NET executables for
        // the entire worker, even if a child later changes directory.
        for (name, var) in [("git", READER_GIT), ("dotnet", READER_DOTNET)] {
            let tool =
                executable(root, &path, name).ok_or_else(|| format!("{name} is required"))?;
            symlink(exe, stage.path().join(name))?;
            child.env(var, tool);
        }
        if let Some(python) = python.filter(|_| {
            matches!(source_pin(root), Ok(false)) && require_file(&package.join(COMPANION)).is_ok()
        }) {
            symlink(exe, stage.path().join("python3"))?;
            child
                .env(WORKER_PYTHON, python)
                .env(WORKER_STAGE, stage.path());
        }
        child.env(
            "PATH",
            env::join_paths(
                std::iter::once(stage.path()).chain(path.iter().map(PathBuf::as_path)),
            )?,
        );
        Ok(run_driver(&mut child, "Report worker", &guard))
    }

    fn selected(
        root: &Path,
        exe: &Path,
        invoked: &OsStr,
        args: &[OsString],
    ) -> Option<std::process::Command> {
        const MATERIALS: &str = "tools/lean-inspector/materials.py";
        // Compare argv bytes, not normalized paths. Only three Inspector
        // operations originate in the worker's Python transport.
        let native = args
            .first()
            .is_some_and(|arg| arg == root.join("tools/lean-inspector/native.py").as_os_str());
        let stream = matches!(args, [flag, script, action, _] if flag == "-I" && action == "stream"
            && (script == MATERIALS || script == root.join(MATERIALS).as_os_str()));
        let action = args.get(1).map(OsString::as_os_str);
        let (name, tail) = match super::inspector(
            native,
            action == Some(OsStr::new("prepare")),
            action == Some(OsStr::new("batch")),
            stream,
        ) {
            super::Inspector::Prepare => ("inspector-prepare", &args[2..]),
            super::Inspector::Batch => ("inspector-batch", &args[2..]),
            super::Inspector::Stream => ("inspector-materials-stream", &args[3..]),
            super::Inspector::Python => return None,
        };
        let stage = PathBuf::from(env::var_os(WORKER_STAGE)?);
        let shim = stage.join("python3");
        let path: Vec<_> = env::split_paths(&env::var_os("PATH")?).collect();
        let own_stage = private_stage(&stage)
            && stage.parent()? == root.join("build/tools-releases")
            && (invoked == "python3" || invoked == shim.as_os_str())
            && executable(root, &path, "python3")? == shim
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
        let mut child = command(companion);
        child.arg(name).args(tail);
        Some(child)
    }

    pub(super) fn proxy(invoked: &OsStr, args: &[OsString]) -> Result<u8> {
        let exe = env::current_exe()?.canonicalize()?;
        let name = Path::new(invoked).file_name().and_then(OsStr::to_str);
        if let Some(name @ ("git" | "dotnet")) = name {
            if name == "git" {
                if let Some(code) = crate::lake::git::proxy(&exe, args) {
                    return Ok(code);
                }
            }
            if name == "dotnet" {
                if let Some(code) =
                    crate::lake::dispatch(args, READER_HOST, READER_DLL, PRODUCER_DLL)
                {
                    return Ok(code);
                }
            }
            let key = if name == "git" {
                READER_GIT
            } else {
                READER_DOTNET
            };
            let program = PathBuf::from(env::var_os(key).ok_or("missing shard reader command")?);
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
        let run = matches!(args, [entry, _, ..] if entry == "run");
        match request(exact, run, exact && source_pin(&root)?) {
            Request::Run => return launch(&root, &exe, package, &args[1], &args[2..]),
            Request::Invalid => {
                return Err(
                    "expected report-worker prepare or report-worker run SCRIPT [ARGS...]".into(),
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
        .is_some_and(|name| name == "python3" || name == "git" || name == "dotnet")
    {
        native::proxy(&invoked, &args)
    } else {
        match args.as_slice() {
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
                eprintln!("Usage: trureturing-report-worker --host-root HOST (prepare-dependencies FULL_BUILD=1 | report-worker prepare | report-worker run SCRIPT [ARGS...])");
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
