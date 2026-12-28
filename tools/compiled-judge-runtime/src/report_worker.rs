#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

mod workspace;

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// Reject empty roots and the ASCII "--" option prefix before resolving a path.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    r == (host.len() > 0 && (host.len() < 2 || host@[0] != 45 || host@[1] != 45))
))]
fn host_argument(host: &[u8]) -> bool {
    !host.is_empty() && (host.len() < 2 || host[0] != 45 || host[1] != 45)
}

enum Request {
    Invalid,
    Historical,
    Prepare,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    (r == Request::Invalid) <==> !prepare,
    (r == Request::Historical) <==> (prepare && pinned),
    (r == Request::Prepare) <==> (prepare && !pinned),
))]
fn request(prepare: bool, pinned: bool) -> Request {
    if !prepare {
        Request::Invalid
    } else if pinned {
        Request::Historical
    } else {
        Request::Prepare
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
    use std::ffi::OsString;
    use std::fs::{self, OpenOptions};
    use std::io::Write;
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

    pub(super) fn run(host: &OsString, args: &[OsString]) -> Result<()> {
        let root = Path::new(host).canonicalize()?;
        let exe = env::current_exe()?.canonicalize()?;
        let package = exe.parent().ok_or("missing release directory")?;
        let readers = package.join(READERS);
        require_file(&readers.join("lean_generation_facets.py"))?;
        let exact = matches!(args, [entry] if entry == "prepare");
        match request(exact, exact && source_pin(&root)?) {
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
        Ok(())
    }
}

#[cfg(not(verus_keep_ghost))]
fn main() -> std::process::ExitCode {
    use std::os::unix::ffi::OsStrExt;
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    match args.as_slice() {
        [flag, root, entry, args @ ..]
            if flag == "--host-root"
                && host_argument(root.as_bytes())
                && entry == "report-worker" =>
        {
            if let Err(error) = native::run(root, args) {
                eprintln!("report-worker: {error}");
                return std::process::ExitCode::FAILURE;
            }
            std::process::ExitCode::SUCCESS
        }
        _ => {
            eprintln!("Usage: trureturing-report-worker --host-root HOST report-worker prepare");
            2.into()
        }
    }
}
