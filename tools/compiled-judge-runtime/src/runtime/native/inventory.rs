#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (script && run && inventory)
))]
fn allowed(script: bool, run: bool, inventory: bool) -> bool {
    script && run && inventory
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (query || (diff && private_index))
))]
fn read_only(query: bool, diff: bool, private_index: bool) -> bool {
    query || (diff && private_index)
}

#[cfg(not(verus_keep_ghost))]
pub(super) use implementation::{git, lake, prepare};

#[cfg(not(verus_keep_ghost))]
mod implementation {
    use super::super::*;
    use serde_json::Value;

    const LAKE: &str = "STRATALINT_LEAN_INVENTORY_LAKE";

    pub(crate) fn prepare(check: &mut Command, root: &Path, exe: &Path, bin: &Path) -> Result<()> {
        let path = env::var_os("PATH").ok_or("missing PATH for interface inventory")?;
        let executable = |name: &str| {
            env::split_paths(&path)
                .map(|dir| root.join(dir).join(name))
                .find(|file| {
                    fs::metadata(file)
                        .is_ok_and(|m| m.is_file() && m.permissions().mode() & 0o111 != 0)
                })
                .ok_or_else(|| format!("missing interface inventory executable: {name}"))
        };
        let git = match env::var_os(READER_GIT).filter(|value| !value.is_empty()) {
            Some(path) => root.join(path),
            None => executable("git")?,
        };
        symlink(exe, bin.join("git"))?;
        symlink(exe, bin.join("lake"))?;
        let search =
            env::join_paths(std::iter::once(bin.to_owned()).chain(env::split_paths(&path)))?;
        check
            .env("PATH", search)
            .env(LAKE, executable("lake")?)
            .env(READER_GIT, git);
        Ok(())
    }

    pub(crate) fn git(args: &[OsString]) -> Result<u8> {
        let git = PathBuf::from(env::var_os(READER_GIT).ok_or("missing reader Git")?);
        if !git.is_absolute() || git.canonicalize()? == env::current_exe()?.canonicalize()? {
            return Err("expected an absolute native Git executable".into());
        }
        let mut tail = args;
        while let [flag, _, rest @ ..] = tail {
            if flag != "-C" {
                break;
            }
            tail = rest;
        }
        let prefix = &args[..args.len() - tail.len()];
        let query = matches!(
            tail.first().and_then(|s| s.to_str()),
            Some("rev-parse" | "ls-tree" | "ls-files" | "cat-file")
        ) || matches!(tail, [remote, get, ..] if remote == "remote" && get == "get-url");
        let diff = tail == ["diff", "--exit-code", "HEAD"];
        let mut child = command(&git);
        child
            .args(prefix)
            .env("GIT_NO_LAZY_FETCH", "1")
            .env("GIT_OPTIONAL_LOCKS", "0");
        // Lake refreshes stat data during diff. Keep even split-index updates private.
        let index = if diff {
            let bytes = checked_output(
                command(&git).args(prefix).args([
                    "rev-parse",
                    "--path-format=absolute",
                    "--git-path",
                    "index",
                ]),
                "interface Git index",
            )?;
            let source = Path::new(OsStr::from_bytes(
                bytes.strip_suffix(b"\n").unwrap_or(&bytes),
            ));
            if !source.is_absolute() {
                return Err("expected an absolute Git index path".into());
            }
            let dir = tempfile::Builder::new()
                .prefix("lean-git-index-")
                .tempdir()?;
            let copy = dir.path().join("index");
            match fs::copy(source, &copy) {
                Ok(_) => (),
                Err(e) if e.kind() == io::ErrorKind::NotFound => (),
                Err(e) => return Err(e.into()),
            }
            child.env("GIT_INDEX_FILE", copy).args([
                "-c",
                "diff.autoRefreshIndex=true",
                "-c",
                "core.splitIndex=false",
            ]);
            Some(dir)
        } else {
            None
        };
        if !super::read_only(query, diff, index.is_some()) {
            return Err("prebuilt interface inventory requires read-only Git".into());
        }
        Ok(exit_status(child.args(tail).status()?))
    }

    pub(crate) fn lake(args: &[OsString]) -> Result<u8> {
        if !super::allowed(
            args.first().is_some_and(|a| a == "script"),
            args.get(1).is_some_and(|a| a == "run"),
            args.get(2)
                .is_some_and(|a| a == "leanInspectorInterface/interfacePaths"),
        ) {
            return Err("expected the interface inventory Lake script".into());
        }
        let lake = env::var_os(LAKE).ok_or("missing inventory Lake executable")?;
        let reg = env::current_dir()?;
        let name = "lake-manifest.json";
        let mut manifest: Value = serde_json::from_reader(File::open(reg.join(name))?)?;
        let packages = reg.join(
            manifest["packagesDir"]
                .as_str()
                .ok_or("missing packagesDir")?,
        );
        // Reg's relative dependencies must still resolve against the same parent.
        let view = tempfile::Builder::new()
            .prefix(".reg-inventory-")
            .tempdir_in(reg.parent().ok_or("missing Reg parent")?)?;
        for entry in fs::read_dir(&reg)? {
            let entry = entry?;
            if entry.file_name() != ".lake" && entry.file_name() != name {
                symlink(entry.path(), view.path().join(entry.file_name()))?;
            }
        }
        let cache = view.path().join(".lake");
        fs::create_dir(&cache)?;
        let overrides = reg.join(".lake/package-overrides.json");
        match overrides.symlink_metadata() {
            Ok(_) => symlink(overrides, cache.join("package-overrides.json"))?,
            Err(e) if e.kind() == io::ErrorKind::NotFound => (),
            Err(e) => return Err(e.into()),
        }
        let local = cache.join("packages");
        fs::create_dir(&local)?;
        for entry in fs::read_dir(packages)? {
            let entry = entry?;
            symlink(entry.path(), local.join(entry.file_name()))?;
        }
        manifest["packagesDir"] = ".lake/packages".into();
        serde_json::to_writer(File::create(view.path().join(name))?, &manifest)?;
        Ok(exit_status(
            command(lake)
                .arg("-d")
                .arg(view.path())
                .args(args)
                .status()?,
        ))
    }
}
