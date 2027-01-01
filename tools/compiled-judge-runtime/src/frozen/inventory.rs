//! Isolate Git refreshes throughout frozen reads and the nested Reg script's Lake cache.
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (args.len() >= 3 && args@[0]@ == "script".spec_bytes()
        && args@[1]@ == "run".spec_bytes()
        && args@[2]@ == "leanInspectorInterface/interfacePaths".spec_bytes())
))]
pub(super) fn interface_script(args: &[&[u8]]) -> bool {
    use crate::byte_match::same_bytes;
    args.len() >= 3
        && same_bytes(args[0], "script".as_bytes())
        && same_bytes(args[1], "run".as_bytes())
        && same_bytes(args[2], "leanInspectorInterface/interfacePaths".as_bytes())
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{child, configure_git, git_bin, View};

#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::frozen::native::load;
    use crate::workspace::native::{command, Result};
    use std::{
        env,
        ffi::OsStr,
        fs,
        os::unix::{
            ffi::OsStrExt,
            fs::{symlink, PermissionsExt},
            process::CommandExt,
        },
        path::{Path, PathBuf},
        process::Command,
    };

    const VIEW: &str = "TRURETURING_FROZEN_REG_VIEW";
    const LAKE: &str = "TRURETURING_FROZEN_REG_LAKE";
    const GIT_BIN: &str = "TRURETURING_FROZEN_GIT_BIN";

    pub(crate) fn git_bin(dir: &Path) -> Result<()> {
        fs::create_dir(dir)?;
        symlink(env::current_exe()?.canonicalize()?, dir.join("git"))?;
        Ok(())
    }

    pub(crate) fn configure_git(
        cmd: &mut Command,
        root: &Path,
        bin: &Path,
        path: &OsStr,
    ) -> Result<()> {
        crate::reader_git::configure(cmd, root, bin, path)?;
        cmd.env(GIT_BIN, bin);
        Ok(())
    }

    // The parent owns the view until the inventory's entire process group exits.
    // Reg's relative path dependencies must still resolve against this checkout.
    pub(crate) struct View(tempfile::TempDir);
    impl View {
        pub(crate) fn new(root: &Path) -> Result<Self> {
            let reg = root.join("Reg");
            let temp = tempfile::Builder::new()
                .prefix(".frozen-interface-")
                .tempdir_in(root)?;
            let view = temp.path();
            let lock = "lake-manifest.json";
            let mut manifest = load(&reg.join(lock))?;
            if manifest["packagesDir"] != "../.lake/packages" {
                return Err("unexpected Reg packages directory".into());
            }
            for item in fs::read_dir(&reg)? {
                let item = item?;
                if item.file_name() != ".lake" && item.file_name() != lock {
                    symlink(item.path(), view.join(item.file_name()))?;
                }
            }
            let packages = view.join(".lake/packages");
            fs::create_dir_all(&packages)?;
            for item in fs::read_dir(root.join(".lake/packages"))? {
                let item = item?;
                symlink(item.path(), packages.join(item.file_name()))?;
            }
            let overrides = ".lake/package-overrides.json";
            if reg.join(overrides).try_exists()? {
                fs::copy(reg.join(overrides), view.join(overrides))?;
            }
            manifest["packagesDir"] = ".lake/packages".into();
            fs::write(view.join(lock), serde_json::to_vec(&manifest)?)?;
            let bin = view.join(".lake/bin");
            git_bin(&bin)?;
            symlink(env::current_exe()?.canonicalize()?, bin.join("lake"))?;
            Ok(Self(temp))
        }

        pub(crate) fn configure(&self, cmd: &mut Command, path: &OsStr) -> Result<()> {
            let view = self.0.path();
            let root = view.parent().ok_or("missing checkout")?;
            let lake = env::split_paths(path)
                .map(|dir| root.join(dir).join("lake"))
                .find(|path| {
                    fs::metadata(path)
                        .is_ok_and(|m| m.is_file() && m.permissions().mode() & 0o111 != 0)
                })
                .ok_or("missing Lake for interface inventory")?;
            configure_git(cmd, root, &view.join(".lake/bin"), path)?;
            cmd.env(VIEW, view).env(LAKE, lake);
            Ok(())
        }
    }

    pub(crate) fn child() -> Option<Result<u8>> {
        let invocation = env::args_os().next()?;
        let name = Path::new(&invocation).file_name()?;
        match name.as_bytes() {
            b"lake" => Some(lake(Path::new(&env::var_os(VIEW)?))),
            b"git" => Some(git(Path::new(&env::var_os(GIT_BIN)?))),
            _ => None,
        }
    }

    fn git(bin: &Path) -> Result<u8> {
        let git = env::var_os("STRATALINT_LEAN_READER_GIT").ok_or("missing reader Git")?;
        let access = crate::reader_git::Access {
            inventory_only: true,
            require_private_index: true,
        };
        let exe = env::current_exe()?.canonicalize()?;
        let args: Vec<_> = env::args_os().skip(1).collect();
        crate::reader_git::invoke(bin, &exe, &args, git.into(), access)
    }

    fn lake(view: &Path) -> Result<u8> {
        let exe = env::current_exe()?.canonicalize()?;
        let bin = view.join(".lake/bin");
        let args: Vec<_> = env::args_os().skip(1).collect();
        let lake = PathBuf::from(env::var_os(LAKE).ok_or("missing inventory Lake")?);
        if !lake.is_absolute()
            || lake.canonicalize()? == exe
            || fs::read_link(bin.join("lake"))? != exe
            || !super::interface_script(&args.iter().map(|v| v.as_bytes()).collect::<Vec<_>>())
        {
            return Err("expected the private interfacePaths script".into());
        }
        Err(command(lake)
            .arg("-d")
            .arg(view)
            .args(["--no-cache", "--no-build"])
            .args(args)
            .exec()
            .into())
    }
}
