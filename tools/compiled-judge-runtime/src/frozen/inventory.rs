//! Keep the pinned interface inventory's nested Lake script off the installed Reg cache.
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
pub(crate) use native::{child, View};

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
            fs::create_dir(&bin)?;
            let exe = env::current_exe()?.canonicalize()?;
            for program in ["git", "lake"] {
                symlink(&exe, bin.join(program))?;
            }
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
            crate::reader_git::configure(cmd, root, &view.join(".lake/bin"), path)?;
            cmd.env(VIEW, view).env(LAKE, lake);
            Ok(())
        }
    }

    pub(crate) fn child() -> Option<Result<u8>> {
        let view = PathBuf::from(env::var_os(VIEW)?);
        let invocation = env::args_os().next()?;
        let name = Path::new(&invocation).file_name()?;
        match name.as_bytes() {
            b"lake" | b"git" => Some(run(&view, name)),
            _ => None,
        }
    }

    fn run(view: &Path, name: &OsStr) -> Result<u8> {
        let exe = env::current_exe()?.canonicalize()?;
        let bin = view.join(".lake/bin");
        let args: Vec<_> = env::args_os().skip(1).collect();
        if name == "git" {
            let git = env::var_os("STRATALINT_LEAN_READER_GIT").ok_or("missing inventory Git")?;
            let access = crate::reader_git::Access {
                inventory_only: true,
                require_private_index: true,
            };
            return crate::reader_git::invoke(&bin, &exe, &args, git.into(), access);
        }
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
