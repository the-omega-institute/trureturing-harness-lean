//! Run a released workspace in the original checkout so Lake's absolute paths survive.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    action == if saved { Some(true) } else if original { None } else { Some(false) }
))]
fn restore_entry(original: bool, saved: bool) -> Option<bool> {
    if saved {
        Some(true)
    } else if original {
        None
    } else {
        Some(false)
    }
}

#[cfg(not(verus_keep_ghost))]
pub use runtime::with_clean_tools;

#[cfg(not(verus_keep_ghost))]
mod runtime {
    use rustix::io as file_descriptor;
    use serde::{Deserialize, Serialize};
    use std::ffi::OsStr;
    use std::fs;
    use std::io;
    use std::os::unix::ffi::OsStrExt;
    use std::path::{Path, PathBuf};
    use std::process::Command;

    const LOCK: &str = "Meta/tools-release.json";

    fn present(path: &Path) -> io::Result<bool> {
        match fs::symlink_metadata(path) {
            Ok(_) => Ok(true),
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(false),
            Err(e) => Err(e),
        }
    }

    fn remove(path: &Path) -> io::Result<()> {
        match fs::symlink_metadata(path) {
            Ok(m) if m.is_dir() => fs::remove_dir_all(path),
            Ok(_) => fs::remove_file(path),
            Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(()),
            Err(e) => Err(e),
        }
    }

    fn git(root: &Path, args: &[&str]) -> io::Result<Vec<u8>> {
        let result = Command::new("git").current_dir(root).args(args).output()?;
        if !result.status.success() {
            return Err(io::Error::other(String::from_utf8_lossy(&result.stderr)));
        }
        Ok(result.stdout)
    }

    fn git_path(root: &Path, flag: &str) -> io::Result<PathBuf> {
        let bytes = git(root, &["rev-parse", flag])?;
        Ok(OsStr::from_bytes(bytes.strip_suffix(b"\n").unwrap_or(&bytes)).into())
    }

    #[derive(Serialize, Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Originals {
        tools: bool,
        release: bool,
        slot: String,
    }

    impl Originals {
        fn slot_path(&self, root: &Path) -> io::Result<PathBuf> {
            match self.slot.as_str() {
                "report-prepare" | "lean-report-slot" => Ok(root.join("Meta").join(&self.slot)),
                _ => Err(io::Error::other("invalid benchmark profile slot")),
            }
        }
    }

    fn restore(root: &Path, state: &Path) -> io::Result<()> {
        if !present(state)? {
            return Ok(());
        }
        let original: Originals = serde_json::from_slice(&fs::read(state.join("originals.json"))?)?;
        let slot = original.slot_path(root)?;
        for (name, saved, existed) in [
            ("tools", "tools", original.tools),
            (LOCK, "lock", original.release),
        ] {
            let active = root.join(name);
            let backup = state.join(saved);
            match super::restore_entry(existed, present(&backup)?) {
                Some(true) => {
                    remove(&active)?;
                    fs::rename(backup, active)?;
                }
                Some(false) => remove(&active)?,
                None if !present(&active)? => {
                    return Err(io::Error::other(
                        "missing original benchmark checkout entry",
                    ));
                }
                None => {}
            }
        }
        remove(&slot)?;
        let retired = tempfile::tempdir_in(state.parent().unwrap())?;
        fs::rename(state, retired.path().join("restored"))
    }

    /// Install the selected profile during the call. The lock also protects
    /// recovery after interruption, including children still using the checkout.
    pub fn with_clean_tools<T, E: From<io::Error>>(
        root: &Path,
        slot: &str,
        profile: &Path,
        run: impl FnOnce() -> Result<T, E>,
    ) -> Result<T, E> {
        let lock = fs::File::open(root)?;
        lock.lock()?;
        file_descriptor::fcntl_setfd(&lock, file_descriptor::FdFlags::empty())
            .map_err(io::Error::from)?;
        if git_path(root, "--show-toplevel")? != root
            || !fs::symlink_metadata(root.join("Meta"))?.is_dir()
        {
            return Err(io::Error::other(
                "benchmark requires the checkout root and its Meta directory",
            )
            .into());
        }
        let state = git_path(root, "--absolute-git-dir")?.join("lean-benchmark-checkout");
        restore(root, &state)?;
        let original = Originals {
            tools: present(&root.join("tools"))?,
            release: present(&root.join(LOCK))?,
            slot: slot.to_owned(),
        };
        let destination = original.slot_path(root)?;
        if !git(root, &["ls-files", "-z", "--", "tools"])?.is_empty() {
            return Err(
                io::Error::other("historical tools are tracked in the benchmark checkout").into(),
            );
        }
        if present(&destination)?
            || !profile.is_absolute()
            || !fs::symlink_metadata(profile)?.is_file()
        {
            return Err(io::Error::other(
                "benchmark requires an empty profile slot and a regular controller profile",
            )
            .into());
        }
        let staged = tempfile::tempdir_in(state.parent().unwrap())?;
        fs::write(
            staged.path().join("originals.json"),
            serde_json::to_vec(&original).map_err(io::Error::from)?,
        )?;
        fs::rename(staged.path(), &state)?;
        let result = (|| {
            if original.tools {
                fs::rename(root.join("tools"), state.join("tools"))?;
            }
            if original.release {
                fs::rename(root.join(LOCK), state.join("lock"))?;
            }
            fs::create_dir(&destination)?;
            fs::copy(profile, destination.join("mise.toml"))?;
            run()
        })();
        restore(root, &state)?;
        result
    }
}
