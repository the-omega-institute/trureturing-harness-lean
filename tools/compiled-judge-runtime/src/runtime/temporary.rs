use std::ffi::CString;
use std::fs::{self, File};
use std::io;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};

pub(super) const OPT: &str = "TRURETURING_TEMPORARY_REPORT_WORKSPACE";

// Keep a real tools directory at the path expected by Lake and the report
// scripts. A directory handle pins its identity until the final locked move.
pub(super) struct Workspace {
    directory: File,
    live: PathBuf,
    saved: PathBuf,
}

impl Workspace {
    pub(super) fn acquire(root: &Path, cache: &Path, paths: &[PathBuf]) -> io::Result<Self> {
        let live = root.join("tools");
        let saved = cache.join("scoped-report/tools");
        match fs::symlink_metadata(&saved) {
            Ok(meta) if meta.is_dir() => {
                validate(&saved, Path::new("tools"), paths)?;
                move_exclusive(&saved, &live)?;
            }
            Ok(_) => return Err(io::Error::other("expected a scoped report cache directory")),
            Err(error) if error.kind() == io::ErrorKind::NotFound => fs::create_dir(&live)?,
            Err(error) => return Err(error),
        }
        Ok(Self {
            directory: File::open(&live)?,
            live,
            saved,
        })
    }

    pub(super) fn park(self, paths: &[PathBuf]) -> io::Result<()> {
        let expected = self.directory.metadata()?;
        let current = fs::symlink_metadata(&self.live)?;
        if !current.is_dir() || (current.dev(), current.ino()) != (expected.dev(), expected.ino()) {
            return Err(io::Error::other("report workspace directory replaced"));
        }
        validate(&self.live, Path::new("tools"), paths)?;
        move_exclusive(&self.live, &self.saved)
    }
}

// Lake output stays with its three registered workspaces across invocations.
// An unexpected source, directory or link must remain visible to the planner.
fn validate(dir: &Path, relative: &Path, paths: &[PathBuf]) -> io::Result<()> {
    for item in fs::read_dir(dir)? {
        let item = item?;
        let path = relative.join(item.file_name());
        let kind = item.file_type()?;
        if kind.is_file() && paths.contains(&path) {
            continue;
        }
        if kind.is_dir() && paths.iter().any(|file| file.starts_with(&path)) {
            if item.file_name() != ".lake" {
                validate(&item.path(), &path, paths)?;
            }
            continue;
        }
        return Err(io::Error::other(format!(
            "unexpected report workspace path {}",
            path.display()
        )));
    }
    Ok(())
}

fn move_exclusive(from: &Path, to: &Path) -> io::Result<()> {
    let from = CString::new(from.as_os_str().as_bytes())?;
    let to = CString::new(to.as_os_str().as_bytes())?;
    // Both strings stay alive for the system call. Never replace a competing
    // destination, even if it is an empty directory.
    #[cfg(target_os = "macos")]
    let result = unsafe { libc::renamex_np(from.as_ptr(), to.as_ptr(), libc::RENAME_EXCL) };
    #[cfg(target_os = "linux")]
    let result = unsafe {
        libc::renameat2(
            libc::AT_FDCWD,
            from.as_ptr(),
            libc::AT_FDCWD,
            to.as_ptr(),
            libc::RENAME_NOREPLACE,
        )
    };
    if result == 0 {
        Ok(())
    } else {
        Err(io::Error::last_os_error())
    }
}
