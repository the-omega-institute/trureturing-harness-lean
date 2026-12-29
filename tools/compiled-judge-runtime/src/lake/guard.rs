//! Serialize writers in one checkout, including builds with different HOME values.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

enum Diagnosis {
    Busy,
    Denied,
    Other,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == Diagnosis::Busy) <==> (locking && would_block),
    (result == Diagnosis::Denied) <==> (!(locking && would_block) && denied),
    (result == Diagnosis::Other) <==> (!(locking && would_block) && !denied),
))]
fn diagnose(locking: bool, would_block: bool, denied: bool) -> Diagnosis {
    if locking && would_block {
        Diagnosis::Busy
    } else if denied {
        Diagnosis::Denied
    } else {
        Diagnosis::Other
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn access_denied(path: &std::path::Path) -> String {
    format!("Access to the path '{}' is denied.", path.display())
}

#[cfg(not(verus_keep_ghost))]
pub(crate) enum Failure {
    Busy(std::io::Error),
    Failed(String),
}

// Lock the checkout directory descriptor directly. It exists even before
// Lake creates .lake, and creates no lock file or shared Git state.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn checkout(root: &std::path::Path) -> Result<std::fs::File, Failure> {
    use std::io::{Error, ErrorKind};
    use std::os::unix::fs::OpenOptionsExt;
    let failure = |locking, error: Error| match diagnose(
        locking,
        error.kind() == ErrorKind::WouldBlock,
        error.kind() == ErrorKind::PermissionDenied,
    ) {
        Diagnosis::Busy => Failure::Busy(error),
        Diagnosis::Denied => Failure::Failed(access_denied(root)),
        Diagnosis::Other => Failure::Failed(format!("{}: {error}", root.display())),
    };
    let dir = std::fs::File::options()
        .read(true)
        .custom_flags(libc::O_DIRECTORY | libc::O_NOFOLLOW)
        .open(root)
        .map_err(|e| failure(false, e))?;
    dir.try_lock().map_err(|e| failure(true, e.into()))?;
    Ok(dir)
}

// Older issued readers only coordinate through this per-home path.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn path(physical: &std::path::Path, guards: &std::path::Path) -> std::path::PathBuf {
    use sha2::{Digest, Sha256};
    use std::os::unix::ffi::OsStrExt;
    let key = Sha256::digest(physical.as_os_str().as_bytes());
    guards.join(format!("{key:x}.lock"))
}
