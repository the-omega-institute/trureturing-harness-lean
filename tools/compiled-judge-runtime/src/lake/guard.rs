//! Serialize writers in one checkout, including builds with different HOME values.

// Lock the checkout directory descriptor directly. It exists even before
// Lake creates .lake, and creates no lock file or shared Git state.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn checkout(root: &std::path::Path) -> std::io::Result<std::fs::File> {
    use std::os::unix::fs::OpenOptionsExt;
    let dir = std::fs::File::options()
        .read(true)
        .custom_flags(libc::O_DIRECTORY | libc::O_NOFOLLOW)
        .open(root)?;
    dir.try_lock()?;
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
