//! Derive the Report writer key from its physical Lake path.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn path(physical: &std::path::Path, guards: &std::path::Path) -> std::path::PathBuf {
    use sha2::{Digest, Sha256};
    use std::os::unix::ffi::OsStrExt;
    let key = Sha256::digest(physical.as_os_str().as_bytes());
    guards.join(format!("{key:x}.lock"))
}
