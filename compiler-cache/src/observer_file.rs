//! Shared Inspector file I/O. The caller owns the directory and the writer lock.
#[cfg(not(verus_keep_ghost))]
use sha2::{Digest, Sha256};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

// A close failure takes precedence even if the body write also failed.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result is Ok) == (frame is Ok && closed is Ok),
    closed is Err ==> result == closed,
    closed is Ok ==> result == frame,
))]
pub(crate) fn ready<E>(
    frame: std::result::Result<(), E>,
    closed: std::result::Result<(), E>,
) -> std::result::Result<(), E> {
    match closed {
        Err(error) => Err(error),
        Ok(()) => frame,
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn close_file(file: std::fs::File) -> std::io::Result<()> {
    use std::os::fd::IntoRawFd;
    // SAFETY: consume the sole owner and close exactly once. The descriptor
    // may have been reused by the time a close error reaches this caller.
    unsafe { rustix::io::try_close(file.into_raw_fd()) }.map_err(Into::into)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn catch_file_limit() -> Result<()> {
    // Get EFBIG instead of a fatal SIGXFSZ so Report writers can
    // remove their temporary files without publishing partial output.
    use std::sync;
    signal_hook::flag::register(
        signal_hook::consts::SIGXFSZ,
        sync::Arc::new(sync::atomic::AtomicBool::new(false)),
    )?;
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn digest(mut reader: impl std::io::Read) -> Result<String> {
    let mut hash = Sha256::new();
    std::io::copy(&mut reader, &mut hash)?;
    Ok(format!("{:x}", hash.finalize()))
}

#[cfg(not(verus_keep_ghost))]
use std::{io, path::Path};
#[cfg(not(verus_keep_ghost))]
pub(crate) fn io_message(error: &io::Error, path: &Path) -> String {
    match error.raw_os_error() {
        Some(_) => format!("{}: '{}'", io_detail(error), path.display()),
        None => error.to_string(),
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn io_detail(error: &io::Error) -> String {
    match error.raw_os_error() {
        Some(n) => {
            let s = error.to_string();
            let reason = s.split(" (os error ").next().unwrap_or(&s);
            format!("[Errno {n}] {reason}")
        }
        None => error.to_string(),
    }
}
