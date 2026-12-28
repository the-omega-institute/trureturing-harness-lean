//! The Report worker's full-build writer. Admission owns both locks until
//! the command and its pipes have settled. Scoped builds have a separate owner.
mod admission;
mod archive;
mod cache;
mod command;
mod dependencies;
mod donor;
mod pins;
mod policy;
mod process;
mod receipt;
mod reg;
mod worktrees;
mod writer;
#[cfg(all(test, not(verus_keep_ghost)))]
use std::os::unix::{fs::symlink, process::ExitStatusExt};

#[cfg(not(verus_keep_ghost))]
use crate::workspace::native::*;
#[cfg(not(verus_keep_ghost))]
use std::{
    env,
    ffi::{OsStr, OsString},
    fs::{self, File, FileType, OpenOptions},
    io,
    os::{
        fd::AsRawFd,
        unix::{ffi::OsStrExt, fs::PermissionsExt},
    },
    path::{Path, PathBuf},
    process::{Command, ExitStatus, Stdio},
};

#[cfg(not(verus_keep_ghost))]
fn lake_guard_path(physical: &Path, guards: &Path) -> io::Result<PathBuf> {
    use sha2::{Digest, Sha256};
    fs::create_dir_all(guards)?;
    let key = Sha256::digest(physical.as_os_str().as_bytes());
    Ok(guards.join(format!("{key:x}.lock")))
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn dispatch(args: &[OsString], host: &str, reader: &str, producer: &str) -> Option<u8> {
    let root = PathBuf::from(env::var_os(host)?);
    let dll = env::var_os(producer)?;
    let request = writer::shard_reader(args);
    if !policy::report_writer_call(
        env::current_dir().ok()? == root,
        args.first() == Some(&dll) && env::var_os(reader).as_ref() == Some(&dll),
        env::var_os("FULL_BUILD").as_deref() == Some(OsStr::new("1")),
        request.is_some(),
    ) {
        return None;
    }
    let (donor, command) = request?;
    Some(writer::shard(&root, donor, command))
}
#[cfg(not(verus_keep_ghost))]
pub(super) fn launch_message(cmd: &Command, error: &io::Error) -> String {
    let message = error.to_string();
    if error.raw_os_error().is_none() {
        return message;
    }
    let detail = message.split(" (os error ").next().unwrap_or(&message);
    let root = cmd.get_current_dir().unwrap_or(Path::new(""));
    format!(
        "An error occurred trying to start process '{}' with working directory '{}'. {detail}",
        cmd.get_program().to_string_lossy(),
        root.display()
    )
}
