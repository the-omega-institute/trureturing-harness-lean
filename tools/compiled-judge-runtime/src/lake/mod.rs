//! Lake admission for Actions dependency preparation and the Report shard writer.
mod admission;
mod archive;
mod cache;
mod command;
#[cfg(not(verus_keep_ghost))]
pub(crate) use cache::ci::ensure;
mod dependencies;
pub(crate) mod git;
mod guard;
mod pins;
mod policy;
mod process;
mod receipt;
mod reg;
mod worktrees;
mod writer;

// A child can inherit a test lock until exec. Keep fork away from drop-and-relock
// assertions while letting the timeout fixtures spawn concurrently.
#[cfg(all(test, not(verus_keep_ghost)))]
static TEST_CHILDREN: std::sync::RwLock<()> = std::sync::RwLock::new(());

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
fn read_private(
    root: &Path,
    tools: &Path,
    interfaces: &[(&str, PathBuf)],
) -> Result<pins::Snapshot> {
    pins::read_with(root, tools, |input| verify_snapshot(input, interfaces))
}

#[cfg(not(verus_keep_ghost))]
fn verify_snapshot(input: Vec<u8>, interfaces: &[(&str, PathBuf)]) -> Result<()> {
    const VERIFIER: &str = "TRURETURING_REG_MANIFEST";
    let program = interfaces
        .iter()
        .find(|(name, _)| *name == VERIFIER)
        .map(|(_, path)| path.as_os_str().to_owned())
        .or_else(|| env::var_os(VERIFIER))
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| "trureturing-reg-manifest".into());
    let exe = env::current_exe()?;
    let package = exe.parent().ok_or("missing runtime directory")?;
    let managed = package.join("managed");
    let mut cmd = command(program);
    cmd.current_dir(if managed.is_dir() { &managed } else { package });
    let output = process::run(&mut cmd, process::Check::Manifest(&input)).map_err(|e| {
        pins::invalid(format!(
            "cannot run the installed Reg manifest verifier: {e}"
        ))
    })?;
    if output.status.success() {
        return Ok(());
    }
    let text = String::from_utf8_lossy(&output.stderr);
    let message = text.trim();
    if message.starts_with("REG-MANIFEST-") {
        Err(message.to_owned().into())
    } else {
        Err(pins::invalid(message))
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn launch_shard(root: &Path, stage: &Path, args: &[OsString]) -> Option<u8> {
    let request = writer::shard_reader(args)?;
    Some(launch(root, stage, || writer::shard(root, request)))
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn launch_members(root: &Path, stage: &Path, document: &[u8]) -> u8 {
    launch(root, stage, || writer::members(root, document))
}

#[cfg(not(verus_keep_ghost))]
fn launch(root: &Path, stage: &Path, write: impl FnOnce() -> u8) -> u8 {
    // The issued launcher reopens the installation before inspecting Git
    // settings. Keep that failure order even if the worker still holds the
    // original descriptor and the path has since been replaced.
    let config = env::var_os("TRURETURING_REG_CONFIG_DIR")
        .filter(|p| !p.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| root.join(".config/mise/conf.d"));
    let _guard = if config.join("reg-workspace.toml").is_file() {
        match shared_guard(root).and_then(|(_, guard)| {
            guard.try_lock_shared()?;
            Ok(guard)
        }) {
            Ok(guard) => Some(guard),
            Err(error) => {
                eprintln!(
                    "lean-cache-run: tools installation guard is busy or unavailable: {error}"
                );
                return 2;
            }
        }
    } else {
        None
    };
    if let Err(error) = git::configure_report(stage) {
        eprintln!("lean-cache-run: {error}");
        return 2;
    }
    write()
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
