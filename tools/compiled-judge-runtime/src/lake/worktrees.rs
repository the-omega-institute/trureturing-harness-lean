//! Identify linked checkouts before considering a Release archive.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use std::time::Duration;

#[cfg_attr(verus_keep_ghost, verus_spec(reason => ensures
    message@.len() == 0 ==> reason == fallback,
    message@.len() > 0 ==> reason == message
))]
fn git_failure<'a>(message: &'a str, fallback: &'a str) -> &'a str {
    if message.is_empty() {
        fallback
    } else {
        message
    }
}

#[cfg(not(verus_keep_ghost))]
fn physical(path: &Path) -> PathBuf {
    if let Ok(found) = path.canonicalize() {
        return found;
    }
    match (
        path.parent().and_then(|p| p.canonicalize().ok()),
        path.file_name(),
    ) {
        (Some(parent), Some(name)) => parent.join(name),
        _ => path.to_owned(),
    }
}

#[cfg(not(verus_keep_ghost))]
fn git(root: &Path, args: &[&str], fallback: &str) -> Result<String> {
    let output = dependencies::run(root, "git", args, Duration::from_secs(120))?;
    if output.status.success() {
        return Ok(String::from_utf8(output.stdout)?);
    }
    let message = std::str::from_utf8(&output.stderr)?.trim();
    Err(git_failure(message, fallback).to_owned().into())
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn linked(root: &Path) -> Result<bool> {
    let marker = physical(root).join(".git");
    if !marker.is_file() {
        return Ok(false);
    }
    let resolve = |flag: &str, message: &str| -> Result<PathBuf> {
        let path = git(root, &["rev-parse", flag], message)?;
        Ok(root.join(path.trim()))
    };
    let directory = resolve(
        "--absolute-git-dir",
        "could not resolve worktree Git directory",
    )?;
    let common = resolve("--git-common-dir", "could not resolve common Git directory")?;
    Ok(physical(&directory) != physical(&common))
}
