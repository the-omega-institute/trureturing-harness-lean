//! Restore the six source members in a checkout already containing the Inspector workspaces.
#![cfg(not(verus_keep_ghost))]

use crate::policy::{materialized_action, MaterializedAction};
use crate::reg_manifest::Result;
use std::fs::{self, File, OpenOptions};
use std::io::{ErrorKind, Write};
use std::os::unix::fs::{symlink, PermissionsExt};
use std::path::{Path, PathBuf};

const MEMBERS: [&str; 6] = [
    "lean-inspector/lake-manifest.json",
    "lean-inspector/lakefile.lean",
    "lean-inspector-reg/lake-manifest.json",
    "lean-inspector-reg/lakefile.toml",
    "lean-inspector-interface/lake-manifest.json",
    "lean-inspector-interface/lakefile.toml",
];

fn physical_dir(path: &Path) -> Result<()> {
    if !fs::symlink_metadata(path)?.is_dir() {
        return Err(format!("expected physical directory at {}", path.display()).into());
    }
    Ok(())
}

fn ensure_dir(path: &Path) -> Result<()> {
    match fs::create_dir(path) {
        Ok(()) => Ok(()),
        Err(e) if e.kind() == ErrorKind::AlreadyExists => physical_dir(path),
        Err(e) => Err(e.into()),
    }
}

fn observed(path: &Path) -> Result<Option<Vec<u8>>> {
    match fs::symlink_metadata(path) {
        Ok(metadata) if metadata.is_file() => Ok(Some(fs::read(path)?)),
        Ok(_) => Err(format!("expected ordinary source file at {}", path.display()).into()),
        Err(e) if e.kind() == ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e.into()),
    }
}

fn snapshot(source: &Path, dest: &Path) -> Result<()> {
    let meta = fs::symlink_metadata(source)?;
    if meta.is_dir() {
        fs::create_dir(dest)?;
        for member in fs::read_dir(source)? {
            let member = member?;
            snapshot(&member.path(), &dest.join(member.file_name()))?;
        }
        fs::set_permissions(dest, meta.permissions())?;
    } else if meta.is_file() {
        fs::copy(source, dest)?;
    } else if meta.is_symlink() {
        symlink(fs::read_link(source)?, dest)?;
    } else {
        return Err(format!("cannot preserve {}", source.display()).into());
    }
    Ok(())
}

/// A complete snapshot is published before any changed member is replaced. An interruption
/// leaves the prior contributor bytes in that snapshot and all unrelated active files in place.
pub(super) fn restore(root: &Path, distribution: &Path, mode: &str) -> Result<()> {
    let root = root.canonicalize()?;
    let active = root.join("tools");
    physical_dir(&active)?;
    let distribution = distribution.canonicalize()?.join("tools");
    physical_dir(&distribution)?;
    if mode == "check-materialized-pins" {
        let source = crate::reg_manifest::parse(&fs::read(root.join("lake-manifest.json"))?)?;
        for relative in MEMBERS
            .iter()
            .filter(|name| name.ends_with("/lake-manifest.json"))
        {
            let path = distribution.join(relative);
            physical_dir(path.parent().unwrap())?;
            let bytes =
                observed(&path)?.ok_or_else(|| format!("missing Inspector input {relative}"))?;
            crate::reg_manifest::inspector_inputs(&source, &crate::reg_manifest::parse(&bytes)?)?;
        }
        return Ok(());
    }
    let writer = mode == "restore-materialized";
    let mut locks = Vec::new();
    if writer {
        let build = root.join("build");
        ensure_dir(&build)?;
        let recovery = build.join("retained-inspectors");
        ensure_dir(&recovery)?;
        let lock = |path: PathBuf| -> Result<File> {
            if let Ok(meta) = fs::symlink_metadata(&path) {
                if !meta.is_file() {
                    return Err(format!("invalid installation lock: {}", path.display()).into());
                }
            }
            let file = OpenOptions::new()
                .create(true)
                .truncate(false)
                .read(true)
                .write(true)
                .open(path)?;
            file.try_lock()?;
            Ok(file)
        };
        locks.push(lock(recovery.join("install.lock"))?);
        let cache = build.join("tools-releases");
        if cache.exists() || root.join("Meta/tools-release.json").exists() {
            ensure_dir(&cache)?;
            locks.push(lock(cache.join("install.lock"))?);
        }
    }
    let mut changes = Vec::new();
    for relative in MEMBERS {
        let src = distribution.join(relative);
        let dest = active.join(relative);
        physical_dir(src.parent().unwrap())?;
        physical_dir(dest.parent().unwrap())?;
        let bytes = observed(&src)?.ok_or_else(|| format!("missing released member {relative}"))?;
        let before = observed(&dest)?;
        let action = materialized_action(
            before.is_some(),
            before.as_deref() == Some(bytes.as_slice()),
        );
        if !matches!(action, MaterializedAction::Keep) {
            changes.push((dest, bytes));
        }
    }
    if changes.is_empty() || mode == "admit-materialized" {
        return Ok(());
    }
    if !writer {
        return Err("materialized Inspector source requires repair".into());
    }
    let recovery = root.join("build/retained-inspectors");
    let backup = tempfile::Builder::new()
        .prefix("previous-")
        .tempdir_in(&recovery)?;
    snapshot(&active, &backup.path().join("tools"))?;
    let retained = backup.keep();
    eprintln!(
        "Preserved the previous tools directory at {}",
        retained.join("tools").display()
    );
    for (path, bytes) in changes {
        let mut staged = tempfile::NamedTempFile::new_in(path.parent().unwrap())?;
        staged.write_all(&bytes)?;
        staged
            .as_file()
            .set_permissions(fs::Permissions::from_mode(0o644))?;
        staged.as_file().sync_all()?;
        staged.persist(path)?;
    }
    Ok(())
}
