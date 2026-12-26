//! Private frozen-refresh batch destination. The caller owns the directory
//! throughout validation and replacement and uses the set only after success.
#![cfg(not(verus_keep_ghost))]
use crate::aggregate::{BUNDLE, RAW};
use crate::receipt::{Result, Snapshot};
use crate::{inventory, policy, stage};
use rustix::fs::FileType;
use sha2::{Digest, Sha256};
use std::ffi::OsStr;
use std::fs;
use std::io;
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};

fn target(dir: &Path, index: usize) -> PathBuf {
    dir.join(format!("report.json{}", &BUNDLE[index][RAW.len()..]))
}

fn existing(path: &Path) -> Result<bool> {
    match path.symlink_metadata() {
        Ok(m) if m.is_file() => Ok(true),
        Ok(_) => Err(format!("expected a regular report destination: {}", path.display()).into()),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(false),
        Err(e) => Err(e.into()),
    }
}

fn same(a: &fs::Metadata, b: &fs::Metadata) -> bool {
    (a.dev(), a.ino()) == (b.dev(), b.ino())
}

// Probe only for ambiguous spellings, on the batch filesystem itself.
pub(super) fn folds_case(dir: &Path) -> io::Result<bool> {
    let probe = tempfile::Builder::new().prefix(".case-").tempfile_in(dir)?;
    let upper = probe.path().file_name().unwrap().to_ascii_uppercase();
    match dir.join(upper).metadata() {
        Ok(m) => Ok(same(&m, &probe.as_file().metadata()?)),
        Err(e) if e.kind() == io::ErrorKind::NotFound => Ok(false),
        Err(e) => Err(e),
    }
}

// A reserved symlink may begin resolving only when we create an output.
// Follow its final links relative to each physical parent. Let the OS
// resolve directory links and '..', including on case-insensitive volumes.
fn points_into_batch(mut path: PathBuf, dir: &fs::Metadata, outputs: &[PathBuf]) -> Result<bool> {
    for _ in 0..40 {
        let parent = path.parent().ok_or("missing protected path parent")?;
        match fs::read_link(&path) {
            Ok(link) => path = parent.join(link),
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                let Some(leaf) = path.file_name() else {
                    return Ok(false);
                };
                let Some(name) = outputs
                    .iter()
                    .filter_map(|p| p.file_name())
                    .find(|name| leaf.eq_ignore_ascii_case(name))
                else {
                    return Ok(false);
                };
                match parent.metadata() {
                    Ok(m) if !same(&m, dir) => return Ok(false),
                    Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(false),
                    Err(e) => return Err(e.into()),
                    Ok(_) => (),
                }
                if name == leaf {
                    return Ok(true);
                }
                return Ok(folds_case(parent)?);
            }
            Err(e) => return Err(e.into()),
        }
    }
    Err("too many protected path links".into())
}

fn report_files(dir: &Path) -> Vec<PathBuf> {
    (0..BUNDLE.len()).map(|i| target(dir, i)).collect()
}

fn check(dir: &Path, host: &Path, parent: &fs::Metadata) -> Result<bool> {
    check_paths(dir, host, parent, &report_files(dir))
}

fn check_paths(
    dir: &Path,
    host: &Path,
    parent: &fs::Metadata,
    outputs: &[PathBuf],
) -> Result<bool> {
    if !dir.is_absolute()
        || !parent.is_dir()
        || dir.canonicalize()? != dir
        || !same(parent, &dir.metadata()?)
    {
        return Err("expected a stable physical batch directory".into());
    }
    let mut prior = Vec::new();
    for path in outputs {
        if existing(path)? {
            prior.push(path.metadata()?);
        }
    }
    let canonical = host.join(".lake/build/stratalint");
    let protected = BUNDLE.iter().map(|m| canonical.join(m)).chain([
        canonical.join("raw-lean-report.json.reuse.json"),
        host.join(".lake/build/lean-inspector/report.zip"),
        host.join(".lake/lean-report-seed-base.json"),
    ]);
    for reserved in protected {
        let alias = match reserved.metadata() {
            Ok(m) => prior.iter().any(|old| same(old, &m)),
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                points_into_batch(reserved, parent, outputs)?
            }
            Err(e) => return Err(e.into()),
        };
        if alias {
            return Ok(false);
        }
    }
    Ok(true)
}

fn replace(
    dir: &Path,
    staged: &Path,
    mut install: impl FnMut(&Path, &Path) -> io::Result<()>,
) -> Result<()> {
    let previous = tempfile::Builder::new()
        .prefix(".previous-")
        .tempdir_in(dir)?;
    let mut saved = [false; 5];
    for (i, slot) in saved.iter_mut().enumerate() {
        let old = target(dir, i);
        if existing(&old)? {
            fs::hard_link(&old, previous.path().join(BUNDLE[i]))?;
            *slot = true;
        }
    }
    for step in 0..BUNDLE.len() {
        let i = policy::install_member(step);
        if let Err(error) = install(&staged.join(BUNDLE[i]), &target(dir, i)) {
            let mut failed = None;
            for done in (0..step).rev() {
                let j = policy::install_member(done);
                let dest = target(dir, j);
                let restored = if saved[j] {
                    fs::rename(previous.path().join(BUNDLE[j]), &dest)
                } else {
                    fs::remove_file(&dest)
                };
                if let Err(e) = restored {
                    failed = Some(e);
                }
            }
            if let Some(e) = failed {
                let kept = previous.keep();
                return Err(format!(
                    "replacement failed: {error}, restore failed: {e}, backups retained at {}",
                    kept.display()
                )
                .into());
            }
            return Err(error.into());
        }
    }
    Ok(())
}

// A glob sees the stored spelling, which can differ from the name used
// for replacement. Check both, including an existing REPORT.JSON on a
// case-insensitive volume. External private directories need no traversal.
fn registered_inputs(
    host: &Path,
    dir: &Path,
    observed: &Snapshot,
    mut outputs: Vec<PathBuf>,
) -> Result<()> {
    if !dir.starts_with(host) {
        return Ok(());
    }
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let path = entry.path();
        if !outputs.contains(&path) && observed.includes(&entry.metadata()?) {
            outputs.push(path);
        }
    }
    inventory::check_outputs(host, &outputs, FileType::RegularFile, || folds_case(dir))?;
    Ok(())
}

pub(super) fn check_destination(host: &Path, dir: &Path) -> Result<fs::Metadata> {
    let parent = dir.metadata()?;
    if !check(dir, host, &parent)? {
        return Err("scoped output aliases the canonical report or receipt".into());
    }
    Ok(parent)
}

fn admit(host: &Path, dir: &Path) -> Result<(fs::Metadata, Snapshot)> {
    let parent = check_destination(host, dir)?;
    let mut observed = Snapshot::default();
    for i in 0..BUNDLE.len() {
        observed.track_optional(&target(dir, i))?;
    }
    registered_inputs(host, dir, &observed, report_files(dir))?;
    Ok((parent, observed))
}

fn check_log_paths(host: &Path, dir: &Path, outputs: Vec<PathBuf>) -> Result<()> {
    if !check_paths(dir, host, &dir.metadata()?, &outputs)? {
        return Err("scoped logs alias the canonical report or receipt".into());
    }
    let mut observed = Snapshot::default();
    for path in &outputs {
        observed.track_optional(path)?;
    }
    registered_inputs(host, dir, &observed, outputs)
}

pub(super) fn check_logs(host: &Path, dir: &Path, names: &[&str]) -> Result<()> {
    check_log_paths(host, dir, names.iter().map(|n| dir.join(n)).collect())
}

fn overlaps(path: &Path, reserved: impl Iterator<Item = PathBuf>) -> Result<bool> {
    let parent = path.parent().ok_or("missing log parent")?;
    let leaf = path.file_name().ok_or("missing log filename")?;
    for file in reserved {
        if file.parent() == Some(parent)
            && file.file_name().unwrap().eq_ignore_ascii_case(leaf)
            && (file == path || folds_case(parent)?)
        {
            return Ok(true);
        }
    }
    Ok(false)
}

// Check each missing component before creating it. In particular the
// just-removed seal must not turn into a directory on a failed invocation.
pub(super) fn log_directory(host: &Path, batch: &Path, requested: &Path) -> Result<PathBuf> {
    let mut missing = Vec::new();
    let mut base = requested;
    while !base.try_exists()? {
        missing.push(base.file_name().ok_or("missing log directory name")?);
        base = base.parent().ok_or("missing log directory parent")?;
    }
    let mut dir = base.canonicalize()?;
    for name in missing.into_iter().rev() {
        let next = dir.join(name);
        if overlaps(&next, report_files(batch).into_iter())? {
            return Err("log directory overlaps a batch output".into());
        }
        let paths = std::slice::from_ref(&next);
        if !check_paths(&dir, host, &dir.metadata()?, paths)? {
            return Err("log directory overlaps a canonical report or receipt".into());
        }
        inventory::check_outputs(host, paths, FileType::Directory, || folds_case(&dir))?;
        fs::create_dir(&next)?;
        dir = next;
    }
    if !dir.is_dir() || requested.is_symlink() {
        return Err("expected a physical scoped log directory".into());
    }
    Ok(dir)
}

// An append, unlike replacement, also changes every other link to the
// file. Require a private regular file and reserve even absent batch names
// such as the seal we just invalidated.
pub(super) fn check_activity(
    host: &Path,
    path: &Path,
    batch: &Path,
    logs: &Path,
    log_files: impl Iterator<Item = &'static str>,
) -> Result<()> {
    let parent = path
        .parent()
        .ok_or("missing activity directory")?
        .canonicalize()?;
    let leaf = path.file_name().ok_or("missing activity filename")?;
    let dest = parent.join(leaf);
    check_log_paths(host, &parent, vec![dest.clone()])?;
    if existing(&dest)? && dest.metadata()?.nlink() != 1 {
        return Err("expected an unshared activity log".into());
    }
    let reserved = report_files(batch)
        .into_iter()
        .chain(log_files.map(|n| logs.join(n)));
    if overlaps(&dest, reserved)? {
        return Err("activity log overlaps a report or phase output".into());
    }
    Ok(())
}

pub(super) fn invalidate(host: &Path, dir: &Path) -> Result<()> {
    admit(host, dir)?;
    let seal = target(dir, 2);
    if existing(&seal)? {
        fs::remove_file(seal)?;
    }
    Ok(())
}

pub(super) fn run(roots: &OsStr, discovery: &Path, work: &Path, dir: &Path) -> Result<i32> {
    publish(roots, discovery, work, dir).map(|_| 0)
}

pub(super) fn publish(roots: &OsStr, discovery: &Path, work: &Path, dir: &Path) -> Result<String> {
    let host = std::env::current_dir()?.canonicalize()?;
    let (parent, observed) = admit(&host, dir)?;
    let (temp, mut accepted) = stage::validate(roots, discovery, work, dir)?;
    let staged = temp.path();
    let digest = format!("{:x}", sha2::digest::Output::<Sha256>::from(accepted[0]));
    let checksum = format!("{digest}  report.json\n");
    fs::write(staged.join(BUNDLE[1]), checksum.as_bytes())?;
    accepted[1] = Sha256::digest(checksum.as_bytes()).into();
    if stage::fingerprints(staged)? != accepted {
        return Err("publication snapshot changed after normalization".into());
    }
    registered_inputs(&host, dir, &observed, report_files(dir))?;
    if !policy::batch_candidate(observed.unchanged().is_ok(), !check(dir, &host, &parent)?) {
        return Err("changed or protected batch destination".into());
    }
    replace(dir, staged, |source, dest| fs::rename(source, dest))?;
    Ok(digest)
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn distinguish_reserved_aliases_from_unrelated_missing_files() {
        use std::os::unix::fs::symlink;
        let root = tempfile::tempdir().unwrap();
        let host = root.path().canonicalize().unwrap();
        let dir = host.join("batch");
        fs::create_dir_all(dir.join("inside")).unwrap();
        let parent = dir.metadata().unwrap();
        let state = host.join(".lake/build/lean-inspector");
        fs::create_dir_all(&state).unwrap();
        symlink(&dir.join("inside"), host.join("via")).unwrap();
        symlink("../../../next", state.join("report.zip")).unwrap();
        for i in 0..5 {
            let next = host.join("next");
            symlink(target(Path::new("via/.."), i), &next).unwrap();
            assert!(!check(&dir, &host, &parent).unwrap());
            fs::remove_file(&next).unwrap();
        }
        symlink("batch/REPORT.JSON", host.join("next")).unwrap();
        fs::write(dir.join("lower"), "").unwrap();
        let folds = dir.join("LOWER").exists();
        assert_eq!(folds_case(&dir).unwrap(), folds);
        assert_eq!(check(&dir, &host, &parent).unwrap(), !folds);
        assert_eq!(fs::read_dir(&dir).unwrap().count(), 2);
        fs::remove_file(host.join("next")).unwrap();
        symlink("batch/other", host.join("next")).unwrap();
        assert!(check(&dir, &host, &parent).unwrap());
        fs::rename(&dir, host.join("prior")).unwrap();
        fs::create_dir(&dir).unwrap();
        assert!(check(&dir, &host, &parent).is_err());
    }

    #[test]
    fn rollback_each_replacement_with_every_prior_subset() {
        for mask in 0u32..32 {
            for fault in 0..5 {
                let parent = tempfile::tempdir().unwrap();
                let dir = parent.path();
                let temp = tempfile::tempdir_in(dir).unwrap();
                let staged = temp.path();
                for (i, name) in BUNDLE.iter().enumerate() {
                    fs::write(staged.join(name), format!("new{i}")).unwrap();
                    if mask & (1 << i) != 0 {
                        fs::write(target(dir, i), format!("old{i}")).unwrap();
                    }
                }
                let mut count = 0;
                let result = replace(dir, staged, |from, to| {
                    let index = [1, 2, 3, 4, 0][count];
                    assert_eq!(to, target(dir, index));
                    assert_eq!(from, staged.join(BUNDLE[index]));
                    count += 1;
                    if count == fault + 1 {
                        return Err(io::Error::other("injected replacement failure"));
                    }
                    fs::rename(from, to)
                });
                assert!(result
                    .unwrap_err()
                    .to_string()
                    .contains("injected replacement"));
                assert_eq!(count, fault + 1);
                for i in 0..5 {
                    let path = target(dir, i);
                    if mask & (1 << i) != 0 {
                        assert_eq!(fs::read_to_string(path).unwrap(), format!("old{i}"));
                    } else {
                        assert!(!path.exists());
                    }
                }
                assert_eq!(
                    fs::read_dir(dir).unwrap().count(),
                    1 + mask.count_ones() as usize
                );
            }
        }
    }

    #[test]
    fn keep_backup_on_failed_restoration_and_finish_other_restores() {
        let root = tempfile::tempdir().unwrap();
        let dir = root.path();
        let temp = tempfile::tempdir_in(dir).unwrap();
        for (i, name) in BUNDLE.iter().enumerate() {
            fs::write(temp.path().join(name), "new").unwrap();
            fs::write(target(dir, i), format!("old{i}")).unwrap();
        }
        let err = replace(dir, temp.path(), |from, to| {
            if to == target(dir, 0) {
                fs::remove_file(target(dir, 3))?;
                fs::create_dir(target(dir, 3))?;
                return Err(io::Error::other("report replacement failed"));
            }
            fs::rename(from, to)
        })
        .unwrap_err()
        .to_string();
        assert!(err.contains("restore failed"), "{err}");
        let retained = Path::new(err.split_once("backups retained at ").unwrap().1);
        assert_eq!(retained.parent(), Some(dir));
        assert_eq!(fs::read(retained.join(BUNDLE[3])).unwrap(), b"old3");
        for i in [0, 1, 2, 4] {
            assert_eq!(
                fs::read_to_string(target(dir, i)).unwrap(),
                format!("old{i}")
            );
        }
    }
}
