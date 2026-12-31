//! Install authenticated files from a private stage on the destination filesystem.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (same_device && same_inode)
))]
fn can_rollback(same_device: bool, same_inode: bool) -> bool {
    same_device && same_inode
}

#[cfg(not(verus_keep_ghost))]
pub use runtime::install;

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use rustix::fs::{linkat, mkdirat, open, openat, statat, unlinkat};

    use rustix::fs::{AtFlags, FileType, Mode, OFlags, Stat};
    use rustix::io::Errno;
    use std::collections::BTreeSet;
    use std::io;
    use std::os::fd::OwnedFd;
    use std::path::{Path, PathBuf};

    const DIRECTORY: OFlags = OFlags::RDONLY
        .union(OFlags::CLOEXEC)
        .union(OFlags::DIRECTORY)
        .union(OFlags::NOFOLLOW);

    struct Created {
        relative: PathBuf,
        identity: Stat,
        directory: bool,
        // Only single-member replacement pins nested rollback destinations.
        // Ordinary shard installation must stay descriptor-bounded.
        pinned: Option<OwnedFd>,
    }

    // Reopen one parent chain at a time so wide compiler shards do not exhaust descriptors.
    fn parent(
        anchor: &OwnedFd,
        relative: &Path,
        mut journal: Option<&mut Vec<Created>>,
        pin: bool,
    ) -> io::Result<OwnedFd> {
        let mut dir = anchor.try_clone()?;
        let mut prefix = PathBuf::new();
        for part in relative.parent().unwrap().iter() {
            prefix.push(part);
            dir = match openat(&dir, part, DIRECTORY, Mode::empty()) {
                Err(Errno::NOENT) if journal.is_some() => {
                    let created = match mkdirat(&dir, part, Mode::from_raw_mode(0o777)) {
                        Ok(()) => true,
                        Err(Errno::EXIST) => false,
                        Err(e) => return Err(e.into()),
                    };
                    let child = openat(&dir, part, DIRECTORY, Mode::empty())?;
                    if created {
                        journal.as_deref_mut().unwrap().push(Created {
                            relative: prefix.clone(),
                            identity: rustix::fs::fstat(&child)?,
                            directory: true,
                            pinned: pin.then_some(dir),
                        });
                    }
                    child
                }
                result => result?,
            };
        }
        Ok(dir)
    }

    fn rollback(anchor: &OwnedFd, entry: Created) -> io::Result<()> {
        let dir = match entry.pinned {
            Some(dir) => dir,
            None => parent(anchor, &entry.relative, None, false)?,
        };
        let name = entry.relative.file_name().unwrap();
        let current = statat(&dir, name, AtFlags::SYMLINK_NOFOLLOW)?;
        if super::can_rollback(
            current.st_dev == entry.identity.st_dev,
            current.st_ino == entry.identity.st_ino,
        ) {
            let flags = if entry.directory {
                AtFlags::REMOVEDIR
            } else {
                AtFlags::empty()
            };
            unlinkat(&dir, name, flags)?;
        }
        Ok(())
    }

    /// The caller owns the private stage and supplies verified, normalized relative names.
    /// The root may be absent, but its parent must exist. Hard links never overwrite.
    pub fn install(
        root: &Path,
        stage: &Path,
        files: &BTreeSet<String>,
        checkpoint: impl FnMut() -> io::Result<()>,
    ) -> io::Result<()> {
        if files.is_empty() {
            return Ok(());
        }
        let Some(base) = root.file_name() else {
            return Err(io::ErrorKind::InvalidInput.into());
        };
        let base_parent = root
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        install_at(
            || Ok((open(base_parent, DIRECTORY, Mode::empty())?, Some(base))),
            stage,
            files,
            checkpoint,
        )
    }

    // With no child name, install directly under the pinned build directory.
    // All links and reverse rollback then use the same anchor as displacement.
    pub(crate) fn install_at<'a>(
        destination: impl FnOnce() -> io::Result<(OwnedFd, Option<&'a std::ffi::OsStr>)>,
        stage: &Path,
        files: &BTreeSet<String>,
        mut checkpoint: impl FnMut() -> io::Result<()>,
    ) -> io::Result<()> {
        if files
            .iter()
            .any(|s| s.split('/').any(|p| matches!(p, "" | "." | "..")))
        {
            return Err(io::ErrorKind::InvalidInput.into());
        }
        let (anchor, base) = destination()?;
        if base.is_some_and(|name| Path::new(name).file_name() != Some(name)) {
            return Err(io::ErrorKind::InvalidInput.into());
        }
        let staged = open(stage, DIRECTORY, Mode::empty())?;
        let mut journal = Vec::new();
        let result = files
            .iter()
            .try_for_each(|file| -> io::Result<()> {
                let source = Path::new(file);
                let dir = parent(&staged, source, None, false)?;
                let name = source.file_name().unwrap();
                let identity = statat(&dir, name, AtFlags::SYMLINK_NOFOLLOW)?;
                if FileType::from_raw_mode(identity.st_mode) != FileType::RegularFile {
                    return Err(io::ErrorKind::InvalidData.into());
                }
                let relative = match base {
                    Some(base) => Path::new(base).join(source),
                    None => source.to_owned(),
                };
                let target = parent(&anchor, &relative, Some(&mut journal), base.is_none())?;
                linkat(&dir, name, &target, name, AtFlags::empty())?;
                journal.push(Created {
                    relative,
                    identity,
                    directory: false,
                    pinned: base.is_none().then_some(target),
                });
                // Even the final link must be recoverable before observing cancellation.
                checkpoint()
            })
            .and_then(|()| {
                if base.is_none() {
                    for entry in &journal {
                        if let Some(dir) = &entry.pinned {
                            let current = parent(&anchor, &entry.relative, None, false)?;
                            let expected = rustix::fs::fstat(dir)?;
                            let actual = rustix::fs::fstat(current)?;
                            if (expected.st_dev, expected.st_ino) != (actual.st_dev, actual.st_ino)
                            {
                                return Err(io::Error::other("installation parent changed"));
                            }
                        }
                    }
                }
                Ok(())
            });
        if result.is_err() {
            for entry in journal.into_iter().rev() {
                // Preserve the installation error and keep rolling back independent paths.
                let _ = rollback(&anchor, entry);
            }
        }
        result
    }
}
