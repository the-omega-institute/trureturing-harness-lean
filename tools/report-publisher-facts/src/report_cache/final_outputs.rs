//! Retain only the files verified by the final worker in this checkout.
//! The compiler may restore a strict subset of a portable shard. A declared
//! path alone is never evidence that a pre-existing local file is ours.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(evict => ensures
    evict == (available < 4294967296),
))]
fn low(available: u128) -> bool {
    available < 4 * 1024 * 1024 * 1024u128
}

// A successful group contributes its counters only after post-save cleanup.
// A failed upload is returned untouched and cannot initiate eviction.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        cleanup.requires(()),
        *old(saved) < usize::MAX,
        *old(generated) as int + count as int <= usize::MAX,
    ensures
        result is Ok ==> {
            &&& receipt is Ok
            &&& cleanup.ensures((),Ok(result->Ok_0))
            &&& *saved as int == *old(saved) as int + 1
            &&& *generated as int == *old(generated) as int + count
        },
        result is Err ==> {
            &&& *saved == *old(saved)
            &&& *generated == *old(generated)
            &&& match receipt {
                Err(e) => result == Err::<bool,E>(e),
                Ok(_) => cleanup.ensures((),result),
            }
        },
))]
pub(crate) fn commit<T, E>(
    receipt: Result<T, E>,
    count: usize,
    saved: &mut usize,
    generated: &mut usize,
    cleanup: impl FnOnce() -> Result<bool, E>,
) -> Result<bool, E> {
    receipt?;
    let evicted = cleanup()?;
    *saved += 1;
    *generated += count;
    Ok(evicted)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        validate.requires(()),
        remove.requires(()),
    ensures
        result is Ok ==> validate.ensures((),Ok(())) && remove.ensures((),result),
        result is Err ==> validate.ensures((),result) ||
            (validate.ensures((),Ok(())) && remove.ensures((),result)),
))]
fn retire<E>(
    validate: impl FnOnce() -> Result<(), E>,
    remove: impl FnOnce() -> Result<(), E>,
) -> Result<(), E> {
    validate()?;
    remove()
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{lock, Outputs};

#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::{checkout_guard, compiler_install::runtime::clean_path, report_shard};
    use rustix::fs::{openat, unlinkat, AtFlags, Mode, OFlags};
    use std::{
        collections::BTreeMap,
        fs::File,
        io,
        os::unix::fs::MetadataExt,
        path::{Path, PathBuf},
    };

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    pub(crate) fn lock(root: &Path) -> Result<File> {
        checkout_guard::checkout(root).map_err(|err| match err {
            checkout_guard::Failure::Busy(e) => e.into(),
            checkout_guard::Failure::Failed(message) => message.into(),
        })
    }

    // Use the locked checkout descriptor as anchor. Never follow a link in
    // .lake, a nested build path or the final component, even during eviction.
    fn inspect(root: &File, path: &Path) -> io::Result<(File, File, Identity)> {
        let flags = OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::CLOEXEC;
        let mut parent = root.try_clone()?;
        for part in Path::new(".lake/build")
            .iter()
            .chain(path.parent().unwrap().iter())
        {
            parent = openat(&parent, part, flags | OFlags::DIRECTORY, Mode::empty())?.into();
        }
        let file: File = openat(
            &parent,
            path.file_name().unwrap(),
            flags | OFlags::NONBLOCK,
            Mode::empty(),
        )?
        .into();
        let meta = file.metadata()?;
        if !meta.is_file() {
            return Err(io::Error::other("expected a regular Report worker output"));
        }
        // HFS+ timestamps can have one-second granularity.
        let digest = if meta.ctime_nsec() == 0 && meta.mtime_nsec() == 0 {
            use sha2::{Digest, Sha256};
            let mut hash = Sha256::new();
            io::copy(&mut &file, &mut hash)?;
            Some(hash.finalize().into())
        } else {
            None
        };
        Ok((
            parent,
            file,
            Identity {
                inode: (meta.dev(), meta.ino()),
                bytes: meta.len(),
                modified: (meta.mtime(), meta.mtime_nsec()),
                changed: (meta.ctime(), meta.ctime_nsec()),
                digest,
            },
        ))
    }

    #[derive(Clone, PartialEq, Eq)]
    struct Identity {
        inode: (u64, u64),
        bytes: u64,
        modified: (i64, i64),
        changed: (i64, i64),
        digest: Option<[u8; 32]>,
    }

    #[derive(Default)]
    pub(crate) struct Outputs(BTreeMap<PathBuf, Identity>);

    impl Outputs {
        pub(crate) fn capture(
            &mut self,
            root: &File,
            paths: impl IntoIterator<Item = String>,
        ) -> Result<()> {
            for path in paths {
                let relative = PathBuf::from(path);
                clean_path(&relative)?;
                let (_, _, current) = inspect(root, &relative)?;
                if self.0.get(&relative).is_some_and(|prior| *prior != current) {
                    return Err(format!("Report output changed: {}", relative.display()).into());
                }
                self.0.insert(relative, current);
            }
            Ok(())
        }
        pub(crate) fn reports<'a>(
            &mut self,
            root: &File,
            names: impl Iterator<Item = &'a String>,
        ) -> Result<()> {
            for name in names {
                self.capture(root, report_shard::report_outputs(name))?;
            }
            Ok(())
        }

        pub(crate) fn after_save(&mut self, root: &Path) -> Result<bool> {
            let stat = rustix::fs::statvfs(root)?;
            if stat.f_frsize == 0 {
                return Err("unknown checkout allocation unit".into());
            }
            self.evict(root, stat.f_bavail as u128 * stat.f_frsize as u128)
        }

        fn evict(&mut self, root: &Path, available: u128) -> Result<bool> {
            if !super::low(available) {
                return Ok(false);
            }
            let guard = lock(root)?;
            // Validate the entire prefix before any removal. Reopen each
            // parent immediately before unlinking without holding N fds.
            let pass = |remove: bool| -> Result<()> {
                let mut unlinked = BTreeMap::new();
                for (file, prior) in &self.0 {
                    let (parent, handle, current) = match inspect(&guard, file) {
                        Ok(found) => found,
                        Err(e) if e.kind() == io::ErrorKind::NotFound => continue,
                        Err(e) => return Err(e.into()),
                    };
                    // A successful unlink changes ctime on every hard link.
                    // Carry forward only the ctime observed through our open
                    // descriptor. All paths were checked before this pass.
                    let mut expected = prior.clone();
                    if let Some(changed) = unlinked.get(&prior.inode) {
                        expected.changed = *changed;
                    }
                    if expected != current {
                        return Err(format!("Report output changed: {}", file.display()).into());
                    }
                    if remove {
                        unlinkat(parent, file.file_name().unwrap(), AtFlags::empty())?;
                        let after = handle.metadata()?;
                        if after.nlink() > 0 {
                            unlinked.insert(prior.inode, (after.ctime(), after.ctime_nsec()));
                        }
                    }
                }
                Ok(())
            };
            super::retire(|| pass(false), || pass(true))?;
            self.0.clear();
            Ok(true)
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use std::{fs, os::unix::fs::symlink};

        #[test]
        fn failure_never_acknowledges_a_group_or_initiates_the_next_step() {
            use super::super::{commit, retire};
            let (mut saved, mut prepared) = (2, 9);
            let result = commit::<(), _>(Err("upload"), 3, &mut saved, &mut prepared, || {
                panic!("early cleanup")
            });
            assert_eq!(result, Err("upload"));
            assert_eq!((saved, prepared), (2, 9));
            for step in ["preflight", "unlink"] {
                let result = commit(Ok(()), 3, &mut saved, &mut prepared, || {
                    retire(
                        || {
                            if step == "preflight" {
                                Err(step)
                            } else {
                                Ok(())
                            }
                        },
                        || {
                            assert_eq!(step, "unlink");
                            Err("unlink")
                        },
                    )?;
                    Ok(true)
                });
                assert_eq!(result, Err(step));
                assert_eq!((saved, prepared), (2, 9));
            }
            assert_eq!(
                commit(Ok::<_, &str>(()), 3, &mut saved, &mut prepared, || Ok(true)),
                Ok(true)
            );
            assert_eq!((saved, prepared), (3, 12));
            assert_eq!(
                commit(Ok::<_, &str>(()), 0, &mut saved, &mut prepared, || Ok(
                    false
                )),
                Ok(false)
            );
            assert_eq!((saved, prepared), (4, 12));
        }

        #[test]
        fn evict_only_saved_outputs_under_pressure_and_reset_the_prefix() -> Result<()> {
            let tmp = tempfile::tempdir()?;
            let root = tmp.path();
            let build = root.join(".lake/build");
            let dir = build.join("lean-inspector/modules");
            fs::create_dir_all(&dir)?;
            let mut outputs = Outputs::default();
            // A concurrent test can inherit the locked descriptor until exec.
            // Release the fixture lock explicitly before testing reacquisition.
            let guard = lock(root)?;
            for name in ["A", "B"] {
                for path in report_shard::report_outputs(name) {
                    fs::write(build.join(path), name)?;
                }
                outputs.reports(&guard, std::iter::once(&name.to_owned()))?;
            }
            fs::write(build.join("A.olean"), b"known")?;
            fs::write(build.join("B.olean"), b"unrelated")?;
            outputs.capture(&guard, ["A.olean".into()])?;
            assert!(!outputs.evict(root, 1u128 << 32)?);
            assert_eq!(outputs.0.len(), 7);
            let error = outputs.evict(root, 1).unwrap_err();
            assert_eq!(
                error.downcast_ref::<io::Error>().unwrap().kind(),
                io::ErrorKind::WouldBlock
            );
            guard.unlock()?;
            fs::remove_file(dir.join("B.zip.trace"))?;
            assert!(outputs.evict(root, (1u128 << 32) - 1)?);
            assert!(outputs.0.is_empty());
            assert_eq!(dir.read_dir()?.count(), 0);
            assert!(!build.join("A.olean").exists());
            assert_eq!(fs::read(build.join("B.olean"))?, b"unrelated");
            Ok(())
        }

        #[test]
        fn remove_verified_hard_links_without_claiming_other_names() -> Result<()> {
            let tmp = tempfile::tempdir()?;
            let root = tmp.path();
            let build = root.join(".lake/build");
            fs::create_dir_all(&build)?;
            fs::write(build.join("a"), "same")?;
            fs::hard_link(build.join("a"), build.join("b"))?;
            fs::hard_link(build.join("b"), build.join("keep"))?;
            let mut outputs = Outputs::default();
            let guard = lock(root)?;
            outputs.capture(&guard, ["a".into(), "b".into()])?;
            guard.unlock()?;
            assert!(outputs.evict(root, 0)?);
            assert_eq!(build.read_dir()?.count(), 1);
            assert_eq!(fs::read(build.join("keep"))?, b"same");
            Ok(())
        }

        #[test]
        fn changed_outputs_block_the_entire_cleanup_before_any_unlink() -> Result<()> {
            for fault in ["overwrite", "replace", "symlink", "parent"] {
                let tmp = tempfile::tempdir()?;
                let root = tmp.path();
                let build = root.join(".lake/build");
                fs::create_dir_all(build.join("sub"))?;
                let file = build.join("sub/z");
                let first = build.join("a");
                fs::write(&first, b"old")?;
                fs::write(&file, b"old")?;
                let mut outputs = Outputs::default();
                let guard = lock(root)?;
                outputs.capture(&guard, ["a".into(), "sub/z".into()])?;
                guard.unlock()?;
                match fault {
                    "overwrite" => {
                        fs::write(&file, b"new")?;
                    }
                    "replace" => {
                        fs::rename(&file, build.join("previous"))?;
                        fs::write(&file, b"old")?;
                    }
                    "symlink" => {
                        fs::remove_file(&file)?;
                        symlink(&first, &file)?;
                    }
                    _ => {
                        fs::rename(build.join("sub"), build.join("other"))?;
                        symlink("other", build.join("sub"))?;
                    }
                }
                assert!(outputs.evict(root, 0).is_err(), "{fault}");
                assert!(first.is_file() && file.is_file());
            }
            Ok(())
        }
    }
}
