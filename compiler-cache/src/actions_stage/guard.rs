//! The installer owns the exclusive guard until the returned file is dropped.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// The continuation must invalidate the previous marker before scope discovery.
// Complete installs may first determine that there is no work to stage.
#[cfg_attr(verus_keep_ghost, verus_spec(early => ensures early == !complete))]
pub(crate) fn invalidate_before_plan(complete: bool) -> bool {
    !complete
}

#[cfg_attr(verus_keep_ghost, verus_spec(raise => ensures
    raise == (python312 && !ignored),
))]
fn metadata_error(python312: bool, ignored: bool) -> bool {
    python312 && !ignored
}

#[cfg(test)]
pub(crate) use runtime::{Resolve, acquire};

#[cfg(test)]
mod runtime {
    use crate::actions_identity::runtime::{file_error, quoted};
    use sha2::{Digest, Sha256};
    use std::fs::{self, File, TryLockError};
    use std::io::{self, Seek, SeekFrom};
    use std::os::unix::ffi::OsStrExt;
    use std::path::{Path, PathBuf};

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    // Path.resolve(strict=False) follows even dangling links, resolving each
    // relative target against the link's parent before processing the next "..".
    fn resolve(path: &Path) -> io::Result<PathBuf> {
        let parts = |p: &Path| {
            p.iter()
                .rev()
                .map(|s| Some(s.to_owned()))
                .collect::<Vec<_>>()
        };
        let mut pending = parts(&std::path::absolute(path)?);
        let mut active = Vec::new();
        let mut resolved = PathBuf::new();
        while let Some(part) = pending.pop() {
            let Some(name) = part else {
                active.pop();
                continue;
            };
            if name == ".." {
                resolved.pop();
            } else if name != "." {
                resolved.push(name);
                if active.contains(&resolved) {
                    continue;
                }
                if let Ok(target) = fs::read_link(&resolved) {
                    active.push(resolved.clone());
                    resolved.pop();
                    pending.push(None); // end of this target's expansion
                    pending.extend(parts(&target));
                }
            }
        }
        Ok(resolved)
    }

    // str(path).encode() rejects surrogate-escaped bytes in the resolved name.
    fn address(lake: &Path) -> Result<String> {
        let bytes = lake.as_os_str().as_bytes();
        let mut chunks = bytes.utf8_chunks();
        if let Some(first) = chunks.next().filter(|chunk| !chunk.invalid().is_empty()) {
            let start = first.valid().chars().count();
            let count = first.invalid().len()
                + chunks
                    .take_while(|c| c.valid().is_empty())
                    .map(|c| c.invalid().len())
                    .sum::<usize>();
            let what = if count == 1 {
                format!(
                    "character '\\udc{:02x}' in position {start}",
                    first.invalid()[0]
                )
            } else {
                format!("characters in position {start}-{}", start + count - 1)
            };
            return Err(format!(
                "UnicodeEncodeError: 'utf-8' codec can't encode {what}: surrogates not allowed"
            )
            .into());
        }
        Ok(format!("{:x}.lock", Sha256::digest(bytes)))
    }

    // Path.mkdir(parents=True, exist_ok=True) reports the failing ancestor.
    fn mkdir(path: &Path) -> Result<()> {
        let mut result = fs::create_dir(path);
        if let (Err(e), Some(parent)) = (&result, path.parent()) {
            if e.kind() == io::ErrorKind::NotFound && !parent.as_os_str().is_empty() {
                mkdir(parent)?;
                result = fs::create_dir(path);
            }
        }
        match result {
            Ok(()) => Ok(()),
            Err(_) if path.is_dir() => Ok(()),
            Err(e) => Err(file_error(path.as_os_str(), e).into()),
        }
    }

    // The original executable finds python3 on PATH. Do not infer its semantics
    // from a build host, the lock location or the version of a different job.
    #[derive(Clone, Copy)]
    pub(crate) enum Resolve {
        Python312,
        Python314,
    }

    impl Resolve {
        pub(crate) fn is_dir(self, path: &Path) -> std::result::Result<bool, String> {
            Ok(self.probe(path, true)?.is_some_and(|m| m.is_dir()))
        }

        pub(crate) fn is_file(self, path: &Path) -> std::result::Result<bool, String> {
            Ok(self.probe(path, true)?.is_some_and(|m| m.is_file()))
        }

        pub(crate) fn is_link(self, path: &Path) -> std::result::Result<bool, String> {
            Ok(self.probe(path, false)?.is_some_and(|m| m.is_symlink()))
        }

        // Path predicates in 3.12 propagate access errors. In 3.14 all
        // metadata failures become false. Opening a file is not a predicate.
        pub(crate) fn predicate(
            self,
            path: &Path,
            result: io::Result<fs::Metadata>,
        ) -> std::result::Result<Option<fs::Metadata>, String> {
            match result {
                Ok(meta) => Ok(Some(meta)),
                Err(e) => {
                    let ignored = matches!(
                        e.raw_os_error(),
                        Some(libc::ENOENT | libc::ENOTDIR | libc::EBADF | libc::ELOOP)
                    );
                    if super::metadata_error(matches!(self, Self::Python312), ignored) {
                        Err(file_error(path.as_os_str(), e))
                    } else {
                        Ok(None)
                    }
                }
            }
        }

        pub(crate) fn probe(
            self,
            path: &Path,
            follow: bool,
        ) -> std::result::Result<Option<fs::Metadata>, String> {
            self.predicate(
                path,
                if follow {
                    fs::metadata(path)
                } else {
                    fs::symlink_metadata(path)
                },
            )
        }
    }

    pub(crate) fn acquire(root: &Path, home: &Path, semantics: Resolve) -> Result<File> {
        let directory = home.join(".cache/stratalint-lean-cache-guards");
        mkdir(&directory)?;
        let lake = resolve(&root.join(".lake"))?;
        // 3.12 checks the final name for ELOOP after non-strict resolution.
        // A cycle in an intermediate component can disappear through "..".
        if matches!(semantics, Resolve::Python312)
            && fs::metadata(&lake).is_err_and(|e| e.raw_os_error() == Some(libc::ELOOP))
        {
            return Err(format!(
                "RuntimeError: Symlink loop from {}",
                quoted(lake.as_os_str())
            )
            .into());
        }
        let path = directory.join(address(&lake)?);
        let mut lock = File::options()
            .read(true)
            .append(true)
            .create(true)
            .open(&path)
            .map_err(|e| file_error(path.as_os_str(), e))?;
        // Python opens a+b at EOF, with O_APPEND still effective after a seek.
        if let Err(e) = lock.seek(SeekFrom::End(0)) {
            if e.raw_os_error() == Some(libc::ESPIPE) {
                return Err("io.UnsupportedOperation: File or stream is not seekable.".into());
            }
            return Err(file_error(path.as_os_str(), e).into());
        }
        if let Err(error) = lock.try_lock() {
            let (kind, error) = match error {
                TryLockError::WouldBlock => (
                    "BlockingIOError",
                    io::Error::from(rustix::io::Errno::WOULDBLOCK),
                ),
                TryLockError::Error(e) => ("OSError", e),
            };
            let Some(code) = error.raw_os_error() else {
                return Err(error.into());
            };
            let message = error.to_string();
            let reason = message
                .strip_suffix(&format!(" (os error {code})"))
                .unwrap_or(&message);
            return Err(format!("{kind}: [Errno {code}] {reason}").into());
        }
        Ok(lock)
    }

    mod tests {
        use super::*;
        use std::ffi::OsStr;
        use std::io::{Read, Write};
        use std::os::unix::fs::{DirBuilderExt, symlink};

        struct Fixture(PathBuf);

        impl Fixture {
            fn new() -> Self {
                let path = std::env::temp_dir().join(uuid::Uuid::new_v4().to_string());
                fs::DirBuilder::new().mode(0o700).create(&path).unwrap();
                Self(path.canonicalize().unwrap())
            }

            fn home(&self) -> PathBuf {
                self.0.join("private home")
            }

            fn guard(&self, expected: &Path) -> PathBuf {
                let digest = Sha256::digest(expected.to_str().unwrap().as_bytes());
                self.home()
                    .join(".cache/stratalint-lean-cache-guards")
                    .join(format!("{digest:x}.lock"))
            }
        }

        impl Drop for Fixture {
            fn drop(&mut self) {
                fs::remove_dir_all(&self.0).unwrap();
            }
        }

        fn busy() -> String {
            format!(
                "BlockingIOError: [Errno {}] Resource temporarily unavailable",
                libc::EWOULDBLOCK
            )
        }

        #[test]
        fn either_holder_blocks_the_writer_and_drop_releases_it() -> Result<()> {
            use rustix::fs::{FlockOperation::*, flock};

            let _process = crate::TEST_PROCESS.read().unwrap();
            let f = Fixture::new();
            let lake = f.0.join(".lake");
            let path = f.guard(&lake);
            let acquire_here = || acquire(&f.0, &f.home(), Resolve::Python314);
            let writer = acquire_here()?;
            assert!(!lake.exists());
            let peer = File::options().read(true).write(true).open(&path)?;
            assert_eq!(
                flock(&peer, NonBlockingLockShared),
                Err(rustix::io::Errno::WOULDBLOCK)
            );
            drop(writer);
            flock(&peer, NonBlockingLockShared)?;
            assert_eq!(acquire_here().unwrap_err().to_string(), busy());
            flock(&peer, Unlock)?;
            flock(&peer, NonBlockingLockExclusive)?;
            assert_eq!(acquire_here().unwrap_err().to_string(), busy());
            drop(peer);
            drop(acquire_here()?);
            assert_eq!(fs::metadata(path)?.len(), 0);
            Ok(())
        }

        #[test]
        fn linked_and_missing_lakes_use_the_resolved_address_only() -> Result<()> {
            let _process = crate::TEST_PROCESS.read().unwrap();
            let f = Fixture::new();
            let physical = f.0.join("actual");
            let alias = f.0.join("alias");
            let target = physical.join("missing").join("库");
            fs::create_dir_all(physical.join("nested"))?;
            symlink(physical.join("nested"), &alias)?;
            symlink("alias/../missing/库", f.0.join(".lake"))?;
            let old = f.guard(&f.0.join(".lake"));
            let guard = f.guard(&target);
            let writer = acquire(&f.0, &f.home(), Resolve::Python314)?;
            assert!(guard.is_file());
            assert!(!old.exists() && !target.exists());
            fs::create_dir_all(&target)?;
            assert_eq!(
                acquire(&f.0, &f.home(), Resolve::Python314)
                    .unwrap_err()
                    .to_string(),
                busy()
            );
            drop(writer);
            drop(acquire(&f.0, &f.home(), Resolve::Python314)?);
            assert_eq!(fs::read_dir(guard.parent().unwrap())?.count(), 1);
            let lexical = File::create_new(old)?;
            lexical.try_lock()?;
            drop(acquire(&f.0, &f.home(), Resolve::Python314)?);
            Ok(())
        }

        #[test]
        fn append_update_follows_the_lock_link_and_preserves_existing_bytes() -> Result<()> {
            let _process = crate::TEST_PROCESS.read().unwrap();
            let f = Fixture::new();
            let path = f.guard(&f.0.join(".lake"));
            fs::create_dir_all(path.parent().unwrap())?;
            let data = f.0.join("existing");
            fs::write(&data, b"abc")?;
            symlink(&data, &path)?;
            let mut lock = acquire(&f.0, &f.home(), Resolve::Python314)?;
            assert_eq!(lock.stream_position()?, 3);
            lock.rewind()?;
            let mut bytes = [0; 3];
            lock.read_exact(&mut bytes)?;
            assert_eq!(&bytes, b"abc");
            lock.rewind()?;
            lock.write_all(b"d")?;
            drop(lock);
            assert!(path.is_symlink());
            assert_eq!(fs::read(data)?, b"abcd");
            Ok(())
        }

        #[test]
        fn directory_precedes_encoding_and_open_errors_recover() -> Result<()> {
            let _process = crate::TEST_PROCESS.read().unwrap();
            let f = Fixture::new();
            let home = f.home();
            let lake = f.0.join(".lake");
            let path = f.guard(&lake);
            let dir = path.parent().unwrap();
            fs::create_dir_all(dir.parent().unwrap())?;
            fs::write(dir, "keep")?;
            symlink(OsStr::from_bytes(b"\xc3\xa9\xff"), &lake)?;
            let error = || {
                acquire(&f.0, &home, Resolve::Python314)
                    .unwrap_err()
                    .to_string()
            };
            assert_eq!(
                error(),
                file_error(dir.as_os_str(), rustix::io::Errno::EXIST.into())
            );
            assert_eq!(fs::read(dir)?, b"keep");
            fs::remove_file(dir)?;
            let pos = f.0.to_str().unwrap().chars().count() + 2;
            assert_eq!(
                error(),
                format!(
                    "UnicodeEncodeError: 'utf-8' codec can't encode character '\\udcff' in position {pos}: surrogates not allowed"
                )
            );
            assert_eq!(fs::read_dir(dir)?.count(), 0);
            fs::remove_file(&lake)?;
            symlink(OsStr::from_bytes(b"\xc3\xa9\xff\xfe"), &lake)?;
            assert_eq!(
                error(),
                format!(
                    "UnicodeEncodeError: 'utf-8' codec can't encode characters in position {pos}-{}: surrogates not allowed",
                    pos + 1
                )
            );
            fs::remove_file(&lake)?;
            fs::create_dir(&path)?;
            assert_eq!(
                error(),
                file_error(path.as_os_str(), rustix::io::Errno::ISDIR.into())
            );
            fs::remove_dir(&path)?;
            drop(acquire(&f.0, &home, Resolve::Python314)?);
            assert!(path.is_file());
            Ok(())
        }
    }
}
