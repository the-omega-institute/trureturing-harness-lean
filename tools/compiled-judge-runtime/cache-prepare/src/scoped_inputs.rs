//! The sparse planner compares the complete table before selecting report
//! roots. Scope and utility files produced later by discovery do not apply.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed == (local && plan && same_root && same_exe),
))]
pub(crate) fn request(local: bool, plan: bool, same_root: bool, same_exe: bool) -> bool {
    local && plan && same_root && same_exe
}

#[cfg_attr(verus_keep_ghost, verus_spec(same => ensures
    same == (dev == expected_dev && inode == expected_inode),
))]
fn same_guard(dev: u64, inode: u64, expected_dev: u64, expected_inode: u64) -> bool {
    dev == expected_dev && inode == expected_inode
}

// Contention alone cannot identify the writer. An independently opened
// descriptor of the same file must still conflict with the admitted flock.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn inherited(
    path: &std::path::Path,
    descriptor: &std::ffi::OsStr,
) -> crate::workspace::native::Result<std::fs::File> {
    use std::{
        fs, io,
        os::{fd::FromRawFd, unix::fs::MetadataExt},
    };
    let fd = descriptor
        .to_str()
        .and_then(|s| s.parse::<i32>().ok())
        .filter(|fd| *fd > 2)
        .ok_or("expected a writer descriptor")?;
    // SAFETY: fcntl validates the untrusted number and returns a new descriptor
    // owned by this call. Never take ownership of the supplied number.
    let copy = unsafe { libc::fcntl(fd, libc::F_DUPFD_CLOEXEC, 3) };
    if copy < 0 {
        return Err(io::Error::last_os_error().into());
    }
    // SAFETY: only this File owns the successful duplicate.
    let writer = unsafe { fs::File::from_raw_fd(copy) };
    let actual = writer.metadata()?;
    let expected = fs::symlink_metadata(path)?;
    if !expected.is_file()
        || !same_guard(actual.dev(), actual.ino(), expected.dev(), expected.ino())
    {
        return Err("wrong scoped writer descriptor".into());
    }
    writer.try_lock()?;
    // SAFETY: do not pass the callback's inherited writer to Git.
    if unsafe { libc::fcntl(fd, libc::F_SETFD, libc::FD_CLOEXEC) } == -1 {
        return Err(io::Error::last_os_error().into());
    }
    Ok(writer)
}

#[cfg(test)]
#[test]
fn unrelated_process_cannot_borrow_a_busy_guard() {
    use std::{ffi::OsStr, fs::File, os::fd::AsRawFd};
    let owner = tempfile::NamedTempFile::new().unwrap();
    let path = owner.path();
    let other = File::open(path).unwrap();
    let separate = tempfile::tempfile().unwrap();
    owner.as_file().try_lock().unwrap();
    let verify = |file: &File| inherited(path, OsStr::new(&file.as_raw_fd().to_string()));
    assert!(verify(&other).is_err());
    assert!(verify(&separate).is_err());
    assert!(inherited(path, OsStr::new("1")).is_err());
    drop(verify(owner.as_file()).unwrap());
    assert!(other.try_lock().is_err());
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn run(
    root: &std::path::Path,
    profile: crate::cache_profile::Profile,
    producer: Option<&std::ffi::OsStr>,
) -> crate::workspace::native::Result<()> {
    use crate::{
        inspector_prepare::{
            producer_path,
            runtime::{check_producer, publish},
        },
        workspace::native::Result,
    };
    use std::{env, path::Path};

    fn phase<T>(name: &str, work: impl FnOnce() -> Result<T>) -> Result<T> {
        let log = env::var_os("STRATALINT_INSPECTOR_PHASES");
        crate::regenerate::phase(name, log.as_deref(), None);
        let result = if crate::interrupt::signal_exit().is_some() {
            Err("interrupted Inspector preparation".into())
        } else {
            work()
        };
        crate::regenerate::phase(name, log.as_deref(), Some(result.is_ok()));
        result
    }

    phase("native-prepare", || {
        phase("native-inputs", || {
            let inputs = phase("native-input-selection", || {
                Ok(crate::ordinary::selection(root, profile)?)
            })?;
            let file = producer
                .map(Path::new)
                .filter(|p| producer_path(p.is_absolute(), p.is_file()))
                .ok_or("candidate Lean producer must be an existing absolute path")?;
            let snapshot = phase("native-utility-input", || {
                check_producer(file)?;
                crate::utility_inputs::runtime::read(crate::utility_snapshot::runtime::capture(
                    false,
                )?)
            })?;
            phase("native-input-files", || {
                publish(inputs.modules, inputs.config, &snapshot, || {
                    crate::interrupt::signal_exit().is_some()
                })
            })
        })
    })
}

#[cfg(test)]
#[test]
fn only_the_selected_local_reader_can_write_inputs() {
    for bits in 0..16 {
        assert_eq!(
            request(bits & 1 != 0, bits & 2 != 0, bits & 4 != 0, bits & 8 != 0),
            bits == 15
        );
    }
}
