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

// Pass the writer number over a private, one-use socket. A competing
// invocation must not be able to name a separate fd at the instant the
// real owner releases its lock. Keep the sending end in the outer reader
// until the timed group is drained.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn attach(
    cmd: &mut std::process::Command,
    writer: &std::fs::File,
) -> std::io::Result<std::os::unix::net::UnixStream> {
    use std::{
        io::Write,
        os::{
            fd::{AsRawFd, OwnedFd},
            unix::net::UnixStream,
        },
    };
    let (mut owner, receiver) = UnixStream::pair()?;
    owner.write_all(&writer.as_raw_fd().to_ne_bytes())?;
    cmd.stdin(OwnedFd::from(receiver));
    crate::workspace::native::inherit_guard(cmd, writer);
    Ok(owner)
}

#[cfg(not(verus_keep_ghost))]
fn read_number(
    mut read: impl FnMut(&mut [u8]) -> std::io::Result<usize>,
) -> std::io::Result<Option<i32>> {
    use std::io::{Error, ErrorKind};
    let mut bytes = [0u8; 4];
    let mut filled = 0;
    while filled < bytes.len() {
        match read(&mut bytes[filled..]) {
            Ok(0) => return Err(Error::other("missing live scoped writer")),
            Ok(n) => filled += n,
            Err(e) if e.kind() == ErrorKind::Interrupted => continue,
            // The offer is fully queued before spawn. Only a completely
            // empty, still connected socket is valid after reading it.
            Err(e) if e.kind() == ErrorKind::WouldBlock && filled == 0 => return Ok(None),
            Err(e) => return Err(e),
        }
    }
    Ok(Some(i32::from_ne_bytes(bytes)))
}

#[cfg(not(verus_keep_ghost))]
fn receive(socket: &impl std::os::fd::AsRawFd) -> std::io::Result<Option<i32>> {
    read_number(|bytes| {
        // SAFETY: the supplied writable slice bounds recv even for a short
        // read. An unrelated standard input must never block a direct call.
        let n = unsafe {
            libc::recv(
                socket.as_raw_fd(),
                bytes.as_mut_ptr().cast(),
                bytes.len(),
                libc::MSG_DONTWAIT,
            )
        };
        usize::try_from(n).map_err(|_| std::io::Error::last_os_error())
    })
}

#[cfg(test)]
#[test]
fn short_reads_resume_and_truncated_offers_are_refused() {
    use std::io::{ErrorKind, Read};
    let data = 123456i32.to_ne_bytes();
    let mut bytes = &data[..];
    let mut interrupted = true;
    let result = read_number(|dst| {
        if std::mem::take(&mut interrupted) {
            return Err(ErrorKind::Interrupted.into());
        }
        bytes.read(&mut dst[..1])
    });
    assert_eq!(result.unwrap(), Some(123456));
    for end in 1..4 {
        let mut partial = &data[..end];
        assert!(read_number(|dst| partial.read(dst)).is_err());
        let mut partial = &data[..end];
        assert!(read_number(|dst| if partial.is_empty() {
            Err(ErrorKind::WouldBlock.into())
        } else {
            partial.read(dst)
        })
        .is_err());
    }
}

// Contention alone cannot identify the writer. An independently opened
// descriptor of the same file must still conflict with the admitted flock.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn inherited(
    path: &std::path::Path,
    socket: &impl std::os::fd::AsRawFd,
) -> crate::workspace::native::Result<std::fs::File> {
    use std::{
        fs, io,
        os::{fd::FromRawFd, unix::fs::MetadataExt},
    };
    let fd = receive(socket)?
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
    if receive(socket)?.is_some() {
        return Err("unexpected second writer descriptor".into());
    }
    // Keep the private channel away from utility children.
    // SAFETY: mark the supplied descriptor close-on-exec without closing it.
    if unsafe { libc::fcntl(socket.as_raw_fd(), libc::F_SETFD, libc::FD_CLOEXEC) } == -1 {
        return Err(io::Error::last_os_error().into());
    }
    // SAFETY: do not pass the callback's inherited writer to Git.
    if unsafe { libc::fcntl(fd, libc::F_SETFD, libc::FD_CLOEXEC) } == -1 {
        return Err(io::Error::last_os_error().into());
    }
    Ok(writer)
}

#[cfg(test)]
#[test]
fn unrelated_process_cannot_borrow_a_busy_guard() {
    use std::{
        fs::File,
        io::Write,
        os::{fd::AsRawFd, unix::net::UnixStream},
    };
    let owner = tempfile::NamedTempFile::new().unwrap();
    let path = owner.path();
    let other = File::open(path).unwrap();
    let separate = tempfile::tempfile().unwrap();
    owner.as_file().try_lock().unwrap();
    let verify = |file: &File| {
        let (mut offer, peer) = UnixStream::pair().unwrap();
        offer.write_all(&file.as_raw_fd().to_ne_bytes()).unwrap();
        inherited(path, &peer)
    };
    assert!(verify(&other).is_err());
    assert!(verify(&separate).is_err());
    assert!(inherited(path, &other).is_err());
    drop(verify(owner.as_file()).unwrap());
    assert!(other.try_lock().is_err());
    // Owner exits between the initial lock probe and reopening the guard.
    let (mut offer, peer) = UnixStream::pair().unwrap();
    offer.write_all(&other.as_raw_fd().to_ne_bytes()).unwrap();
    owner.as_file().unlock().unwrap();
    drop(offer);
    assert!(inherited(path, &peer).is_err());
    drop(other);
    owner.as_file().try_lock().unwrap();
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
