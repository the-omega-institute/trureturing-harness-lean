#![cfg(not(verus_keep_ghost))]

use crate::policy::{admits, owns, Identity};
use std::ffi::{CStr, CString, OsStr, OsString};
use std::fs::{self, Metadata, OpenOptions};
use std::io::{self, Read};
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
use std::path::{Path, PathBuf};
use std::process::{self, Command};

pub fn root(configured: Option<OsString>) -> PathBuf {
    if let Some(path) = configured {
        return path.into();
    }
    let temp = if Path::new("/private/tmp").is_dir() {
        "/private/tmp"
    } else {
        "/tmp"
    };
    Path::new(temp).join(format!("stratalint-report-supervisor-{}", unsafe {
        libc::getuid()
    }))
}

fn process_start(pid: libc::pid_t) -> Option<String> {
    let output = Command::new("ps")
        .env("LC_ALL", "C")
        .args(["-o", "lstart=", "-p", &pid.to_string()])
        .output()
        .ok()?;
    if !output.status.success() {
        return None;
    }
    let output = std::str::from_utf8(&output.stdout).ok()?;
    let start = output
        .lines()
        .next()?
        .split_ascii_whitespace()
        .collect::<Vec<_>>()
        .join(" ");
    (!start.is_empty()).then_some(start)
}

fn live_holder(record: &[u8], observe: impl FnOnce(libc::pid_t) -> Option<String>) -> bool {
    let Some(line) = record
        .strip_suffix(b"\n")
        .and_then(|line| std::str::from_utf8(line).ok())
    else {
        return false;
    };
    let (pid, start) = line
        .split_once('|')
        .map_or((line, None), |(p, s)| (p, Some(s)));
    let Some(pid) = pid
        .parse::<libc::pid_t>()
        .ok()
        .filter(|n| *n > 0 && n.to_string() == pid)
    else {
        return false;
    };
    match (start, observe(pid)) {
        (Some(expected), Some(observed)) => expected == observed,
        (None, Some(_)) => true,
        _ => false,
    }
}

fn observe_holder(pid: libc::pid_t) -> Option<String> {
    // The legacy protocol requires both visibility to kill -0 and ps.
    (unsafe { libc::kill(pid, 0) } == 0)
        .then(|| process_start(pid))
        .flatten()
}

fn identity(metadata: &Metadata) -> Identity {
    Identity {
        device: metadata.dev(),
        inode: metadata.ino(),
    }
}

fn read_owner(path: &Path) -> io::Result<Vec<u8>> {
    let file = OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
        .open(path.join("owner"))?;
    if !file.metadata()?.is_file() {
        return Err(io::Error::other("owner record is not a regular file"));
    }
    let mut record = Vec::new();
    file.take(4097).read_to_end(&mut record)?;
    if record.len() > 4096 {
        return Err(io::Error::other("owner record is too long"));
    }
    Ok(record)
}

fn directory(path: &Path) -> io::Result<Identity> {
    let metadata = fs::symlink_metadata(path)?;
    if !metadata.is_dir() {
        return Err(io::Error::other("expected a slot directory"));
    }
    Ok(identity(&metadata))
}

fn rename_exclusive(from: &Path, to: &Path) -> io::Result<()> {
    let from = CString::new(from.as_os_str().as_bytes())?;
    let to = CString::new(to.as_os_str().as_bytes())?;
    // Both platforms atomically reject an occupied destination, even an empty
    // directory installed by mkdir before the legacy owner write.
    #[cfg(target_os = "linux")]
    let result = unsafe {
        libc::syscall(
            libc::SYS_renameat2,
            libc::AT_FDCWD,
            from.as_ptr(),
            libc::AT_FDCWD,
            to.as_ptr(),
            libc::RENAME_NOREPLACE,
        ) as libc::c_int
    };
    #[cfg(target_os = "macos")]
    let result = unsafe { libc::renamex_np(from.as_ptr(), to.as_ptr(), libc::RENAME_EXCL) };
    if result == 0 {
        Ok(())
    } else {
        Err(io::Error::last_os_error())
    }
}

struct Stage(PathBuf);

impl Stage {
    fn create(pool: &Path) -> io::Result<Self> {
        let mut template = CString::new(pool.join(".lean-slot.XXXXXXXX").as_os_str().as_bytes())?
            .into_bytes_with_nul();
        if unsafe { libc::mkdtemp(template.as_mut_ptr().cast()) }.is_null() {
            return Err(io::Error::last_os_error());
        }
        let path = CStr::from_bytes_until_nul(&template).expect("mkdtemp retains the terminator");
        Ok(Self(PathBuf::from(OsStr::from_bytes(path.to_bytes()))))
    }

    fn publish(&self, name: &str, path: PathBuf, record: &[u8]) -> io::Result<Published> {
        let source = self.0.join(name);
        fs::create_dir(&source)?;
        fs::write(source.join("owner"), record)?;
        let created = directory(&source)?;
        rename_exclusive(&source, &path)?;
        Ok(Published {
            source,
            path,
            created,
            record: record.to_vec(),
        })
    }
}

impl Drop for Stage {
    fn drop(&mut self) {
        // Only paths inside this invocation's private staging directory.
        let _ = fs::remove_dir_all(&self.0);
    }
}

struct Published {
    source: PathBuf,
    path: PathBuf,
    created: Identity,
    record: Vec<u8>,
}

impl Published {
    fn confirmed(&self) -> bool {
        let Ok(observed) = directory(&self.path) else {
            return false;
        };
        let record_matches = read_owner(&self.path).is_ok_and(|record| record == self.record);
        owns(self.created, observed, record_matches)
            && directory(&self.path).is_ok_and(|observed| owns(self.created, observed, true))
    }

    fn release(self) -> io::Result<()> {
        if !self.confirmed() {
            return Err(io::Error::other(format!(
                "ownership changed at {}",
                self.path.display()
            )));
        }
        // Keep the owner record visible until the complete directory leaves
        // the pool. The recorded process remains alive through this operation.
        rename_exclusive(&self.path, &self.source)?;
        fs::remove_dir_all(self.source)
    }
}

pub struct Lease {
    slot: Published,
    _stage: Stage,
}

impl Lease {
    pub fn release(self) -> io::Result<()> {
        self.slot.release()
    }
}

pub fn acquire(root: &Path, capacity: usize) -> io::Result<Option<Lease>> {
    let pid = process::id() as libc::pid_t;
    let Some(start) = process_start(pid) else {
        return Ok(None);
    };
    claim(
        root,
        capacity,
        format!("{pid}|{start}\n").as_bytes(),
        observe_holder,
    )
}

fn claim(
    root: &Path,
    capacity: usize,
    record: &[u8],
    observe: impl Fn(libc::pid_t) -> Option<String>,
) -> io::Result<Option<Lease>> {
    let pool = root.join("slots");
    // The shell retains its public error messages when the pool is unusable.
    if fs::create_dir_all(&pool).is_err() {
        return Ok(None);
    }
    let Ok(stage) = Stage::create(&pool) else {
        return Ok(None);
    };
    for index in 1..=capacity {
        let path = pool.join(format!("slot-{index}.lock"));
        let guard_path = pool.join(format!("slot-{index}.lock.reclaim-guard"));
        let Ok(guard) = stage.publish("guard", guard_path, record) else {
            return Ok(None);
        };
        let result = stage.publish("slot", path.clone(), record);
        match result {
            Ok(slot) => {
                if !admits(true, guard.confirmed(), slot.confirmed()) {
                    // An ownership mismatch is exceptional. No worker starts.
                    if slot.confirmed() {
                        slot.release()?;
                    }
                    if guard.confirmed() {
                        guard.release()?;
                    }
                    return Err(io::Error::other(
                        "ownership changed while publishing a Lean slot",
                    ));
                }
                if let Err(error) = guard.release() {
                    slot.release()?;
                    return Err(error);
                }
                return Ok(Some(Lease {
                    slot,
                    _stage: stage,
                }));
            }
            Err(error) => {
                let ordinary_holder = error.kind() == io::ErrorKind::AlreadyExists
                    && directory(&path).is_ok()
                    && read_owner(&path).is_ok_and(|record| live_holder(&record, &observe));
                guard.release()?;
                if !ordinary_holder {
                    return Ok(None);
                }
                fs::remove_dir_all(stage.0.join("slot"))?;
            }
        }
    }
    Ok(None)
}

#[cfg(test)]
mod tests {
    use super::*;

    const OWNER: &[u8] = b"123|Sun Jan 1 00:00:00 2026\n";

    fn fixture() -> Stage {
        Stage::create(&std::env::temp_dir()).unwrap()
    }

    fn observation(pid: libc::pid_t) -> Option<String> {
        (pid == 123).then(|| "Sun Jan 1 00:00:00 2026".into())
    }

    #[test]
    fn legacy_pid_and_start_observations() {
        assert!(live_holder(OWNER, observation));
        assert!(live_holder(b"123\n", observation));
        for record in [
            &b"0\n"[..],
            b"00123\n",
            b"123",
            b"124\n",
            b"123|reused\n",
            b"123|\n",
            b"123|Sun Jan 1 00:00:00 2026\nsecond line\n",
        ] {
            assert!(!live_holder(record, observation), "{record:?}");
        }
    }

    #[test]
    fn live_holders_are_skipped_and_saturation_defers() {
        let root = fixture();
        let first = claim(&root.0, 2, OWNER, observation).unwrap().unwrap();
        let second = claim(&root.0, 2, OWNER, observation).unwrap().unwrap();
        assert!(first.slot.path.ends_with("slot-1.lock"));
        assert!(second.slot.path.ends_with("slot-2.lock"));
        assert!(claim(&root.0, 2, OWNER, observation).unwrap().is_none());
        assert_eq!(read_owner(&first.slot.path).unwrap(), OWNER);
        first.release().unwrap();
        second.release().unwrap();
        assert_eq!(fs::read_dir(root.0.join("slots")).unwrap().count(), 0);
    }

    #[test]
    fn uncertain_owners_and_guards_remain_for_legacy() {
        for (name, record) in [
            ("slot-1.lock", None),
            ("slot-1.lock", Some(&b"bogus\n"[..])),
            ("slot-1.lock", Some(&b"124\n"[..])),
            ("slot-1.lock", Some(&b"123|reused\n"[..])),
            ("slot-1.lock.reclaim-guard", None),
            ("slot-1.lock.reclaim-guard", Some(OWNER)),
        ] {
            let root = fixture();
            let pool = root.0.join("slots");
            let existing = pool.join(name);
            fs::create_dir_all(&existing).unwrap();
            let before = directory(&existing).unwrap();
            if let Some(record) = record {
                fs::write(existing.join("owner"), record).unwrap();
            }
            assert!(claim(&root.0, 2, OWNER, observation).unwrap().is_none());
            assert!(owns(before, directory(&existing).unwrap(), true));
            assert_eq!(read_owner(&existing).ok().as_deref(), record);
            assert_eq!(fs::read_dir(pool).unwrap().count(), 1);
        }
    }

    #[test]
    fn release_checks_directory_and_record() {
        let root = fixture();
        let lease = claim(&root.0, 1, OWNER, observation).unwrap().unwrap();
        let slot = lease.slot.path.clone();
        fs::rename(&slot, root.0.join("recorded-slot")).unwrap();
        fs::create_dir(&slot).unwrap();
        fs::write(slot.join("owner"), OWNER).unwrap();
        assert!(lease.release().is_err());
        assert_eq!(read_owner(&slot).unwrap(), OWNER);

        let root = fixture();
        let lease = claim(&root.0, 1, OWNER, observation).unwrap().unwrap();
        let slot = lease.slot.path.clone();
        let replacement = b"124|replacement\n";
        fs::write(slot.join("owner"), replacement).unwrap();
        assert!(lease.release().is_err());
        assert_eq!(read_owner(&slot).unwrap(), replacement);
    }

    #[test]
    fn concurrent_publication_never_replaces_an_existing_slot() {
        let root = fixture();
        let start = std::sync::Barrier::new(2);
        std::thread::scope(|scope| {
            let attempt = || {
                start.wait();
                claim(&root.0, 1, OWNER, observation).unwrap()
            };
            let first = scope.spawn(attempt);
            let second = scope.spawn(attempt);
            let first = first.join().unwrap();
            let second = second.join().unwrap();
            assert!(first.is_some() ^ second.is_some());
            first.or(second).unwrap().release().unwrap();
        });
    }
}
