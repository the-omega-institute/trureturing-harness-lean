//! Shared supervisor slots. The pinned launcher may already hold a slot,
//! in which case the supervisor never calls this module.
#![cfg(not(verus_keep_ghost))]

use crate::policy::{owns_slot, reclaimable};
use rustix::fs::{open, openat, renameat_with, Mode, OFlags, RenameFlags, CWD};
use rustix::io::Errno;
use rustix::process::{getpid, test_kill_process, Pid};
use std::fs::{self, File};
use std::io::{self, Read, Write};
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

const GRACE: u64 = 5;
type Clock<'a> = dyn FnMut() -> io::Result<u64> + 'a;

trait Processes {
    fn alive(&self, pid: Pid) -> Option<bool>;
    fn ps(&self, pid: Pid, field: &str) -> Option<String>;
}

struct System;

impl Processes for System {
    fn alive(&self, pid: Pid) -> Option<bool> {
        match test_kill_process(pid) {
            Ok(()) => Some(true),
            Err(Errno::SRCH) => Some(false),
            Err(_) => None,
        }
    }

    fn ps(&self, pid: Pid, field: &str) -> Option<String> {
        let mut cmd = Command::new("ps");
        if field == "command=" {
            cmd.arg("-ww");
        }
        let result = cmd
            .env("LC_ALL", "C")
            .args(["-o", field, "-p", &pid.as_raw_nonzero().to_string()])
            .output()
            .ok()?;
        if !result.status.success() {
            return None;
        }
        let line = std::str::from_utf8(&result.stdout)
            .ok()?
            .lines()
            .next()?
            .split_ascii_whitespace()
            .collect::<Vec<_>>()
            .join(" ");
        (!line.is_empty()).then_some(line)
    }
}

fn owner(record: &[u8]) -> Option<(Pid, Option<&str>)> {
    let line = std::str::from_utf8(record).ok()?.split_once('\n')?.0.trim();
    let (number, start) = match line.split_once('|') {
        Some((number, start)) if !start.is_empty() => (number, Some(start)),
        Some(_) => return None,
        None => (line, None),
    };
    if number.starts_with('0') || !number.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    Some((Pid::from_raw(number.parse().ok()?)?, start))
}

// Pin the directory while comparing observations, so an inode number
// cannot be recycled between the liveness probe and retirement.
#[derive(Debug)]
struct Snapshot {
    dir: File,
    record: Vec<u8>,
    mtime: i64,
}

impl Snapshot {
    fn read(path: &Path) -> io::Result<Self> {
        let flags = OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::CLOEXEC;
        let dir = File::from(open(path, flags | OFlags::DIRECTORY, Mode::empty())?);
        let mtime = dir.metadata()?.mtime();
        let mut record = Vec::new();
        match openat(&dir, "owner", flags | OFlags::NONBLOCK, Mode::empty()) {
            Ok(fd) => {
                let file = File::from(fd);
                if !file.metadata()?.is_file() {
                    return Err(io::Error::other("irregular slot owner"));
                }
                file.take(4097).read_to_end(&mut record)?;
                if record.len() > 4096 {
                    return Err(io::Error::other("oversized slot owner"));
                }
            }
            Err(Errno::NOENT) => (),
            Err(e) => return Err(e.into()),
        }
        Ok(Self { dir, record, mtime })
    }

    fn matches(&self, path: &Path) -> io::Result<bool> {
        let other = Self::read(path)?;
        let a = self.dir.metadata()?;
        let b = other.dir.metadata()?;
        Ok(owns_slot(
            a.dev() == b.dev(),
            a.ino() == b.ino(),
            self.record == other.record,
        ))
    }

    fn stale(&self, processes: &impl Processes, now: &mut Clock<'_>) -> io::Result<bool> {
        let Some((pid, start)) = owner(&self.record) else {
            let seconds = now()?;
            let expired =
                u64::try_from(self.mtime).is_ok_and(|stamp| seconds.saturating_sub(stamp) >= GRACE);
            return Ok(reclaimable(false, false, false, expired));
        };
        let live = processes.alive(pid);
        let reused = live == Some(true)
            && start.is_some_and(|expected| {
                processes
                    .ps(pid, "lstart=")
                    .is_some_and(|actual| actual != expected)
            });
        Ok(reclaimable(true, live == Some(false), reused, false))
    }

    fn retire(&self, path: &Path, stage: &mut tempfile::TempDir) -> io::Result<()> {
        if !self.matches(path)? {
            return Err(io::Error::other("slot ownership changed"));
        }
        let retired = stage.path().join("retired");
        renameat_with(CWD, path, CWD, &retired, RenameFlags::NOREPLACE)?;
        self.finish_retirement(path, stage)
    }

    fn finish_retirement(&self, path: &Path, stage: &mut tempfile::TempDir) -> io::Result<()> {
        let retired = stage.path().join("retired");
        if !self.matches(&retired).unwrap_or(false) {
            // A legacy client can change the path without taking our
            // inode lock. Never delete the replacement or overwrite a peer.
            stage.disable_cleanup(true);
            if let Err(e) = renameat_with(CWD, &retired, CWD, path, RenameFlags::NOREPLACE) {
                return Err(io::Error::other(format!(
                    "cannot restore changed slot at {}: {e}; retained at {}",
                    path.display(),
                    retired.display()
                )));
            }
            stage.disable_cleanup(false);
            return Err(io::Error::other("slot ownership changed during retirement"));
        }
        fs::remove_dir_all(retired)
    }
}

#[derive(Debug)]
pub struct Lease {
    path: PathBuf,
    snapshot: Snapshot,
    stage: Option<tempfile::TempDir>,
}

impl Lease {
    fn confirmed(&self) -> io::Result<()> {
        if !self.snapshot.matches(&self.path)? {
            return Err(io::Error::other(
                "ownership changed while publishing a Lean slot",
            ));
        }
        Ok(())
    }

    fn release(&mut self) -> io::Result<()> {
        if let Some(mut stage) = self.stage.take() {
            self.snapshot.retire(&self.path, &mut stage)?;
        }
        Ok(())
    }
}

impl Drop for Lease {
    fn drop(&mut self) {
        if let Err(e) = self.release() {
            let _ = writeln!(
                io::stderr(),
                "report-supervisor: releasing {}: {e}",
                self.path.display()
            );
        }
    }
}

fn claim(
    pool: &Path,
    name: &str,
    record: &[u8],
    processes: &impl Processes,
    now: &mut Clock<'_>,
    guard: Option<&Lease>,
) -> io::Result<Option<Lease>> {
    let path = pool.join(name);
    let mut stage = tempfile::Builder::new()
        .prefix(".lean-slot.")
        .tempdir_in(pool)?;
    let pending = stage.path().join("pending");
    fs::create_dir(&pending)?;
    fs::write(pending.join("owner"), record)?;
    let snapshot = Snapshot::read(&pending)?;
    let publish = || -> io::Result<()> {
        if let Some(guard) = guard {
            guard.confirmed()?;
        }
        renameat_with(CWD, &pending, CWD, &path, RenameFlags::NOREPLACE)?;
        Ok(())
    };
    match publish() {
        Ok(()) => (),
        Err(e) if e.kind() == io::ErrorKind::AlreadyExists => {
            let Ok(old) = Snapshot::read(&path) else {
                return Ok(None);
            };
            // Two reclaimers can observe the same stale guard. Serialize
            // removal on its existing inode, without another lock name.
            if !old.stale(processes, now)?
                || old.dir.try_lock().is_err()
                || !old.matches(&path).unwrap_or(false)
            {
                return Ok(None);
            }
            // Probing another PID or consulting the supplied clock can
            // take time. Recheck the guard before moving the old slot.
            if let Some(guard) = guard {
                guard.confirmed()?;
            }
            old.retire(&path, &mut stage)?;
            match publish() {
                Ok(()) => (),
                Err(e) if e.kind() == io::ErrorKind::AlreadyExists => return Ok(None),
                Err(e) => return Err(e),
            }
        }
        Err(e) => return Err(e),
    }
    let lease = Lease {
        path,
        snapshot,
        stage: Some(stage),
    };
    lease.confirmed()?;
    Ok(Some(lease))
}

fn duration(seconds: u64) -> String {
    let (days, hours, minutes, secs) = (
        seconds / 86400,
        seconds / 3600 % 24,
        seconds / 60 % 60,
        seconds % 60,
    );
    if days > 0 {
        format!("{days}d{hours}h{minutes}m{secs}s")
    } else if hours > 0 {
        format!("{hours}h{minutes}m{secs}s")
    } else if minutes > 0 {
        format!("{minutes}m{secs}s")
    } else {
        format!("{secs}s")
    }
}

fn diagnostic(path: &Path, processes: &impl Processes, now: &mut Clock<'_>) -> String {
    let slot = path.file_name().unwrap_or_default().to_string_lossy();
    let seen = match Snapshot::read(path) {
        Err(e) if e.kind() == io::ErrorKind::NotFound => {
            return format!("{slot} was released before timeout diagnostics")
        }
        result => result.ok(),
    };
    let Some((seen, (pid, Some(expected)))) = seen
        .as_ref()
        .and_then(|s| owner(&s.record).map(|who| (s, who)))
    else {
        return format!("{slot} holder identity unavailable: owner record is missing or malformed");
    };
    let number = pid.as_raw_nonzero();
    let confirm = |phase: &str| -> Result<(), String> {
        let start = match processes.alive(pid) {
            Some(false) => return Err(format!("{slot} recorded holder exited {phase}")),
            Some(true) => processes.ps(pid, "lstart="),
            None => None,
        };
        let Some(actual) = start else {
            return Err(format!(
                "{slot} holder identity unavailable for recorded pid={number} {phase}"
            ));
        };
        if actual != expected {
            return Err(format!("{slot} recorded holder PID was reused {phase}; expected_since={expected} actual_since={actual}"));
        }
        Ok(())
    };
    if let Err(message) = confirm("before timeout diagnostics") {
        return message;
    }
    let command = processes.ps(pid, "command=");
    if let Err(message) = confirm("while timeout diagnostics were collected") {
        return message;
    }
    if !seen.matches(path).unwrap_or(false) {
        return format!("{slot} holder changed while timeout diagnostics were collected");
    }
    let Some(command) = command else {
        return format!("{slot} holder command unavailable for confirmed pid={number}");
    };
    let Some(elapsed) = now()
        .ok()
        .and_then(|t| t.checked_sub(seen.mtime.try_into().ok()?))
    else {
        return format!("{slot} hold duration unavailable: lock timestamp is invalid");
    };
    format!(
        "{slot} holder pid={number} since={expected} held_for={} command={command}",
        duration(elapsed)
    )
}

/// Acquire a shared slot, using the same guard and owner record as the
/// pinned launcher. The caller must retain the lease through worker cleanup.
pub fn acquire(
    pool: &Path,
    capacity: usize,
    timeout: u64,
    mut now: impl FnMut() -> io::Result<u64>,
    cancelled: impl Fn() -> bool,
) -> io::Result<Lease> {
    wait(pool, capacity, timeout, &mut now, cancelled, &System)
}

fn wait(
    pool: &Path,
    capacity: usize,
    timeout: u64,
    now: &mut Clock<'_>,
    cancelled: impl Fn() -> bool,
    processes: &impl Processes,
) -> io::Result<Lease> {
    let check = || -> io::Result<()> {
        if cancelled() {
            Err(io::ErrorKind::Interrupted.into())
        } else {
            Ok(())
        }
    };
    check()?;
    let deadline = now()?.saturating_add(timeout);
    let pid = getpid();
    let start = processes
        .ps(pid, "lstart=")
        .ok_or_else(|| io::Error::other("could not identify lock owner process"))?;
    let record = format!("{}|{start}\n", pid.as_raw_nonzero());
    loop {
        for index in 1..=capacity {
            check()?;
            let name = format!("slot-{index}.lock");
            let Some(mut guard) = claim(
                pool,
                &format!("{name}.reclaim-guard"),
                record.as_bytes(),
                processes,
                now,
                None,
            )?
            else {
                continue;
            };
            let candidate = claim(pool, &name, record.as_bytes(), processes, now, Some(&guard));
            if let Err(error) = guard.release() {
                // A failed claim may itself have preserved a raced
                // directory. Keep both recovery paths visible.
                if let Err(claim_error) = candidate {
                    return Err(io::Error::other(format!(
                        "{claim_error}; releasing guard: {error}"
                    )));
                }
                return Err(error);
            }
            if let Some(slot) = candidate? {
                slot.confirmed()?;
                check()?;
                return Ok(slot);
            }
        }
        check()?;
        if now()? >= deadline {
            let mut message = "timed out waiting for a Lean slot".to_owned();
            for index in 1..=capacity {
                check()?;
                let path = pool.join(format!("slot-{index}.lock"));
                message.push_str("\nreport-supervisor: ");
                message.push_str(&diagnostic(&path, processes, now));
            }
            return Err(io::Error::new(io::ErrorKind::TimedOut, message));
        }
        std::thread::sleep(Duration::from_millis(100));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::Barrier;

    const SLOT: &str = "slot-1.lock";
    const GUARD: &str = "slot-1.lock.reclaim-guard";
    const LIVE: &[u8] = b"42|start\n";

    // Keep synthetic failure PIDs outside the range of a real test runner.
    struct Mock;
    impl Processes for Mock {
        fn alive(&self, pid: Pid) -> Option<bool> {
            match pid.as_raw_nonzero().get() {
                2_000_000_041 => Some(false),
                2_000_000_043 => None,
                _ => Some(true),
            }
        }
        fn ps(&self, pid: Pid, field: &str) -> Option<String> {
            match field {
                "lstart=" if pid.as_raw_nonzero().get() == 2_000_000_044 => None,
                "lstart=" => Some("start".into()),
                "command=" => Some("lean worker".into()),
                _ => panic!("unexpected ps field"),
            }
        }
    }

    fn install(pool: &Path, name: &str, data: &[u8]) -> PathBuf {
        let path = pool.join(name);
        fs::create_dir(&path).unwrap();
        if !data.is_empty() {
            fs::write(path.join("owner"), data).unwrap();
        }
        path
    }

    fn once(pool: &Path, time: u64) -> io::Result<Lease> {
        wait(pool, 1, 0, &mut || Ok(time), || false, &Mock)
    }

    #[test]
    fn grace_applies_only_to_uninitialized_slots_and_guards() {
        for name in [SLOT, GUARD] {
            for record in [b"".as_slice(), b"unwritten\n", b"42|partial"] {
                let root = tempfile::tempdir().unwrap();
                let path = install(root.path(), name, record);
                let t = path.metadata().unwrap().mtime() as u64;
                assert_eq!(
                    once(root.path(), t + 4).unwrap_err().kind(),
                    io::ErrorKind::TimedOut
                );
                assert!(path.exists());
                let lease = once(root.path(), t + 5).unwrap();
                assert_eq!(
                    fs::read(lease.path.join("owner")).unwrap(),
                    format!("{}|start\n", std::process::id()).as_bytes()
                );
                assert!(!root.path().join(GUARD).exists());
                drop(lease);
                assert_eq!(fs::read_dir(root.path()).unwrap().count(), 0);
            }
        }
    }

    #[test]
    fn dead_and_reused_owners_recover_without_grace() {
        for record in [
            b"2000000041\n".as_slice(),
            b"2000000041|start\n",
            b"42|earlier\n",
        ] {
            let root = tempfile::tempdir().unwrap();
            for name in [SLOT, GUARD] {
                install(root.path(), name, record);
            }
            drop(once(root.path(), 0).unwrap());
            assert_eq!(fs::read_dir(root.path()).unwrap().count(), 0);
        }
    }

    #[test]
    fn unknown_and_live_holders_survive_and_other_slots_remain_available() {
        for record in [
            LIVE,
            b"42\n",
            b"2000000043|different\n",
            b"2000000044|unavailable\n",
        ] {
            let root = tempfile::tempdir().unwrap();
            let slot = install(root.path(), SLOT, record);
            let time = slot.metadata().unwrap().mtime() as u64 + 93784;
            let error = once(root.path(), time).unwrap_err();
            let msg = error.to_string();
            assert_eq!(error.kind(), io::ErrorKind::TimedOut);
            if record == LIVE {
                assert!(msg.contains("slot-1.lock holder pid=42 since=start held_for=1d2h3m4s command=lean worker"),"{msg}");
            } else {
                assert!(msg.contains("identity unavailable"), "{msg}");
                assert!(!msg.contains("command="));
            }
            let lease = wait(root.path(), 2, 0, &mut || Ok(time), || false, &Mock).unwrap();
            assert_eq!(lease.path, root.path().join("slot-2.lock"));
            drop(lease);
            assert_eq!(fs::read(slot.join("owner")).unwrap(), record);
        }
    }

    #[test]
    fn changed_directory_or_record_is_never_released() {
        for name in [GUARD, SLOT] {
            let root = tempfile::tempdir().unwrap();
            let mut lease = claim(root.path(), name, LIVE, &Mock, &mut || Ok(0), None)
                .unwrap()
                .unwrap();
            if name == GUARD {
                fs::rename(&lease.path, root.path().join("old")).unwrap();
                install(root.path(), name, LIVE);
            } else {
                fs::write(lease.path.join("owner"), b"99\n").unwrap();
            }
            assert!(lease.release().is_err());
            drop(lease);
            assert!(root.path().join(name).join("owner").is_file());
        }
    }

    #[test]
    fn raced_retirement_preserves_both_replacements() {
        for occupied in [false, true] {
            let root = tempfile::tempdir().unwrap();
            let path = install(root.path(), SLOT, LIVE);
            let old = Snapshot::read(&path).unwrap();
            let mut stage = tempfile::tempdir_in(root.path()).unwrap();
            let retired = install(stage.path(), "retired", b"121\n");
            fs::rename(&path, root.path().join("old")).unwrap();
            if occupied {
                install(root.path(), SLOT, b"122\n");
            }
            let error = old.finish_retirement(&path, &mut stage).unwrap_err();
            drop(stage);
            if occupied {
                assert!(error.to_string().contains("retained at"));
                assert_eq!(fs::read(retired.join("owner")).unwrap(), b"121\n");
                assert_eq!(fs::read(path.join("owner")).unwrap(), b"122\n");
            } else {
                assert_eq!(fs::read(path.join("owner")).unwrap(), b"121\n");
            }
        }
    }

    #[test]
    fn changing_guard_during_claim_prevents_worker_admission() {
        let root = tempfile::tempdir().unwrap();
        let stale = install(root.path(), SLOT, b"");
        let guard = root.path().join(GUARD).join("owner");
        let at = stale.metadata().unwrap().mtime() as u64 + GRACE;
        let mut clock = || {
            if guard.exists() {
                fs::write(&guard, LIVE)?;
            }
            Ok(at)
        };
        let err = wait(root.path(), 1, 0, &mut clock, || false, &Mock).unwrap_err();
        assert!(err.to_string().contains("ownership changed"));
        assert!(stale.is_dir());
        assert!(!stale.join("owner").exists());
        assert_eq!(fs::read(guard).unwrap(), LIVE);
    }

    #[test]
    fn changed_owner_during_diagnostics_suppresses_command() {
        struct Change(PathBuf);
        impl Processes for Change {
            fn alive(&self, _: Pid) -> Option<bool> {
                Some(true)
            }
            fn ps(&self, pid: Pid, field: &str) -> Option<String> {
                if field == "command=" {
                    fs::write(&self.0, b"77|new\n").unwrap();
                }
                Mock.ps(pid, field)
            }
        }
        let root = tempfile::tempdir().unwrap();
        let path = install(root.path(), SLOT, LIVE);
        let msg = diagnostic(&path, &Change(path.join("owner")), &mut || Ok(u64::MAX));
        assert_eq!(
            msg,
            "slot-1.lock holder changed while timeout diagnostics were collected"
        );
    }

    #[test]
    fn occupied_guard_is_not_bypassed_and_released_slot_is_retried() {
        let root = tempfile::tempdir().unwrap();
        let guard = install(root.path(), GUARD, LIVE);
        let err = once(root.path(), 0).unwrap_err();
        assert_eq!(err.kind(), io::ErrorKind::TimedOut);
        assert_eq!(fs::read(guard.join("owner")).unwrap(), LIVE);
        assert!(!root.path().join(SLOT).exists());
        fs::remove_dir_all(guard).unwrap();
        let first = once(root.path(), 0).unwrap();
        let mut held = Some(first);
        let mut tick = 0;
        let mut clock = || {
            tick += 1;
            if tick == 2 {
                drop(held.take());
            }
            Ok(tick)
        };
        let second = wait(root.path(), 1, 2, &mut clock, || false, &Mock).unwrap();
        assert!(held.is_none());
        drop(second);
        assert_eq!(fs::read_dir(root.path()).unwrap().count(), 0);
    }

    #[test]
    fn concurrent_claims_share_one_slot() {
        let root = tempfile::tempdir().unwrap();
        let gate = Barrier::new(2);
        std::thread::scope(|scope| {
            let attempt = || {
                gate.wait();
                once(root.path(), 0)
            };
            let first = scope.spawn(attempt);
            let second = scope.spawn(attempt);
            let a = first.join().unwrap();
            let b = second.join().unwrap();
            assert_ne!(a.is_ok(), b.is_ok());
            assert_eq!(a.and(b).unwrap_err().kind(), io::ErrorKind::TimedOut);
        });
        assert_eq!(fs::read_dir(root.path()).unwrap().count(), 0);
    }

    #[test]
    fn cancellation_after_publication_releases_lease() {
        let root = tempfile::tempdir().unwrap();
        let stop = || root.path().join(SLOT).exists();
        let result = wait(root.path(), 1, 1, &mut || Ok(0), stop, &Mock);
        assert_eq!(result.unwrap_err().kind(), io::ErrorKind::Interrupted);
        assert_eq!(fs::read_dir(root.path()).unwrap().count(), 0);
    }
}
