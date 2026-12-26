#![cfg(not(verus_keep_ghost))]

//! Observe the worker while the caller holds its group leader unreaped.
//! A remembered PID is never sufficient authority to signal a process.

use std::collections::BTreeMap;
use std::fs;
use std::io;
use std::os::fd::RawFd;
use std::os::unix::fs::MetadataExt;
use std::path::Path;
use std::time::{Duration, Instant};

const STAGE: &str = "report-supervisor-lean-producer";
type Pid = libc::pid_t;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Process {
    pid: Pid,
    birth: u64,
    parent: Pid,
    group: Pid,
    zombie: bool,
    #[cfg(target_os = "linux")]
    pages: u64,
}

#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
struct Usage {
    fds: u64,
    rss_kb: u64,
}

struct Evidence {
    marker: Option<(u64, u64)>,
    pipes: Vec<u64>,
}

impl Evidence {
    fn inherited(&self, pid: Pid) -> bool {
        self.marker.is_some_and(|id| os::marker(pid) == Some(id))
            || (!self.pipes.is_empty()
                && [1, 2]
                    .into_iter()
                    .any(|fd| os::writer(pid, fd).is_some_and(|id| self.pipes.contains(&id))))
    }
}

pub struct Observation {
    leader: Pid,
    evidence: Evidence,
    known: BTreeMap<Pid, u64>,
    peak: Option<Usage>,
}

struct Members {
    confirmed: Vec<Process>,
    unresolved: bool,
}

impl Members {
    fn any_live(&self) -> bool {
        self.unresolved || !self.confirmed.is_empty()
    }
}

impl Observation {
    // The supervisor keeps both readers open through cleanup. The worker may
    // already have closed or redirected either output when we get here.
    pub fn new(pid: u32, marker: &Path, readers: [RawFd; 2]) -> Self {
        let leader = Pid::try_from(pid).unwrap_or(0);
        let marker = marker
            .symlink_metadata()
            .ok()
            .filter(fs::Metadata::is_file)
            .map(|m| (m.dev(), m.ino()));
        let mut obs = Self {
            leader,
            evidence: Evidence {
                marker,
                pipes: readers.into_iter().filter_map(os::peer).collect(),
            },
            known: BTreeMap::new(),
            peak: Some(Usage::default()),
        };
        if leader <= 1 || pid == std::process::id() || marker.is_none() {
            obs.unavailable("members");
        }
        obs
    }

    fn unavailable(&mut self, operation: &str) {
        if self.peak.take().is_some() {
            diagnostic(&format!(
                "RESOURCE_OBSERVATION_UNAVAILABLE stage={STAGE} operation={operation} exit=2\n"
            ));
        }
    }

    // The leader belongs to a private group. Descendants may change group,
    // close the marker or be reparented between observations. Preserve birth
    // identities across these transitions, even after a failed resource read.
    fn collect(
        &mut self,
        listed: io::Result<Vec<Pid>>,
        mut process: impl FnMut(Pid) -> io::Result<Process>,
    ) -> Members {
        let me = std::process::id() as Pid;
        if self.leader <= 1 || self.leader == me {
            return Members {
                confirmed: Vec::new(),
                unresolved: true,
            };
        }
        // An omitted PID is not evidence of exit. Probe every remembered
        // identity once, including those absent from the process listing.
        let mut unresolved = listed.is_err();
        let mut pids = listed.unwrap_or_default();
        pids.extend(self.known.keys().copied());
        pids.push(self.leader);
        pids.sort_unstable();
        pids.dedup();
        let mut live = BTreeMap::new();
        for pid in pids {
            if pid <= 1 || pid == me {
                continue;
            }
            match process(pid) {
                Ok(p) => {
                    if p.zombie || self.known.get(&pid).is_some_and(|&birth| birth != p.birth) {
                        self.known.remove(&pid);
                    }
                    if !p.zombie {
                        live.insert(pid, p);
                    }
                }
                Err(e) if gone(&e) => {
                    self.known.remove(&pid);
                }
                Err(_) if pid == self.leader || self.known.contains_key(&pid) => unresolved = true,
                _ => (),
            }
        }
        if unresolved {
            self.unavailable("members");
        }
        let mut owned = Vec::new();
        let mut children = BTreeMap::<Pid, Vec<Pid>>::new();
        for p in live.values() {
            if p.pid == self.leader
                || p.group == self.leader
                || self.known.get(&p.pid) == Some(&p.birth)
                || (self.evidence.inherited(p.pid)
                    && process(p.pid).is_ok_and(|now| now.birth == p.birth))
            {
                owned.push(*p);
            } else {
                children.entry(p.parent).or_default().push(p.pid);
            }
        }
        let mut index = 0;
        while let Some(&parent) = owned.get(index) {
            index += 1;
            if let Some(ids) = children.remove(&parent.pid) {
                for pid in ids {
                    let child = live[&pid];
                    if child.birth >= parent.birth
                        && process(pid)
                            .is_ok_and(|now| now.birth == child.birth && now.parent == parent.pid)
                        && process(parent.pid).is_ok_and(|now| now.birth == parent.birth)
                    {
                        owned.push(child);
                    }
                }
            }
        }
        for p in &owned {
            self.known.insert(p.pid, p.birth);
        }
        Members {
            confirmed: owned,
            unresolved,
        }
    }

    fn members(&mut self) -> Members {
        self.collect(os::pids(), os::process)
    }

    pub fn sample(&mut self) {
        let members = self.members();
        self.measure(&members.confirmed);
    }

    pub fn any_live(&mut self) -> bool {
        self.members().any_live()
    }

    fn measure(&mut self, members: &[Process]) {
        let mut total = Usage::default();
        for &p in members {
            let result = os::usage(p);
            match os::process(p.pid) {
                Ok(now) if now.birth != p.birth || now.zombie => continue,
                Err(e) if gone(&e) => continue,
                Err(_) => return self.unavailable("members"),
                _ => (),
            }
            match result {
                Ok(u) => {
                    total.fds += u.fds;
                    total.rss_kb += u.rss_kb;
                }
                Err(operation) => return self.unavailable(operation),
            }
        }
        if let Some(peak) = &mut self.peak {
            peak.fds = peak.fds.max(total.fds);
            peak.rss_kb = peak.rss_kb.max(total.rss_kb);
        }
    }

    pub fn signal_known(&mut self, signal: libc::c_int) {
        let members = self.members();
        self.signal_collected(members.confirmed, signal);
    }

    fn signal_collected(&self, mut confirmed: Vec<Process>, signal: libc::c_int) {
        confirmed.sort_unstable_by_key(|p| p.pid);
        for Process { pid, birth, .. } in confirmed.into_iter().rev() {
            if pid != self.leader {
                os::signal(pid, signal, |now| eligible(now, birth, self.leader));
            }
        }
    }

    pub fn finish(&self) {
        emit(self.peak);
    }
}

fn eligible(p: Process, birth: u64, leader: Pid) -> bool {
    crate::policy::signal_target(
        p.pid,
        leader,
        std::process::id() as Pid,
        p.group,
        p.birth == birth,
        p.zombie,
    )
}

fn gone(e: &io::Error) -> bool {
    matches!(e.raw_os_error(), Some(libc::ESRCH | libc::ENOENT))
}

fn value(n: Option<u64>) -> String {
    n.map_or_else(|| "unknown".to_owned(), |n| n.to_string())
}

// A full stderr sink must not delay cleanup indefinitely. Give a
// diagnostic one sampling interval for transient backpressure. Use at
// most one portable PIPE_BUF unit per write, without changing shared flags.
pub(super) fn diagnostic(line: &str) {
    diagnostic_bytes(line.as_bytes());
}

pub(super) fn diagnostic_bytes(mut bytes: &[u8]) {
    let deadline = Instant::now() + Duration::from_millis(100);
    let mut fd = libc::pollfd {
        fd: 2,
        events: libc::POLLOUT,
        revents: 0,
    };
    while !bytes.is_empty() {
        let remaining = deadline.saturating_duration_since(Instant::now());
        // SAFETY: fd is one initialized pollfd. The message slice is
        // valid for the whole call and the descriptor is borrowed.
        let n = unsafe {
            if remaining.is_zero()
                || libc::poll(&mut fd, 1, remaining.as_millis() as i32) != 1
                || fd.revents & libc::POLLOUT == 0
            {
                return;
            }
            libc::write(2, bytes.as_ptr().cast(), bytes.len().min(512))
        };
        if n <= 0 {
            return;
        }
        bytes = &bytes[n as usize..];
    }
}

fn emit(peak: Option<Usage>) {
    let disk = rustix::fs::statvfs(".")
        .ok()
        .and_then(|s| s.f_bavail.checked_mul(s.f_frsize).map(|bytes| bytes / 1024));
    let mut limit = std::mem::MaybeUninit::uninit();
    // SAFETY: getrlimit initializes the supplied rlimit on success.
    let soft = unsafe {
        (libc::getrlimit(libc::RLIMIT_NOFILE, limit.as_mut_ptr()) == 0)
            .then(|| limit.assume_init().rlim_cur)
    }
    .filter(|&n| n != libc::RLIM_INFINITY);
    diagnostic(&format!(
        "RESOURCE_OBSERVATION stage={STAGE} disk_free_kb={} fd_soft_limit={} fd_peak={} rss_peak_kb={}\n",
        value(disk), value(soft), value(peak.map(|p| p.fds)), value(peak.map(|p| p.rss_kb))));
}

pub fn idle() {
    emit(Some(Usage::default()));
}

#[cfg(target_os = "macos")]
mod os {
    use super::*;
    use std::mem::{size_of, size_of_val, MaybeUninit};

    // Darwin libproc.h: proc_pidfdinfo returns proc_fileinfo followed
    // by vnode_info (flavor 1) or pipe_info (flavor 6). The low two bits
    // of fi_openflags are kernel FREAD (1) and FWRITE (2).
    #[repr(C)]
    struct FileInfo {
        openflags: u32,
        status: u32,
        offset: i64,
        kind: i32,
        guardflags: u32,
    }
    #[repr(C)]
    struct Vnode {
        file: FileInfo,
        node: libc::vnode_info,
    }
    #[repr(C)]
    struct Pipe {
        file: FileInfo,
        stat: libc::vinfo_stat,
        handle: u64,
        peer: u64,
        state: u32,
        reserved: u32,
    }

    // SAFETY: T must be the integer-only C record for this flavor.
    unsafe fn info<T>(pid: Pid, fd: Option<i32>, flavor: i32) -> io::Result<T> {
        let mut data = MaybeUninit::<T>::zeroed();
        let len = size_of::<T>() as i32;
        let buf = data.as_mut_ptr().cast();
        // SAFETY: the kernel writes at most len bytes into aligned storage.
        // All callers use C records with integer fields and no references.
        let n = unsafe {
            match fd {
                Some(fd) => libc::proc_pidfdinfo(pid, fd, flavor, buf, len),
                None => libc::proc_pidinfo(pid, flavor, 0, buf, len),
            }
        };
        if n != len {
            return Err(io::Error::last_os_error());
        }
        // SAFETY: a full record was returned by the matching flavor.
        Ok(unsafe { data.assume_init() })
    }

    pub(super) fn process(pid: Pid) -> io::Result<Process> {
        // SAFETY: PROC_PIDTBSDINFO writes a proc_bsdinfo.
        let b: libc::proc_bsdinfo = unsafe { info(pid, None, libc::PROC_PIDTBSDINFO) }?;
        if b.pbi_pid != pid as u32 {
            return Err(io::Error::from_raw_os_error(libc::ESRCH));
        }
        Ok(Process {
            pid,
            parent: b.pbi_ppid as Pid,
            group: b.pbi_pgid as Pid,
            birth: b.pbi_start_tvsec * 1_000_000 + b.pbi_start_tvusec,
            zombie: b.pbi_status == libc::SZOMB,
        })
    }

    pub(super) fn marker(pid: Pid) -> Option<(u64, u64)> {
        // SAFETY: PROC_PIDFDVNODEINFO writes a vnode_fdinfo.
        let v: Vnode = unsafe { info(pid, Some(9), 1) }.ok()?;
        Some((v.node.vi_stat.vst_dev.into(), v.node.vi_stat.vst_ino))
    }

    pub(super) fn writer(pid: Pid, fd: i32) -> Option<u64> {
        // SAFETY: PROC_PIDFDPIPEINFO writes a pipe_fdinfo.
        let pipe: Pipe = unsafe { info(pid, Some(fd), 6) }.ok()?;
        (pipe.file.openflags & 3 == 2 && pipe.handle != 0).then_some(pipe.handle)
    }

    pub(super) fn peer(fd: RawFd) -> Option<u64> {
        // SAFETY: PROC_PIDFDPIPEINFO writes a pipe_fdinfo.
        let pipe: Pipe = unsafe { info(std::process::id() as Pid, Some(fd), 6) }.ok()?;
        (pipe.file.openflags & 3 == 1 && pipe.peer != 0).then_some(pipe.peer)
    }

    pub(super) fn pids() -> io::Result<Vec<Pid>> {
        const PROC_UID_ONLY: u32 = 4;
        let mut ids = vec![0; 1024];
        loop {
            let bytes = size_of_val(ids.as_slice()) as i32;
            // SAFETY: the list is limited to this effective uid and the
            // pointer is valid for the specified byte count.
            let n = unsafe {
                libc::proc_listpids(
                    PROC_UID_ONLY,
                    libc::geteuid(),
                    ids.as_mut_ptr().cast(),
                    bytes,
                )
            };
            if n <= 0 {
                return Err(io::Error::last_os_error());
            }
            if n < bytes - size_of::<Pid>() as i32 {
                ids.truncate(n as usize / size_of::<Pid>());
                return Ok(ids);
            }
            ids.resize(ids.len() * 2, 0);
        }
    }

    pub(super) fn usage(p: Process) -> Result<Usage, &'static str> {
        // SAFETY: PROC_PIDTASKINFO writes a proc_taskinfo.
        let task: libc::proc_taskinfo =
            unsafe { info(p.pid, None, libc::PROC_PIDTASKINFO) }.map_err(|_| "rss")?;
        let mut entries = vec![0u64; 64];
        loop {
            let bytes = size_of_val(entries.as_slice()) as i32;
            // SAFETY: output is an array of proc_fdinfo, counted in bytes.
            // Only its length is used. pbi_nfiles counts allocated slots.
            let n = unsafe {
                libc::proc_pidinfo(
                    p.pid,
                    libc::PROC_PIDLISTFDS,
                    0,
                    entries.as_mut_ptr().cast(),
                    bytes,
                )
            };
            if n <= 0 {
                return Err("fd");
            }
            if n < bytes - size_of::<libc::proc_fdinfo>() as i32 {
                return Ok(Usage {
                    fds: (n as usize / size_of::<libc::proc_fdinfo>()) as u64,
                    rss_kb: task.pti_resident_size / 1024,
                });
            }
            entries.resize(entries.len() * 2, 0);
        }
    }

    pub(super) fn signal(pid: Pid, sig: i32, eligible: impl FnOnce(Process) -> bool) {
        // Darwin has no pidfd. Re-read birth and group immediately before kill.
        if process(pid).is_ok_and(eligible) {
            // SAFETY: eligible permits only a positive individual descendant PID.
            unsafe {
                libc::kill(pid, sig);
            }
        }
    }
}

#[cfg(target_os = "linux")]
mod os {
    use super::*;
    use std::os::fd::{AsRawFd, FromRawFd, OwnedFd};

    pub(super) fn pids() -> io::Result<Vec<Pid>> {
        let mut ids = Vec::new();
        for entry in fs::read_dir("/proc")? {
            let entry = entry?;
            if let Some(pid) = entry.file_name().to_str().and_then(|v| v.parse().ok()) {
                ids.push(pid);
            }
        }
        Ok(ids)
    }

    pub(super) fn process(pid: Pid) -> io::Result<Process> {
        let stat = fs::read(format!("/proc/{pid}/stat"))?;
        parse(pid, &stat)
    }

    // comm can contain spaces, ')' and non-UTF8 bytes. Count from state
    // (field 3) after the last ')', not from the start of the record.
    fn parse(pid: Pid, stat: &[u8]) -> io::Result<Process> {
        let invalid = || io::Error::from(io::ErrorKind::InvalidData);
        let end = stat.iter().rposition(|&b| b == b')').ok_or_else(invalid)?;
        let fields: Vec<_> = std::str::from_utf8(&stat[end + 1..])
            .map_err(|_| invalid())?
            .split_ascii_whitespace()
            .take(22)
            .collect();
        if fields.len() != 22 {
            return Err(invalid());
        }
        Ok(Process {
            pid,
            parent: fields[1].parse().map_err(|_| invalid())?,
            group: fields[2].parse().map_err(|_| invalid())?,
            birth: fields[19].parse().map_err(|_| invalid())?,
            zombie: matches!(fields[0], "Z" | "X"),
            pages: fields[21].parse().map_err(|_| invalid())?,
        })
    }

    pub(super) fn marker(pid: Pid) -> Option<(u64, u64)> {
        let meta = fs::metadata(format!("/proc/{pid}/fd/9")).ok()?;
        Some((meta.dev(), meta.ino()))
    }

    pub(super) fn writer(pid: Pid, fd: i32) -> Option<u64> {
        let path = fs::read_link(format!("/proc/{pid}/fd/{fd}")).ok()?;
        path.to_str()?
            .strip_prefix("pipe:[")?
            .strip_suffix(']')?
            .parse()
            .ok()
    }

    pub(super) fn peer(fd: RawFd) -> Option<u64> {
        let mut stat = std::mem::MaybeUninit::uninit();
        // SAFETY: fstat fills the record on success. F_GETFL takes no third argument.
        let stat = unsafe {
            if libc::fstat(fd, stat.as_mut_ptr()) != 0
                || libc::fcntl(fd, libc::F_GETFL) & libc::O_ACCMODE != libc::O_RDONLY
            {
                return None;
            }
            stat.assume_init()
        };
        // Exclude named FIFOs, whose inode is not in the pipefs namespace.
        let inode = stat.st_ino;
        (stat.st_mode & libc::S_IFMT == libc::S_IFIFO
            && writer(std::process::id() as Pid, fd) == Some(inode))
        .then_some(inode)
    }

    pub(super) fn usage(p: Process) -> Result<Usage, &'static str> {
        // SAFETY: sysconf takes a constant selector, with no output pointer.
        let bytes = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
        if bytes <= 0 {
            return Err("rss");
        }
        let entries = fs::read_dir(format!("/proc/{}/fd", p.pid)).map_err(|_| "fd")?;
        let mut fds = 0;
        for entry in entries {
            entry.map_err(|_| "fd")?;
            fds += 1;
        }
        Ok(Usage {
            fds,
            rss_kb: p.pages * (bytes as u64 / 1024),
        })
    }

    pub(super) fn signal(pid: Pid, sig: i32, eligible: impl FnOnce(Process) -> bool) {
        // Pin the target *before* validating its current start tick.
        // SAFETY: pidfd_open has no pointer arguments. A successful descriptor
        // is fresh and exclusively owned by this scope.
        let raw = unsafe { libc::syscall(libc::SYS_pidfd_open, pid, 0u32) };
        if raw < 0 {
            if io::Error::last_os_error().raw_os_error() == Some(libc::ENOSYS)
                && process(pid).is_ok_and(eligible)
            {
                // SAFETY: pre-pidfd kernels, revalidated positive PID only.
                unsafe {
                    libc::kill(pid, sig);
                }
            }
            return;
        }
        // SAFETY: pidfd_open returned a new descriptor above.
        let fd = unsafe { OwnedFd::from_raw_fd(raw as i32) };
        if process(pid).is_ok_and(eligible) {
            // SAFETY: the pidfd stays live and NULL requests the default siginfo.
            unsafe {
                libc::syscall(
                    libc::SYS_pidfd_send_signal,
                    fd.as_raw_fd(),
                    sig,
                    std::ptr::null::<libc::siginfo_t>(),
                    0u32,
                );
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::{BufRead, BufReader, Read, Write};
    use std::os::fd::AsRawFd;
    use std::os::unix::process::{CommandExt, ExitStatusExt};
    use std::process::{Child, Command, Stdio};

    // Run the Rust test executable itself in a private group. The ready
    // record makes descriptor installation independent of scheduler timing.
    struct Peer(Child);

    impl Peer {
        fn spawn(marker: &Path, stderr: impl Into<Stdio>) -> Self {
            let mut peer = Self(
                Command::new(std::env::current_exe().unwrap())
                    .args(["observation_tracks_detached", "--nocapture"])
                    .env("OBSERVATION_TEST_MARKER", marker)
                    .process_group(0)
                    .stdin(Stdio::piped())
                    .stdout(Stdio::piped())
                    .stderr(stderr)
                    .spawn()
                    .unwrap(),
            );
            let mut output = BufReader::new(peer.0.stdout.as_mut().unwrap());
            let mut line = String::new();
            while !line.contains("WORKER_READY") {
                assert_ne!(output.read_line(&mut line).unwrap(), 0);
            }
            peer
        }

        fn pid(&self) -> Pid {
            self.0.id() as Pid
        }
    }

    impl Drop for Peer {
        fn drop(&mut self) {
            // Child::wait closes stdin first, releasing the peer even on panic.
            let _ = self.0.wait();
        }
    }

    #[test]
    fn observation_parent_chain() {
        const KEY: &str = "OBSERVATION_TEST_GRANDCHILD";
        if let Some(path) = std::env::var_os(KEY) {
            let grandchild = Peer::spawn(Path::new(&path), Stdio::null());
            println!("DESC={}", grandchild.pid());
            io::stdout().flush().unwrap();
            io::stdin().read_exact(&mut [0]).ok();
            return;
        }
        let marker = tempfile::NamedTempFile::new().unwrap();
        let other = tempfile::NamedTempFile::new().unwrap();
        let mut parent = Peer(
            Command::new(std::env::current_exe().unwrap())
                .args(["observation_parent_chain", "--nocapture"])
                .env(KEY, other.path())
                .process_group(0)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .spawn()
                .unwrap(),
        );
        let child: Pid = BufReader::new(parent.0.stdout.as_mut().unwrap())
            .lines()
            .find_map(|line| line.unwrap().split_once("DESC=")?.1.parse().ok())
            .unwrap();
        let mut obs = Observation::new(parent.0.id(), marker.path(), [-1; 2]);
        let members = obs
            .collect(Ok(vec![child, parent.pid(), child]), os::process)
            .confirmed;
        assert_eq!(members.len(), 2);
        assert_eq!(
            obs.known.get(&child),
            Some(&os::process(child).unwrap().birth)
        );
        assert!(parent.0.wait().unwrap().success());
    }

    #[test]
    fn observation_idle_and_unavailable() {
        const KEY: &str = "OBSERVATION_TEST_RESOURCES";
        if std::env::var_os(KEY).is_some() {
            idle();
            let mut failed = Observation::new(0, Path::new(""), [-1; 2]);
            failed.unavailable("rss");
            failed.measure(&[]);
            failed.finish();
            return;
        }
        let result = Command::new(std::env::current_exe().unwrap())
            .args(["observation_idle_and_unavailable", "--nocapture"])
            .env(KEY, "1")
            .output()
            .unwrap();
        assert!(result.status.success());
        let stderr = String::from_utf8(result.stderr).unwrap();
        let lines: Vec<_> = stderr.lines().collect();
        assert_eq!(lines.len(), 3, "{stderr}");
        assert!(lines[0].starts_with(&format!("RESOURCE_OBSERVATION stage={STAGE} disk_free_kb=")));
        assert!(lines[0].contains(" fd_soft_limit="));
        assert!(lines[0].ends_with(" fd_peak=0 rss_peak_kb=0"));
        assert_eq!(
            lines[1],
            format!("RESOURCE_OBSERVATION_UNAVAILABLE stage={STAGE} operation=members exit=2")
        );
        assert!(lines[2].ends_with(" fd_peak=unknown rss_peak_kb=unknown"));
    }

    #[test]
    fn unconfirmed_descendant_blocks_cleanup_until_resolved() {
        // No process table or signal syscall is used for these identities.
        let leader = Process {
            pid: 2_000_000_001,
            birth: 10,
            parent: 1,
            group: 2_000_000_001,
            zombie: true,
            #[cfg(target_os = "linux")]
            pages: 0,
        };
        let child = Process {
            pid: leader.pid + 1,
            group: leader.pid + 1,
            birth: 11,
            zombie: false,
            ..leader
        };
        let mut obs = Observation {
            leader: leader.pid,
            evidence: Evidence {
                marker: None,
                pipes: vec![],
            },
            known: BTreeMap::new(),
            peak: Some(Usage {
                fds: 5,
                rss_kb: 100,
            }),
        };
        let scan = |obs: &mut Observation, listed, read: io::Result<Process>| {
            let mut read = Some(read);
            obs.collect(listed, |pid| {
                if pid == leader.pid {
                    return Ok(leader);
                }
                assert_eq!(pid, child.pid);
                read.take().unwrap()
            })
        };
        for end in [
            Err(io::Error::from_raw_os_error(libc::ESRCH)),
            Err(io::Error::from_raw_os_error(libc::ENOENT)),
            Ok(Process {
                zombie: true,
                ..child
            }),
            Ok(Process { birth: 12, ..child }),
        ] {
            obs.known.insert(child.pid, child.birth);
            for ids in [vec![child.pid], vec![]] {
                let pending = scan(
                    &mut obs,
                    Ok(ids),
                    Err(io::ErrorKind::PermissionDenied.into()),
                );
                assert!(pending.any_live());
                assert!(pending.confirmed.is_empty());
                assert_eq!(obs.known.get(&child.pid), Some(&child.birth));
                assert!(obs.peak.is_none());
            }
            let recovered = scan(&mut obs, Ok(vec![]), Ok(child));
            assert_eq!(recovered.confirmed, [child]);
            assert!(!scan(&mut obs, Ok(vec![]), end).any_live());
            assert!(obs.known.is_empty());
            assert!(obs.peak.is_none());
        }
        let unknown = obs.collect(Err(io::ErrorKind::PermissionDenied.into()), |_| Ok(leader));
        assert!(unknown.any_live() && unknown.confirmed.is_empty());
        assert!(!obs.collect(Ok(vec![]), |_| Ok(leader)).any_live());
    }

    #[test]
    fn observation_tracks_detached() {
        if let Some(path) = std::env::var_os("OBSERVATION_TEST_MARKER") {
            let file = fs::File::open(path).unwrap();
            // SAFETY: only the isolated child replaces fd 9.
            assert_eq!(unsafe { libc::dup2(file.as_raw_fd(), 9) }, 9);
            println!("WORKER_READY");
            io::stdout().flush().unwrap();
            io::stdin().read_exact(&mut [0]).ok();
            return;
        }

        let marker = tempfile::NamedTempFile::new().unwrap();
        let other = tempfile::NamedTempFile::new().unwrap();
        // The leader has redirected stderr to a pipe shared with a bystander.
        // The original relay pipes survive only in separate groups.
        let (_reader, writer) = io::pipe().unwrap();
        let leader = Peer::spawn(marker.path(), writer.try_clone().unwrap());
        let outsider = Peer::spawn(other.path(), writer);
        let marked = Peer::spawn(marker.path(), Stdio::null());
        let out = Peer::spawn(other.path(), Stdio::null());
        let err = Peer::spawn(other.path(), Stdio::piped());
        let readers = [
            out.0.stdout.as_ref().unwrap().as_raw_fd(),
            err.0.stderr.as_ref().unwrap().as_raw_fd(),
        ];
        let mut obs = Observation::new(leader.0.id(), marker.path(), readers);
        let ids = [&leader, &outsider, &marked, &out, &err].map(Peer::pid);
        let members = obs.collect(Ok(ids.to_vec()), os::process).confirmed;
        assert_eq!(members.len(), 4);
        assert!(!obs.known.contains_key(&outsider.pid()));
        obs.measure(&members);
        let peak = obs.peak.unwrap();
        assert!(peak.fds >= 4 * 4 && peak.rss_kb > 0, "{peak:?}");
        obs.measure(&[]);
        assert_eq!(obs.peak, Some(peak));

        let mut fallback = Observation::new(
            leader.0.id(),
            marker.path(),
            [-1, other.as_file().as_raw_fd()],
        );
        assert_eq!(
            fallback
                .collect(Ok(ids.to_vec()), os::process)
                .confirmed
                .len(),
            2
        );
        assert!(fallback.known.contains_key(&marked.pid()));
        // Drop all inheritance evidence: only previously verified identities
        // remain eligible. A different birth is a different process.
        obs.evidence = Evidence {
            marker: None,
            pipes: vec![],
        };
        *obs.known.get_mut(&out.pid()).unwrap() ^= 1;
        let mut confirmed = obs.collect(Ok(ids.to_vec()), os::process).confirmed;
        assert_eq!(confirmed.len(), 3);
        assert!(!obs.known.contains_key(&out.pid()));
        confirmed
            .iter_mut()
            .find(|p| p.pid == marked.pid())
            .unwrap()
            .birth ^= 1;
        obs.signal_collected(confirmed, libc::SIGKILL);
        for mut peer in [err, marked, out, leader, outsider] {
            let expected = (peer.pid() == ids[4]).then_some(libc::SIGKILL);
            assert_eq!(peer.0.wait().unwrap().signal(), expected);
        }
    }
}
