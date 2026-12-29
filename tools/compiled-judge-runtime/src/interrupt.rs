//! Record the first interruption while a foreground command owns its child.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result.is_some() == (0 < signal < 128),
    0 < signal < 128 ==> result == Some((128 + signal) as u8),
))]
fn code(signal: i32) -> Option<u8> {
    if signal > 0 && signal < 128 {
        Some((128 + signal) as u8)
    } else {
        None
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{record, signal_exit, start};
#[cfg(not(verus_keep_ghost))]
mod native {
    use super::code;
    use std::io;
    use std::sync::atomic::{AtomicI32, Ordering};

    const INACTIVE: i32 = -1;
    static SIGNAL: AtomicI32 = AtomicI32::new(INACTIVE);

    pub(crate) extern "C" fn record(signal: libc::c_int) {
        // Only a lock-free atomic operation is safe here. The waiter owns the child.
        let _ = SIGNAL.compare_exchange(0, signal, Ordering::Relaxed, Ordering::Relaxed);
    }

    pub(crate) fn signal_exit() -> Option<u8> {
        code(SIGNAL.load(Ordering::Relaxed))
    }

    #[must_use]
    pub(crate) struct Scope {
        previous: Vec<(i32, libc::sigaction)>,
    }

    /// The CLI owns the process dispositions only while the scope is active.
    pub(crate) fn start(handler: extern "C" fn(libc::c_int)) -> io::Result<Scope> {
        let mut scope = Scope {
            previous: Vec::with_capacity(2),
        };
        if SIGNAL
            .compare_exchange(INACTIVE, 0, Ordering::AcqRel, Ordering::Relaxed)
            .is_err()
        {
            return Err(io::Error::other("signal scope already active"));
        }
        // SAFETY: sigaction is a C record. Both platforms accept a one-argument
        // handler without SA_SIGINFO. The mask is initialized before installation.
        unsafe {
            let mut action: libc::sigaction = std::mem::zeroed();
            action.sa_sigaction = handler as *const () as libc::sighandler_t;
            action.sa_flags = libc::SA_RESTART;
            libc::sigemptyset(&mut action.sa_mask);
            libc::sigaddset(&mut action.sa_mask, libc::SIGINT);
            libc::sigaddset(&mut action.sa_mask, libc::SIGTERM);
            for signal in [libc::SIGTERM, libc::SIGINT] {
                let mut previous = std::mem::zeroed();
                if libc::sigaction(signal, &action, &mut previous) != 0 {
                    let error = io::Error::last_os_error();
                    scope.restore();
                    return Err(error);
                }
                scope.previous.push((signal, previous));
            }
        }
        Ok(scope)
    }

    impl Scope {
        fn restore(&mut self) -> Option<u8> {
            for (signal, previous) in self.previous.drain(..).rev() {
                // SAFETY: each saved disposition came from this signal's sigaction.
                unsafe { libc::sigaction(signal, &previous, std::ptr::null_mut()) };
            }
            code(SIGNAL.swap(INACTIVE, Ordering::AcqRel))
        }

        /// Give this code priority over both success and failure at the CLI boundary.
        pub(crate) fn finish(mut self) -> Option<u8> {
            self.restore()
        }
    }

    impl Drop for Scope {
        fn drop(&mut self) {
            if !self.previous.is_empty() {
                self.restore();
            }
        }
    }
}

#[cfg(all(not(verus_keep_ghost), target_os = "linux"))]
use std::fs;
#[cfg(not(verus_keep_ghost))]
use std::{
    io,
    process::{Child, ExitStatus},
};

// The validators share the foreground process group with the reader. Kill
// only the validator's tree on cancellation, timeout or a failed pipe.
#[cfg(target_os = "macos")]
#[cfg(not(verus_keep_ghost))]
fn children(parent: i32) -> Vec<i32> {
    const PROC_PPID_ONLY: u32 = 6; // Darwin libproc.h
    let mut pids = vec![0i32; 32];
    loop {
        let capacity = std::mem::size_of_val(pids.as_slice()) as i32;
        // SAFETY: PROC_PPID_ONLY writes at most capacity bytes of PIDs.
        let bytes = unsafe {
            libc::proc_listpids(
                PROC_PPID_ONLY,
                parent as u32,
                pids.as_mut_ptr().cast(),
                capacity,
            )
        };
        if bytes < capacity {
            pids.truncate(bytes.max(0) as usize / std::mem::size_of::<i32>());
            return pids;
        }
        pids.resize(pids.len() * 2, 0);
    }
}

#[cfg(target_os = "macos")]
#[cfg(not(verus_keep_ghost))]
fn parent_of(pid: i32) -> Option<i32> {
    let mut info = std::mem::MaybeUninit::<libc::proc_bsdinfo>::uninit();
    let size = std::mem::size_of_val(&info) as i32;
    // SAFETY: PROC_PIDTBSDINFO fills one proc_bsdinfo on a full return.
    unsafe {
        let n = libc::proc_pidinfo(
            pid,
            libc::PROC_PIDTBSDINFO,
            0,
            info.as_mut_ptr().cast(),
            size,
        );
        (n == size).then(|| info.assume_init().pbi_ppid as i32)
    }
}

#[cfg(target_os = "linux")]
#[cfg(not(verus_keep_ghost))]
fn children(parent: i32) -> Vec<i32> {
    let mut pids = Vec::new();
    // Each thread has a separate list of children.
    if let Ok(tasks) = fs::read_dir(format!("/proc/{parent}/task")) {
        for task in tasks.flatten() {
            if let Ok(list) = fs::read_to_string(task.path().join("children")) {
                pids.extend(
                    list.split_ascii_whitespace()
                        .filter_map(|s| s.parse::<i32>().ok()),
                );
            }
        }
    }
    pids
}

#[cfg(target_os = "linux")]
#[cfg(not(verus_keep_ghost))]
fn parent_of(pid: i32) -> Option<i32> {
    let status = fs::read(format!("/proc/{pid}/status")).ok()?;
    let value = status
        .split(|b| *b == b'\n')
        .find_map(|line| line.strip_prefix(b"PPid:"))?;
    std::str::from_utf8(value).ok()?.trim().parse().ok()
}

#[cfg(any(target_os = "macos", target_os = "linux"))]
#[cfg(not(verus_keep_ghost))]
fn stop_tree(root: i32) {
    // Suspend parents before enumerating their children. Recheck each edge
    // before signalling a descendant, and keep parents alive until last.
    let mut tree = vec![(root, None)];
    let mut index = 0;
    while index < tree.len() {
        let (pid, parent) = tree[index];
        index += 1;
        if parent.is_some() && parent_of(pid) != parent {
            continue;
        }
        // SAFETY: the root is an unreaped direct child. Other PIDs are
        // positive, verified children of a process already in this tree.
        if unsafe { libc::kill(pid, libc::SIGSTOP) } != 0 {
            continue;
        }
        for child in children(pid) {
            if child > 1 && parent_of(child) == Some(pid) {
                tree.push((child, Some(pid)));
            }
        }
    }
    for (pid, parent) in tree.into_iter().rev() {
        if parent.is_some() && parent_of(pid) == parent {
            // SAFETY: this is still a child of the suspended parent.
            unsafe { libc::kill(pid, libc::SIGKILL) };
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) struct Validator {
    pub(crate) child: Child,
    reaped: bool,
}

#[cfg(not(verus_keep_ghost))]
impl Validator {
    pub(crate) fn new(child: Child) -> Self {
        Self {
            child,
            reaped: false,
        }
    }

    pub(crate) fn status(&mut self) -> io::Result<Option<ExitStatus>> {
        let status = self.child.try_wait();
        self.reaped = match &status {
            Ok(exit) => exit.is_some(),
            Err(e) => e.raw_os_error() == Some(libc::ECHILD),
        };
        status
    }

    pub(crate) fn settle(&mut self) -> io::Result<()> {
        if !self.reaped && self.status()?.is_none() {
            #[cfg(any(target_os = "macos", target_os = "linux"))]
            stop_tree(self.child.id() as i32);
            self.child.kill()?;
            self.child.wait()?;
            self.reaped = true;
        }
        Ok(())
    }
}

#[cfg(not(verus_keep_ghost))]
impl Drop for Validator {
    fn drop(&mut self) {
        let _ = self.settle();
    }
}
