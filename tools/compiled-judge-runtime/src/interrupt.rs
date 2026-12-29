//! Record the first interruption while a foreground command owns its child.
//! Report admission and cache preparation use different child shutdown policies.
use std::io;
use std::sync::atomic::{AtomicI32, Ordering};

const INACTIVE: i32 = -1;
static SIGNAL: AtomicI32 = AtomicI32::new(INACTIVE);

extern "C" fn record(signal: libc::c_int) {
    // Only a lock-free atomic operation is safe here. The waiter owns the child.
    let _ = SIGNAL.compare_exchange(0, signal, Ordering::Relaxed, Ordering::Relaxed);
}

fn code(signal: i32) -> Option<u8> {
    (signal > 0).then_some((128 + signal) as u8)
}

pub(crate) fn signal_exit() -> Option<u8> {
    code(SIGNAL.load(Ordering::Relaxed))
}

#[must_use]
pub(crate) struct Scope {
    previous: Vec<(i32, libc::sigaction)>,
}

/// The CLI owns the process dispositions only while the scope is active.
pub(crate) fn start() -> io::Result<Scope> {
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
        action.sa_sigaction = record as *const () as libc::sighandler_t;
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
