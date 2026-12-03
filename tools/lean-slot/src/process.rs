#![cfg(not(verus_keep_ghost))]

use std::io;
use std::mem::MaybeUninit;
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::process::Command;

const TERMINATION: [libc::c_int; 3] = [libc::SIGHUP, libc::SIGINT, libc::SIGTERM];

pub struct Signals(libc::sigset_t);

extern "C" fn notification(_: libc::c_int) {}

fn signal_result(code: libc::c_int) -> io::Result<()> {
    if code == 0 {
        Ok(())
    } else {
        Err(io::Error::from_raw_os_error(code))
    }
}

impl Signals {
    pub fn block() -> io::Result<Self> {
        let mut set = MaybeUninit::uninit();
        // These functions initialize and modify a local signal set.
        let set = unsafe {
            libc::sigemptyset(set.as_mut_ptr());
            for signal in TERMINATION.into_iter().chain([libc::SIGCHLD]) {
                libc::sigaddset(set.as_mut_ptr(), signal);
            }
            set.assume_init()
        };
        signal_result(unsafe {
            libc::pthread_sigmask(libc::SIG_BLOCK, &set, std::ptr::null_mut())
        })?;
        // Darwin discards SIGCHLD with its default disposition before sigwait
        // can observe it. The exec child gets the default dispositions back.
        for signal in TERMINATION.into_iter().chain([libc::SIGCHLD]) {
            let mut action: libc::sigaction = unsafe { std::mem::zeroed() };
            action.sa_sigaction = notification as *const () as libc::sighandler_t;
            if unsafe { libc::sigaction(signal, &action, std::ptr::null_mut()) } != 0 {
                return Err(io::Error::last_os_error());
            }
        }
        Ok(Self(set))
    }

    fn pending_termination(&self) -> io::Result<Option<libc::c_int>> {
        let mut pending = MaybeUninit::uninit();
        if unsafe { libc::sigpending(pending.as_mut_ptr()) } != 0 {
            return Err(io::Error::last_os_error());
        }
        let pending = unsafe { pending.assume_init() };
        Ok(TERMINATION
            .into_iter()
            .find(|signal| unsafe { libc::sigismember(&pending, *signal) } == 1))
    }

    pub fn run(&self, mut command: Command) -> io::Result<i32> {
        if let Some(signal) = self.pending_termination()? {
            return Ok(128 + signal);
        }
        let set = self.0;
        // Each process group receives cancellation at most once, even when
        // the caller signalled its entire foreground group.
        command.process_group(0);
        unsafe {
            command.pre_exec(move || {
                signal_result(libc::pthread_sigmask(
                    libc::SIG_UNBLOCK,
                    &set,
                    std::ptr::null_mut(),
                ))
            });
        }
        let mut child = match command.spawn() {
            Ok(child) => child,
            Err(error) => {
                eprintln!("trureturing-lean-slot: {error}");
                return Ok(match error.kind() {
                    io::ErrorKind::NotFound => 127,
                    io::ErrorKind::PermissionDenied => 126,
                    _ => 125,
                });
            }
        };
        let mut forwarded = false;
        loop {
            if let Some(status) = child.try_wait()? {
                return Ok(status
                    .code()
                    .unwrap_or_else(|| 128 + status.signal().unwrap()));
            }
            let mut signal = 0;
            match unsafe { libc::sigwait(&self.0, &mut signal) } {
                libc::EINTR => continue,
                result => signal_result(result)?,
            }
            if TERMINATION.contains(&signal) && !forwarded {
                forwarded = true;
                // The direct child's PID cannot be reused before try_wait reaps it.
                if unsafe { libc::kill(child.id() as libc::pid_t, signal) } != 0 {
                    let error = io::Error::last_os_error();
                    if error.raw_os_error() != Some(libc::ESRCH) {
                        eprintln!("trureturing-lean-slot: forwarding signal: {error}");
                    }
                }
            }
        }
    }
}
