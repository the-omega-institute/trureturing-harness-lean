//! Manage a private process group. Observe exit without reaping
//! the leader so the group remains ours until its helpers are stopped.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// Previously masked or ignored signals belong to the caller.
struct InterruptSignal {
    blocked: bool,
    ignored: bool,
    pending: bool,
}

enum Pending {
    None,
    Interrupt,
    Terminate,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result is None) == ((!interrupt.pending || interrupt.blocked || interrupt.ignored)
        && (!terminate.pending || terminate.blocked || terminate.ignored)),
    (result is Interrupt) == (interrupt.pending && !interrupt.blocked && !interrupt.ignored),
    result is Terminate ==> terminate.pending && !terminate.blocked && !terminate.ignored,
))]
fn pending_signal(interrupt: InterruptSignal, terminate: InterruptSignal) -> Pending {
    if interrupt.pending && !interrupt.blocked && !interrupt.ignored {
        Pending::Interrupt
    } else if terminate.pending && !terminate.blocked && !terminate.ignored {
        Pending::Terminate
    } else {
        Pending::None
    }
}

// A permission error alone never proves that a process group is empty.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (absent || (denied && alone && exited)),
))]
fn benign_stop_error(absent: bool, denied: bool, alone: bool, exited: bool) -> bool {
    absent || (denied && alone && exited)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::*;

#[cfg(not(verus_keep_ghost))]
mod native {
    use std::env;
    use std::ffi::{OsStr, OsString};
    use std::io;
    use std::os::unix::ffi::OsStrExt;
    use std::os::unix::process::CommandExt;
    use std::path::Path;
    use std::process::{Command, ExitStatus};

    // Single-threaded callers defer INT and TERM through cleanup, then
    // restore the original mask without consuming pending signals.
    pub(crate) struct InterruptMask(libc::sigset_t);

    impl InterruptMask {
        pub(crate) fn block() -> io::Result<Self> {
            // SAFETY: initialized sets, valid POSIX signals, separate old mask.
            unsafe {
                let mut set = std::mem::zeroed();
                let mut old = std::mem::zeroed();
                if libc::sigemptyset(&mut set) != 0
                    || libc::sigaddset(&mut set, libc::SIGINT) != 0
                    || libc::sigaddset(&mut set, libc::SIGTERM) != 0
                {
                    return Err(io::Error::last_os_error());
                }
                let code = libc::pthread_sigmask(libc::SIG_BLOCK, &set, &mut old);
                if code != 0 {
                    return Err(io::Error::from_raw_os_error(code));
                }
                Ok(Self(old))
            }
        }

        pub(crate) fn restore_in_child(&self, command: &mut std::process::Command) {
            let previous = self.0;
            // SAFETY: the child restores its inherited signal mask with
            // an async-signal-safe call, without touching the parent.
            unsafe {
                command.pre_exec(move || {
                    if libc::sigprocmask(libc::SIG_SETMASK, &previous, std::ptr::null_mut()) != 0 {
                        return Err(io::Error::last_os_error());
                    }
                    Ok(())
                });
            }
        }

        pub(crate) fn check(&self) -> io::Result<()> {
            match self.pending()? {
                None => Ok(()),
                Some(_) => Err(io::ErrorKind::Interrupted.into()),
            }
        }

        pub(crate) fn pending(&self) -> io::Result<Option<rustix::process::Signal>> {
            use rustix::process::Signal;
            // SAFETY: query only. A blocked, ignored signal may still be pending.
            let signal = unsafe {
                let mut pending = std::mem::zeroed();
                if libc::sigpending(&mut pending) != 0 {
                    return Err(io::Error::last_os_error());
                }
                let state = |signal| -> io::Result<super::InterruptSignal> {
                    let blocked = libc::sigismember(&self.0, signal) != 0;
                    let pending = libc::sigismember(&pending, signal) != 0;
                    let mut action: libc::sigaction = std::mem::zeroed();
                    if pending && libc::sigaction(signal, std::ptr::null(), &mut action) != 0 {
                        return Err(io::Error::last_os_error());
                    }
                    Ok(super::InterruptSignal {
                        blocked,
                        ignored: action.sa_sigaction == libc::SIG_IGN,
                        pending,
                    })
                };
                super::pending_signal(state(libc::SIGINT)?, state(libc::SIGTERM)?)
            };
            Ok(match signal {
                super::Pending::None => None,
                super::Pending::Interrupt => Some(Signal::INT),
                super::Pending::Terminate => Some(Signal::TERM),
            })
        }
    }

    impl Drop for InterruptMask {
        fn drop(&mut self) {
            // SAFETY: restore on the calling thread after local cleanup.
            // Do not let a long-lived reader acknowledge with a broken mask.
            let code =
                unsafe { libc::pthread_sigmask(libc::SIG_SETMASK, &self.0, std::ptr::null_mut()) };
            assert_eq!(code, 0, "could not restore signal mask");
        }
    }

    // execvp may silently hand a malformed executable to /bin/sh. Use the
    // kernel's execve decision for Lake and the private Reg preparation.
    // Command still owns cwd, stdio, the process group and guard inheritance.
    pub(crate) fn spawn_group(cmd: &mut Command) -> io::Result<std::process::Child> {
        use std::collections::BTreeMap;
        use std::ffi::CString;
        let program = cmd.get_program();
        let args = std::iter::once(program)
            .chain(cmd.get_args())
            .map(|s| CString::new(s.as_bytes()))
            .collect::<std::result::Result<Vec<_>, _>>()?;
        let mut vars: BTreeMap<_, _> = env::vars_os().collect();
        for (key, value) in cmd.get_envs() {
            match value {
                Some(v) => {
                    vars.insert(key.to_owned(), v.to_owned());
                }
                None => {
                    vars.remove(key);
                }
            }
        }
        let paths = if Path::new(program).is_absolute() {
            vec![args[0].clone()]
        } else {
            let path = vars
                .get(OsStr::new("PATH"))
                .map(OsString::as_os_str)
                .unwrap_or(OsStr::new("/usr/bin:/bin"));
            env::split_paths(path)
                .map(|d| CString::new(d.join(program).as_os_str().as_bytes()))
                .collect::<std::result::Result<Vec<_>, _>>()?
        };
        let envp = vars
            .into_iter()
            .map(|(mut key, value)| {
                key.push("=");
                key.push(value);
                CString::new(key.as_bytes())
            })
            .collect::<std::result::Result<Vec<_>, _>>()?;
        // All allocations precede fork. The owned strings remain live until
        // execve replaces the image or returns an error to Command::spawn.
        let addresses = |v: &[CString]| {
            v.iter()
                .map(|s| s.as_ptr().expose_provenance())
                .chain([0])
                .collect::<Vec<_>>()
        };
        let argv = addresses(&args);
        let environ = addresses(&envp);
        // SAFETY: Unix pointer-sized addresses refer to immutable, owned C
        // strings. Both lists are null-terminated. Only execve and errno
        // inspection run after fork. Never fall through to execvp.
        unsafe {
            cmd.process_group(0).pre_exec(move || {
                let _keep_alive = (&args, &envp);
                let mut failure = libc::ENOENT;
                for path in &paths {
                    libc::execve(path.as_ptr(), argv.as_ptr().cast(), environ.as_ptr().cast());
                    let error = io::Error::last_os_error();
                    match error.raw_os_error() {
                        Some(libc::ENOENT | libc::ENOTDIR) => (),
                        Some(libc::EACCES) => failure = libc::EACCES,
                        _ => return Err(error),
                    }
                }
                Err(io::Error::from_raw_os_error(failure))
            });
        }
        cmd.spawn()
    }

    #[cfg(target_os = "macos")]
    fn only_leader(pid: i32) -> bool {
        const PROC_PGRP_ONLY: u32 = 2;
        let mut members = [0i32; 2];
        // SAFETY: libproc writes at most the size of this two-pid buffer.
        let bytes = unsafe {
            libc::proc_listpids(
                PROC_PGRP_ONLY,
                pid as u32,
                members.as_mut_ptr().cast(),
                std::mem::size_of_val(&members) as i32,
            )
        };
        bytes == std::mem::size_of::<i32>() as i32 && members[0] == pid
    }

    pub(crate) fn group_exited(child: &std::process::Child) -> io::Result<bool> {
        use rustix::process::{Pid, WaitId, WaitIdOptions};
        let flags = WaitIdOptions::EXITED | WaitIdOptions::NOHANG | WaitIdOptions::NOWAIT;
        match rustix::process::waitid(WaitId::Pid(Pid::from_child(child)), flags) {
            Ok(value) => Ok(value.is_some()),
            Err(rustix::io::Errno::INTR) => Ok(false),
            Err(e) => Err(e.into()),
        }
    }

    // Only for an unreaped leader spawned in its own process group.
    pub(crate) fn finish_group(child: &mut std::process::Child) -> io::Result<ExitStatus> {
        use rustix::io::Errno;
        use rustix::process::{Pid, Signal};
        let pid = Pid::from_child(child);
        let Err(error) = rustix::process::kill_process_group(pid, Signal::KILL) else {
            return child.wait();
        };
        // Darwin can report EPERM for a group containing only its zombie
        // leader. Observe both facts before reaping it and releasing the PID.
        let denied = error == Errno::PERM;
        #[cfg(target_os = "macos")]
        let alone = denied && only_leader(child.id() as i32);
        #[cfg(not(target_os = "macos"))]
        let alone = false;
        let exited = alone && matches!(group_exited(child), Ok(true));
        if !exited {
            // Even ESRCH for the group does not rule out a live leader.
            let _ = child.kill();
        }
        let status = child.wait()?;
        if super::benign_stop_error(error == Errno::SRCH, denied, alone, exited) {
            Ok(status)
        } else {
            Err(error.into())
        }
    }
}
