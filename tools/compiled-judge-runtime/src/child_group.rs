//! Launch Lake in a private process group. Observe exit without reaping
//! the leader so the group remains ours until its helpers are stopped.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// A permission error alone never proves that a process group is empty.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (absent || (denied && alone && exited)),
))]
fn benign_stop_error(absent: bool, denied: bool, alone: bool, exited: bool) -> bool {
    absent || (denied && alone && exited)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{finish_group, group_exited, spawn_group};

#[cfg(not(verus_keep_ghost))]
mod native {
    use std::env;
    use std::ffi::{OsStr, OsString};
    use std::io;
    use std::os::unix::ffi::OsStrExt;
    use std::os::unix::process::CommandExt;
    use std::path::Path;
    use std::process::{Command, ExitStatus};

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
        use rustix::process::{waitid, Pid, WaitId, WaitIdOptions};
        let flags = WaitIdOptions::EXITED | WaitIdOptions::NOHANG | WaitIdOptions::NOWAIT;
        match waitid(WaitId::Pid(Pid::from_child(child)), flags) {
            Ok(value) => Ok(value.is_some()),
            Err(rustix::io::Errno::INTR) => Ok(false),
            Err(e) => Err(e.into()),
        }
    }

    // Only for an unreaped group leader returned by spawn_group.
    pub(crate) fn finish_group(child: &mut std::process::Child) -> io::Result<ExitStatus> {
        use rustix::io::Errno;
        use rustix::process::{kill_process_group, Pid, Signal};
        let pid = Pid::from_child(child);
        let Err(error) = kill_process_group(pid, Signal::KILL) else {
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
