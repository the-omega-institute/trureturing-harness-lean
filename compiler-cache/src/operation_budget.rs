#[cfg(not(verus_keep_ghost))]
pub fn output_until(
    command: &mut std::process::Command,
    until: std::time::Instant,
) -> Result<std::process::Output, Box<dyn std::error::Error>> {
    const TIMEOUT: &str = "Release operation deadline exhausted";
    if std::time::Instant::now() >= until {
        return Err(TIMEOUT.into());
    }
    let (output, stopped) = capture(command, |_, complete| {
        !complete && std::time::Instant::now() >= until
    })?;
    if stopped {
        return Err(TIMEOUT.into());
    }
    Ok(output)
}

// A group leader can exit successfully while a helper still holds a pipe.
// Keep it unreaped until both EOFs, and report forced stops separately from
// the exit status. Only the caller decides which diagnostics may be exposed.
#[cfg(not(verus_keep_ghost))]
pub fn capture(
    command: &mut std::process::Command,
    stop: impl FnMut(std::time::Instant, bool) -> bool,
) -> std::io::Result<(std::process::Output, bool)> {
    capture_inner(command, None, stop)
}

// A compiler observer can own a separate GitHub process group. On cancellation
// let the observer finish that group before reaping the observer itself.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn compiler_output(
    command: &mut std::process::Command,
    request: &[u8],
) -> std::io::Result<std::process::Output> {
    capture_inner(command, Some(request), |_, _| false).map(|(output, _)| output)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (compiler && !completed),
))]
fn notify_observer(compiler: bool, completed: bool) -> bool {
    compiler && !completed
}

#[cfg(not(verus_keep_ghost))]
fn capture_inner(
    command: &mut std::process::Command,
    compiler_request: Option<&[u8]>,
    mut stop: impl FnMut(std::time::Instant, bool) -> bool,
) -> std::io::Result<(std::process::Output, bool)> {
    use crate::child_group;
    use rustix::fs::OFlags;
    use std::io::{ErrorKind, Read, Write};
    use std::os::unix::process::CommandExt;
    use std::process::{Output, Stdio};
    use std::time::{Duration, Instant};

    let mask = child_group::InterruptMask::block()?;
    mask.check()?;
    mask.restore_in_child(command);
    let mut request = compiler_request.unwrap_or_default();
    let mut child = command
        .process_group(0)
        .stdin(if request.is_empty() {
            Stdio::null()
        } else {
            Stdio::piped()
        })
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    let start = Instant::now();
    let mut sent = Ok(());
    let mut cancellation = None;
    let mut stdout = Vec::new();
    let mut stderr = Vec::new();
    let result: std::io::Result<_> = (|| {
        let mut input = child.stdin.take();
        if let Some(pipe) = &input {
            rustix::fs::fcntl_setfl(pipe, OFlags::NONBLOCK)?;
        }
        let mut out = child.stdout.take().expect("piped stdout");
        let mut err = child.stderr.take().expect("piped stderr");
        rustix::fs::fcntl_setfl(&out, OFlags::NONBLOCK)?;
        rustix::fs::fcntl_setfl(&err, OFlags::NONBLOCK)?;
        // Read one chunk per pipe per turn. Neither continuous output nor a
        // writer holding an inherited descriptor can block the stop check.
        let mut buffer = [0; 32768];
        let mut read = |pipe: &mut dyn Read, bytes: &mut Vec<u8>| -> std::io::Result<bool> {
            match pipe.read(&mut buffer) {
                Ok(0) => return Ok(true),
                Ok(n) => bytes.extend_from_slice(&buffer[..n]),
                Err(e) if matches!(e.kind(), ErrorKind::WouldBlock | ErrorKind::Interrupted) => {}
                Err(e) => return Err(e),
            }
            Ok(false)
        };
        loop {
            if let Some(signal) = mask.pending()? {
                cancellation = Some(signal);
                return Err(ErrorKind::Interrupted.into());
            }
            let sizes = (stdout.len(), stderr.len(), request.len());
            if let Some(pipe) = &mut input {
                match pipe.write(request) {
                    Ok(0) => sent = Err(ErrorKind::WriteZero.into()),
                    Ok(n) => request = &request[n..],
                    Err(e)
                        if matches!(e.kind(), ErrorKind::WouldBlock | ErrorKind::Interrupted) => {}
                    Err(e) => sent = Err(e),
                }
                if request.is_empty() || sent.is_err() {
                    input = None;
                }
            }
            let out_done = read(&mut out, &mut stdout)?;
            let err_done = read(&mut err, &mut stderr)?;
            // Observe exit without freeing the group ID. A stop concurrent
            // with both EOFs must still clean up helpers that closed stdio.
            let complete = out_done && err_done && child_group::group_exited(&child)?;
            if stop(start, complete) {
                return Ok(true);
            }
            if complete {
                return Ok(false);
            }
            if sizes == (stdout.len(), stderr.len(), request.len()) {
                std::thread::sleep(Duration::from_millis(1));
            }
        }
    })();
    // ECHILD means the group leader is no longer ours to signal.
    match result {
        Err(error) if error.raw_os_error() == Some(libc::ECHILD) => return Err(error),
        _ => {}
    }
    if notify_observer(compiler_request.is_some(), matches!(result, Ok(false))) {
        use rustix::process::{Pid, Signal};
        let pid = Pid::from_child(&child);
        // The observer can inherit an ignored TERM while INT is enabled.
        // Resume a stopped observer so it can reap its private request group.
        let signal = cancellation.unwrap_or(Signal::TERM);
        let _ = rustix::process::kill_process_group(pid, signal);
        let _ = rustix::process::kill_process_group(pid, Signal::CONT);
        let deadline = Instant::now() + Duration::from_secs(2);
        while Instant::now() < deadline {
            match child_group::group_exited(&child) {
                Ok(false) => std::thread::sleep(Duration::from_millis(1)),
                Err(e) if e.raw_os_error() == Some(libc::ECHILD) => return Err(e),
                _ => break,
            }
        }
    }
    let status = child_group::finish_group(&mut child)?;
    let stopped = result?;
    mask.check()?;
    if status.success() {
        sent?;
        if !request.is_empty() {
            return Err(ErrorKind::WriteZero.into());
        }
    }
    Ok((
        Output {
            status,
            stdout,
            stderr,
        },
        stopped,
    ))
}

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
    pub open spec fn timeout_prefix(bytes: Seq<u8>, count: nat) -> Option<int>
        decreases count,
    {
        if count == 0 {
            Some(0)
        } else {
            let digit = bytes[count as int - 1] as int - 48;
            match timeout_prefix(bytes, (count - 1) as nat) {
                Some(previous) if 0 <= digit <= 9 && previous * 10 + digit <= 21600 =>
                    Some(previous * 10 + digit),
                _ => None,
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result is Some ==> 1 <= result->Some_0 <= 21600,
    match raw {
        None => result == Some(1800u32),
        Some(bytes) => match timeout_prefix(bytes@, bytes.len() as nat) {
            Some(seconds) if seconds > 0 =>
                result is Some && result->Some_0 as int == seconds,
            _ => result is None,
        },
    },
))]
pub fn operation_timeout(raw: Option<&[u8]>) -> Option<u32> {
    let Some(bytes) = raw else {
        return Some(1800);
    };
    let mut i = 0;
    let mut parsed = Some(0u32);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= bytes.len(),
            parsed is Some ==> parsed->Some_0 <= 21600,
            (parsed is Some) == (timeout_prefix(bytes@, i as nat) is Some),
            parsed is Some ==> parsed->Some_0 as int == timeout_prefix(bytes@, i as nat)->Some_0,
        decreases bytes.len() - i,
    ))]
    while i < bytes.len() {
        let digit = bytes[i];
        parsed = match parsed {
            Some(previous) if 48 <= digit && digit <= 57 => {
                let seconds = previous * 10 + (digit - 48) as u32;
                if seconds <= 21600 {
                    Some(seconds)
                } else {
                    None
                }
            }
            _ => None,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal_with_fuel(timeout_prefix, 2);
            assert((i + 1) - 1 == i);
        }
        i += 1;
    }
    match parsed {
        Some(0) => None,
        _ => parsed,
    }
}
