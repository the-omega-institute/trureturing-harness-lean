#[cfg(not(verus_keep_ghost))]
pub fn output_until(
    command: &mut std::process::Command,
    until: std::time::Instant,
) -> Result<std::process::Output, Box<dyn std::error::Error>> {
    use rustix::process::{Pid, Signal, kill_process_group};
    use std::io::Read;
    use std::os::unix::process::CommandExt;
    use std::process::{Output, Stdio};
    use std::time::{Duration, Instant};
    if Instant::now() >= until {
        return Err("Release operation deadline exhausted".into());
    }
    let mut child = command
        .process_group(0)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    fn drain(
        mut reader: impl Read + Send + 'static,
    ) -> std::thread::JoinHandle<std::io::Result<Vec<u8>>> {
        std::thread::spawn(move || {
            let mut bytes = Vec::new();
            reader.read_to_end(&mut bytes).map(|_| bytes)
        })
    }
    let stdout = drain(child.stdout.take().expect("piped stdout"));
    let stderr = drain(child.stderr.take().expect("piped stderr"));
    loop {
        // Retain the group leader until stdout closes. A helper can
        // inherit the pipe and outlive gh, even after gh has exited.
        let status = if stdout.is_finished() && stderr.is_finished() {
            child.try_wait()?
        } else {
            None
        };
        if let Some(status) = status {
            return Ok(Output {
                status,
                stdout: stdout
                    .join()
                    .map_err(|_| "Release stdout reader failed")??,
                stderr: stderr
                    .join()
                    .map_err(|_| "Release stderr reader failed")??,
            });
        }
        if Instant::now() >= until {
            let _ = kill_process_group(Pid::from_child(&child), Signal::KILL);
            let _ = child.kill();
            child.wait()?;
            return Err("Release operation deadline exhausted".into());
        }
        std::thread::sleep(Duration::from_millis(1));
    }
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
