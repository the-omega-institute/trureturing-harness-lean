//! Prepare the pinned Archive imports and stream one ordinary Inspector build.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// Keep one byte past the transcript limit. The full stream, including this
// byte and all subsequent diagnostics, is still delivered to the runner.
#[cfg_attr(verus_keep_ghost, verus_spec(take => ensures
    take <= received,
    stored <= 2097153 ==> stored + take ==
        if stored + received <= 2097153 { stored + received } else { 2097153int },
    stored >= 2097153 ==> take == 0,
))]
fn capture(stored: usize, received: usize) -> usize {
    let maximum = 2 * 1024 * 1024 + 1;
    if stored >= maximum {
        0
    } else {
        received.min(maximum - stored)
    }
}

enum Verdict {
    Built,
    Miss,
    Failed,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires classify.requires(()),
    ensures
        result is Built <==> success,
        result is Miss ==> !success && bytes <= 2097152 && classify.ensures((), true),
        result is Failed ==> !success && (bytes > 2097152 || classify.ensures((), false)),
))]
fn verdict(success: bool, bytes: usize, classify: impl FnOnce() -> bool) -> Verdict {
    if success {
        Verdict::Built
    } else if bytes <= 2 * 1024 * 1024 && classify() {
        Verdict::Miss
    } else {
        Verdict::Failed
    }
}

#[cfg(any(test, verus_keep_ghost))]
mod tests;

#[cfg(not(verus_keep_ghost))]
pub(super) use native::{materialize, prepare};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::super::{
        lane_restore::archive,
        publish_progress::{line, write_checked, Progress},
        publish_ready::Inspection,
        reuse::{Names, Result},
    };
    use super::{capture, verdict, Verdict};
    use crate::{
        child,
        child_group::{finish_group, group_exited, spawn_group},
        observer_io::wire_json,
        prebuilt,
        report_shard::InstallMask,
    };
    use rustix::{
        fs::{fcntl_setfl, OFlags},
        process::{kill_process_group, Pid, Signal},
    };
    use serde_json::Value;
    use std::{
        collections::BTreeSet,
        io::{self, PipeReader, Read, Seek, Write},
        os::fd::AsRawFd,
        path::Path,
        process::{Child, Command, ExitStatus},
        thread,
        time::{Duration, Instant},
    };

    pub(in crate::report_cache) fn prepare(
        root: &Path,
        dependencies: &Names,
        external: Option<&Value>,
    ) -> Result<()> {
        prepare_with(root, dependencies, external, |command| {
            let mask = InstallMask::block()?;
            mask.restore_in_child(command);
            child::group_status(command, || mask.check())
        })
    }

    // Only the transitive inputs of ready reports were passed to the old
    // project_imports reader. Never build unrelated Archive modules.
    pub(super) fn prepare_with(
        root: &Path,
        dependencies: &Names,
        external: Option<&Value>,
        run: impl FnOnce(&mut Command) -> Result<ExitStatus>,
    ) -> Result<()> {
        if dependencies.is_empty() || !root.join(".lake/packages/mathlib/Archive").is_dir() {
            return Ok(());
        }
        let rows = external.ok_or("missing external imports from the pinned Report planner")?;
        let mut imports = BTreeSet::new();
        for name in dependencies {
            for item in rows[name]
                .as_array()
                .ok_or("incomplete external Report imports")?
            {
                let module = item.as_str().ok_or("invalid external Report import")?;
                if archive(module.as_bytes()) {
                    imports.insert(module);
                }
            }
        }
        if imports.is_empty() {
            return Ok(());
        }
        let modules: Vec<_> = imports.into_iter().collect();
        line(&format!(
            "Preparing pinned Mathlib report inputs: {}",
            modules.join(", ")
        ))?;
        let mut command = Command::new("lake");
        command
            .current_dir(root)
            .args(["-d", "tools/lean-inspector-reg", "--no-cache", "build"])
            .args(
                modules
                    .iter()
                    .map(|name| format!("@mathlib/+{name}:leanArts")),
            );
        let status = run(&mut command)?;
        if !status.success() {
            return Err(format!("preparing pinned Mathlib Report inputs failed: {status}").into());
        }
        Ok(())
    }

    // Keep json.dumps ordering, spaces and ensure_ascii for historical workers.
    fn request(reports: &Names, inputs: &Names) -> Result<String> {
        let array = |names: &Names| -> Result<String> {
            Ok(names
                .iter()
                .map(wire_json)
                .collect::<Result<Vec<_>>>()?
                .join(", "))
        };
        Ok(format!(
            r#"{{"reports": [{}], "inputs": [{}]}}"#,
            array(reports)?,
            array(inputs)?
        ))
    }

    // Keep an incomplete final scalar across reads. Invalid bytes that already
    // have a known length must be replaced immediately, even before EOF.
    #[derive(Default)]
    pub(super) struct Transcript {
        diagnostic: Vec<u8>,
        pending: Vec<u8>,
    }

    impl Transcript {
        pub(super) fn chunk(
            &mut self,
            bytes: &[u8],
            emit: impl FnOnce(&[u8]) -> Result<()>,
        ) -> Result<()> {
            self.diagnostic
                .extend_from_slice(&bytes[..capture(self.diagnostic.len(), bytes.len())]);
            self.pending.extend_from_slice(bytes);
            // Only the last three bytes can begin an incomplete scalar.
            let mut offset = self.pending.len();
            if !bytes.is_empty() {
                for start in (offset.saturating_sub(3)..offset).rev() {
                    let tail = &self.pending[start..];
                    // Python's incremental decoder waits for a third
                    // byte before replacing a surrogate prefix.
                    if matches!(tail, [0xed, 0xa0..=0xbf])
                        || std::str::from_utf8(tail).is_err_and(|e| e.error_len().is_none())
                    {
                        offset = start;
                        break;
                    }
                }
            }
            if offset > 0 {
                emit(String::from_utf8_lossy(&self.pending[..offset]).as_bytes())?;
                self.pending.drain(..offset);
            }
            Ok(())
        }

        pub(super) fn outcome(self, status: ExitStatus) -> Result<Inspection> {
            let result = verdict(status.success(), self.diagnostic.len(), || {
                let text = String::from_utf8_lossy(&self.diagnostic);
                prebuilt::classify(Value::String(text.into_owned()))
                    .as_array()
                    .is_some_and(|names| !names.is_empty())
            });
            match result {
                Verdict::Built => Ok(Inspection::Built),
                Verdict::Miss => Ok(Inspection::PrebuiltMiss),
                Verdict::Failed => Err(format!("Report Inspector failed: {status}").into()),
            }
        }
    }

    // Keep the original writer and all its helpers under one unreaped leader.
    // The writer owns a nested Lake group and needs time to release its
    // request file. Its outer source worker grants one second on cancellation.
    fn cancel(child: &mut Child, mask: &InstallMask, reader: &mut PipeReader) -> io::Result<()> {
        let pid = Pid::from_child(child);
        let signal = mask.pending().ok().flatten().unwrap_or(Signal::TERM);
        let _ = kill_process_group(pid, signal);
        let _ = kill_process_group(pid, Signal::CONT);
        let until = Instant::now() + Duration::from_millis(500);
        let mut buffer = [0u8; 64 * 1024];
        while Instant::now() < until {
            let exited = match group_exited(child) {
                Ok(done) => done,
                Err(e) if e.raw_os_error() == Some(libc::ECHILD) => return Err(e),
                Err(_) => break,
            };
            // A historical script can exit while its shard proxy is still
            // settling Lake. Drain final diagnostics without blocking again
            // on the stopped runner. Keep the grace period until both close.
            match reader.read(&mut buffer) {
                Ok(0) if exited => break,
                Ok(0) | Err(_) => thread::sleep(Duration::from_millis(2)),
                Ok(_) => (),
            }
        }
        finish_group(child)?;
        Ok(())
    }

    fn transfer(
        reader: &mut PipeReader,
        transcript: &mut Transcript,
        mask: &InstallMask,
        emit: &mut impl FnMut(&[u8], &InstallMask) -> Result<()>,
    ) -> Result<bool> {
        let mut fd = libc::pollfd {
            fd: reader.as_raw_fd(),
            events: libc::POLLIN,
            revents: 0,
        };
        // SAFETY: a single initialized pollfd borrows the reader until return.
        match unsafe { libc::poll(&mut fd, 1, 20) } {
            -1 => return Err(io::Error::last_os_error().into()),
            0 => return Ok(false),
            _ => (),
        }
        let mut data = [0u8; 64 * 1024];
        let count = match reader.read(&mut data) {
            Ok(n) => n,
            Err(e) if e.kind() == io::ErrorKind::WouldBlock => return Ok(false),
            Err(e) => return Err(e.into()),
        };
        transcript.chunk(&data[..count], |bytes| emit(bytes, mask))?;
        Ok(count == 0)
    }

    pub(super) fn run(
        root: &Path,
        mut command: Command,
        reports: &Names,
        inputs: &Names,
        mut emit: impl FnMut(&[u8], &InstallMask) -> Result<()>,
    ) -> Result<Inspection> {
        let mask = InstallMask::block()?;
        let mut input = tempfile::tempfile()?;
        input.write_all(request(reports, inputs)?.as_bytes())?;
        input.rewind()?;
        let (mut reader, writer) = io::pipe()?;
        fcntl_setfl(&reader, OFlags::NONBLOCK)?;
        command
            .current_dir(root)
            .stdin(input)
            .stdout(writer.try_clone()?)
            .stderr(writer);
        mask.restore_in_child(&mut command);
        mask.check()?;
        let mut child = spawn_group(&mut command)?;
        drop(command);
        let mut transcript = Transcript::default();
        let mut eof = false;
        let observed = loop {
            if let Err(e) = mask.check() {
                break Err(e.into());
            }
            match group_exited(&child) {
                Ok(true) => break Ok(()),
                Ok(false) => (),
                // Never signal a recycled group if the leader is no longer ours.
                Err(e) if e.raw_os_error() == Some(libc::ECHILD) => return Err(e.into()),
                Err(e) => break Err(e.into()),
            }
            if eof {
                thread::sleep(Duration::from_millis(5));
            } else {
                match transfer(&mut reader, &mut transcript, &mask, &mut emit) {
                    Ok(done) => eof = done,
                    Err(e) => break Err(e),
                }
            }
        };
        if let Err(error) = observed {
            cancel(&mut child, &mask, &mut reader)?;
            return Err(error);
        }
        let status = finish_group(&mut child)?;
        while !eof {
            mask.check()?;
            eof = transfer(&mut reader, &mut transcript, &mask, &mut emit)?;
        }
        mask.check()?;
        transcript.outcome(status)
    }

    pub(in crate::report_cache) fn materialize(
        root: &Path,
        command: Command,
        reports: &Names,
        inputs: &Names,
        progress: &Progress,
    ) -> Result<Inspection> {
        let guard = progress.inspection(root, reports, inputs.len())?;
        let verdict = run(root, command, reports, inputs, write_checked)?;
        if matches!(verdict, Inspection::Built) {
            guard.complete()?;
        }
        Ok(verdict)
    }
}
