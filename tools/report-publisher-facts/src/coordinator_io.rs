//! Process and Release lifetimes owned by one protected Report coordinator.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> !extra && (finished == !session) && (!session || (newline && !cr)),
))]
fn framed(session: bool, finished: bool, newline: bool, cr: bool, extra: bool) -> bool {
    !extra && finished != session && (!session || (newline && !cr))
}

// The Inspector drains for at most 500 ms. Source workers through #1305
// force-stop the supervisor after one second, including on script launch.
// Keep the final quarter second for reaping and releasing the scratch tree.
#[cfg_attr(verus_keep_ghost, verus_spec(ms => ensures
    ordinary ==> 500 < ms < 1000,
    !ordinary ==> ms == 5000,
))]
fn cleanup_ms(ordinary: bool) -> u64 {
    if ordinary {
        750
    } else {
        5000
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{action, supervised, Readers, Remote};

#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::{
        child_group::{self, InterruptMask},
        coordinator_inputs::Releases,
        coordinator_wave::Exchange,
        owner_layout,
        report_cache::{self, physical::Physical},
        supervisor::Retryable,
    };
    use rustix::{
        fs::{fcntl_setfl, OFlags},
        process::{kill_process_group, Pid, Signal},
    };
    use serde::Deserialize;
    use serde_json::{
        value::{to_raw_value, RawValue},
        Value,
    };
    use std::{
        collections::BTreeMap,
        env,
        io::{self, ErrorKind, Read, Write},
        os::unix::process::CommandExt,
        process::{Child, Command, Stdio},
        sync::mpsc,
        thread,
        time::{Duration, Instant},
    };

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    const PAUSE: Duration = Duration::from_millis(5);

    // Do not reap the leader until its whole process group has stopped.
    struct Pipe {
        child: Option<Child>,
        until: Option<Instant>,
        grace: Duration,
    }

    impl Drop for Pipe {
        fn drop(&mut self) {
            self.stop(|| false);
        }
    }

    impl Pipe {
        fn stop(&mut self, mut draining: impl FnMut() -> bool) {
            if let Some(mut child) = self.child.take() {
                let pid = Pid::from_child(&child);
                let _ = kill_process_group(pid, Signal::TERM);
                // A stopped reader must resume to reap its private request group.
                let _ = kill_process_group(pid, Signal::CONT);
                let until = Instant::now() + self.grace;
                // A historical launcher may exit before its supervised
                // publisher. Let that publisher reap its own groups and
                // release the stage while it still holds the output pipe.
                while Instant::now() < until {
                    if !draining() && !matches!(child_group::group_exited(&child), Ok(false)) {
                        break;
                    }
                    thread::sleep(PAUSE);
                }
                let _ = child_group::finish_group(&mut child);
            }
        }
    }

    // A runner may stop reading at any point. Keep the child's pipe open
    // through TERM so its cleanup can still flush diagnostics. The outer
    // action also needs time to reap a nested five-second supervisor.
    pub(crate) fn action(
        mask: &InterruptMask,
        cmd: &mut Command,
        label: &str,
        capture: bool,
    ) -> Result<Vec<u8>> {
        mask.check()?;
        mask.restore_in_child(cmd);
        let mut pipe = Pipe {
            child: Some(child_group::spawn_group(cmd.stdout(Stdio::piped()))?),
            until: None,
            grace: Duration::from_secs(6),
        };
        let mut reader = pipe
            .child
            .as_mut()
            .and_then(|c| c.stdout.take())
            .ok_or("missing Report action stdout")?;
        fcntl_setfl(&reader, OFlags::NONBLOCK)?;
        let mut block = [0; 65536];
        let mut bytes = Vec::new();
        let result = (|| -> Result<()> {
            let mut exit = Ok(());
            loop {
                mask.check()?;
                match reader.read(&mut block) {
                    Ok(0) => break,
                    Ok(n) if !capture => report_cache::write_checked(&block[..n], mask)?,
                    Ok(n) if bytes.len() + n <= 1024 * 1024 => bytes.extend_from_slice(&block[..n]),
                    Ok(_) => return Err("Report action reply too large".into()),
                    Err(e) if e.kind() == ErrorKind::Interrupted => (),
                    Err(e) if e.kind() == ErrorKind::WouldBlock => {
                        if pipe.child.is_none() {
                            break;
                        }
                        if pipe.exited()? {
                            // A descendant may retain stdout. Reap the group,
                            // then drain even a failing leader's last write.
                            exit = pipe.finish_action(mask, label);
                            if pipe.child.is_some() {
                                return exit;
                            }
                            continue;
                        }
                        thread::sleep(PAUSE);
                    }
                    Err(e) => return Err(e.into()),
                }
            }
            if pipe.child.is_some() {
                pipe.finish_action(mask, label)?;
            }
            exit?;
            Ok(mask.check()?)
        })();
        if result.is_err() {
            pipe.stop(|| match reader.read(&mut block) {
                Ok(n) => n != 0,
                Err(e) => matches!(e.kind(), ErrorKind::WouldBlock | ErrorKind::Interrupted),
            });
        }
        result?;
        Ok(bytes)
    }

    // Stream the worker's diagnostics directly. Its group must stop before
    // the enclosing source launcher can kill this supervisor.
    pub(crate) fn supervised(mask: &InterruptMask, cmd: &mut Command, verb: &str) -> Result<()> {
        mask.check()?;
        mask.restore_in_child(cmd);
        // A legacy finalizer inherits the plan the launcher opened on stdin.
        if verb != "report-final-lane" {
            cmd.stdin(Stdio::null());
        }
        let child = cmd.process_group(0).spawn()?;
        let mut pipe = Pipe {
            child: Some(child),
            until: None,
            grace: Duration::from_millis(super::cleanup_ms(verb == "report-publish")),
        };
        pipe.finish(mask, verb)?;
        mask.check()?;
        Ok(())
    }

    impl Pipe {
        fn start(mask: &InterruptMask, cmd: &mut Command, until: Option<Instant>) -> Result<Self> {
            mask.check()?;
            mask.restore_in_child(cmd);
            let child = cmd
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .process_group(0)
                .spawn()?;
            let pipe = Self {
                child: Some(child),
                until,
                grace: Duration::from_millis(super::cleanup_ms(false)),
            };
            let child = pipe.child.as_ref().unwrap();
            fcntl_setfl(child.stdin.as_ref().unwrap(), OFlags::NONBLOCK)?;
            fcntl_setfl(child.stdout.as_ref().unwrap(), OFlags::NONBLOCK)?;
            Ok(pipe)
        }

        fn check(&self, mask: &InterruptMask) -> io::Result<()> {
            mask.check()?;
            if self
                .until
                .is_some_and(|deadline| Instant::now() >= deadline)
            {
                return Err(ErrorKind::TimedOut.into());
            }
            Ok(())
        }

        fn exited(&mut self) -> io::Result<bool> {
            let child = self
                .child
                .as_ref()
                .ok_or_else(|| io::Error::other("missing Report child"))?;
            let result = child_group::group_exited(child);
            if matches!(&result, Err(e) if e.raw_os_error() == Some(libc::ECHILD)) {
                // We no longer own this process group.
                self.child.take();
            }
            result
        }

        fn wait(&mut self, mask: &InterruptMask) -> Result<std::process::ExitStatus> {
            loop {
                self.check(mask)?;
                if self.exited()? {
                    break;
                }
                thread::sleep(PAUSE);
            }
            Ok(child_group::finish_group(&mut self.child.take().unwrap())?)
        }

        // Match the runner's numeric child status. A signal has no exit code.
        fn finish_action(&mut self, mask: &InterruptMask, label: &str) -> Result<()> {
            let status = self.wait(mask)?;
            if !status.success() {
                let code = status
                    .code()
                    .map_or_else(|| "null".into(), |n| n.to_string());
                return Err(format!("{label} exited with {code}").into());
            }
            Ok(())
        }

        fn finish(&mut self, mask: &InterruptMask, verb: &str) -> Result<()> {
            let status = self.wait(mask)?;
            if !status.success() {
                return Err(format!("{verb} exited with {status}").into());
            }
            Ok(())
        }

        fn send(&mut self, mask: &InterruptMask, verb: &str, mut payload: &[u8]) -> Result<()> {
            while !payload.is_empty() {
                self.check(mask)?;
                match self
                    .child
                    .as_mut()
                    .unwrap()
                    .stdin
                    .as_mut()
                    .unwrap()
                    .write(payload)
                {
                    Ok(0) => return Err(io::Error::from(ErrorKind::WriteZero).into()),
                    Ok(n) => payload = &payload[n..],
                    Err(e) if e.kind() == ErrorKind::WouldBlock => thread::sleep(PAUSE),
                    Err(e) if e.kind() == ErrorKind::Interrupted => continue,
                    Err(e) if e.kind() == ErrorKind::BrokenPipe => {
                        // A failed reader can exit between requests. Preserve its
                        // status even when the first indication is a write error.
                        self.read(mask, verb, false)?;
                        return Err(e.into());
                    }
                    Err(e) => return Err(e.into()),
                }
            }
            Ok(())
        }

        fn read(&mut self, mask: &InterruptMask, verb: &str, session: bool) -> Result<Vec<u8>> {
            if !session {
                self.child.as_mut().unwrap().stdin.take();
            }
            let mut bytes = Vec::new();
            let mut buffer = [0u8; 65536];
            loop {
                self.check(mask)?;
                let child = self.child.as_mut().unwrap();
                match child.stdout.as_mut().unwrap().read(&mut buffer) {
                    Ok(0) => {
                        self.finish(mask, verb)?;
                        break;
                    }
                    Ok(n) => {
                        bytes.extend_from_slice(&buffer[..n]);
                        if session && buffer[..n].contains(&b'\n') {
                            break;
                        }
                    }
                    Err(e) if e.kind() == ErrorKind::WouldBlock => thread::sleep(PAUSE),
                    Err(e) if e.kind() == ErrorKind::Interrupted => continue,
                    Err(e) => return Err(e.into()),
                }
            }
            let end = bytes.iter().position(|c| *c == b'\n');
            if !super::framed(
                session,
                self.child.is_none(),
                end.is_some(),
                bytes.contains(&b'\r'),
                session && end.is_some_and(|pos| pos + 1 != bytes.len()),
            ) {
                return Err(format!("missing or invalid {verb} response").into());
            }
            Ok(bytes)
        }
    }

    // Preserve the ordered catalog and any unconsumed deep owner extensions.
    // The coordinator inspects a projection but the next writer receives the original.
    fn encode(
        input: &Value,
        branch: &str,
        key: &str,
        original: Option<&RawValue>,
    ) -> Result<Vec<u8>> {
        let Some(raw) = original else {
            return Ok(serde_json::to_vec(input)?);
        };
        fn substitute(row: &Value, key: &str, raw: &RawValue) -> Result<Box<RawValue>> {
            let mut map = BTreeMap::new();
            for (name, value) in row.as_object().ok_or("invalid publisher request")? {
                let v = if name == key {
                    raw.to_owned()
                } else {
                    to_raw_value(value)?
                };
                map.insert(name, v);
            }
            if !map.contains_key(&key.to_owned()) {
                return Err("missing previous publisher state".into());
            }
            Ok(to_raw_value(&map)?)
        }
        let sub = substitute(&input[branch], key, raw)?;
        Ok(substitute(input, branch, &sub)?.get().as_bytes().to_vec())
    }

    pub(crate) struct Readers<'a> {
        pub(crate) mask: &'a InterruptMask,
        deadline: u64,
        program: std::path::PathBuf,
        sessions: BTreeMap<String, Pipe>,
        owner: Option<Box<RawValue>>,
        catalog: Option<Box<RawValue>>,
    }

    impl<'a> Readers<'a> {
        pub(crate) fn new(mask: &'a InterruptMask, deadline: u64) -> Result<Self> {
            Ok(Self {
                mask,
                deadline,
                program: env::current_exe()?,
                sessions: BTreeMap::new(),
                owner: None,
                catalog: None,
            })
        }
        pub(crate) fn start(&mut self, verb: &str) -> Result<()> {
            if !self.sessions.contains_key(verb) {
                let cmd = &mut Command::new(&self.program);
                self.sessions.insert(
                    verb.to_owned(),
                    Pipe::start(self.mask, cmd.arg(verb), None)?,
                );
            }
            Ok(())
        }
        pub(crate) fn finish(mut self) -> Result<()> {
            for verb in [
                "report-compiler-session",
                "report-inherited-compilers",
                "report-compiler-inventory",
                "report-wave-evidence",
                "report-cache-listing",
                "report-ensure-owners",
            ] {
                if let Some(mut pipe) = self.sessions.remove(verb) {
                    if !pipe.read(self.mask, verb, false)?.is_empty() {
                        return Err(format!("unexpected output after {verb} response").into());
                    }
                }
            }
            Ok(())
        }
        pub(crate) fn quota(&self) -> Result<Value> {
            let mut command = crate::report_submit::quota_command();
            let mut pipe = Pipe::start(
                self.mask,
                &mut command,
                Some(Instant::now() + Duration::from_secs(30)),
            )?;
            Ok(serde_json::from_slice(&pipe.read(
                self.mask,
                "gh api rate_limit",
                false,
            )?)?)
        }
        pub(crate) fn checkout_git(
            &self,
            root: &std::path::Path,
            args: &[&str],
        ) -> io::Result<Vec<u8>> {
            Pipe::start(
                self.mask,
                Command::new("git").current_dir(root).args(args),
                None,
            )
            .and_then(|mut pipe| pipe.read(self.mask, "git", false))
            .map_err(|error| match error.downcast::<io::Error>() {
                Ok(error) => *error,
                Err(error) => io::Error::other(error.to_string()),
            })
        }
        fn single(&mut self, verb: &str, input: &Value) -> Result<Value> {
            let bytes = match verb {
                "report-dispatch-batch" => {
                    encode(input, "execution", "layout", self.owner.as_deref())?
                }
                "report-publish-catalog" => {
                    encode(input, "state", "catalog", self.catalog.as_deref())?
                }
                _ => serde_json::to_vec(input)?,
            };
            let mut pipe = Pipe::start(self.mask, Command::new(&self.program).arg(verb), None)?;
            pipe.send(self.mask, verb, &bytes)?;
            drop(bytes);
            let bytes = pipe.read(self.mask, verb, false)?;
            self.mask.check()?;
            let reply: Value = serde_json::from_slice(&bytes)?;
            if verb == "report-read-catalog" {
                self.catalog = Some(serde_json::from_slice(&bytes)?);
            } else if verb == "report-publish-catalog" {
                #[derive(Deserialize)]
                struct Response {
                    state: State,
                }
                #[derive(Deserialize)]
                struct State {
                    catalog: Box<RawValue>,
                }
                self.catalog = Some(serde_json::from_slice::<Response>(&bytes)?.state.catalog);
            }
            Ok(reply)
        }
    }
    impl Exchange for Readers<'_> {
        fn deadline_ns(&self) -> u64 {
            self.deadline
        }
        fn request(&mut self, verb: &str, input: &Value) -> Result<Value> {
            match verb {
                "report-read-catalog"
                | "report-publish-catalog"
                | "report-poll-workers"
                | "report-dispatch-batch" => return self.single(verb, input),
                "report-compiler-session"
                | "report-compiler-inventory"
                | "report-ensure-owners"
                | "report-inherited-compilers"
                | "report-wave-evidence"
                | "report-cache-listing" => (),
                _ => return Err("unknown Report coordinator operation".into()),
            }
            self.start(verb)?;
            let pipe = self.sessions.get_mut(verb).unwrap();
            let mut request = serde_json::to_vec(input)?;
            request.push(b'\n');
            pipe.send(self.mask, verb, &request)?;
            drop(request);
            let bytes = pipe.read(self.mask, verb, true)?;
            let row: Value = if verb == "report-ensure-owners" && bytes.first() == Some(&b'{') {
                let doc = owner_layout::decode_owners(&bytes)?;
                self.owner = doc.original;
                doc.layout
            } else if verb == "report-inherited-compilers" {
                crate::unique_json::decode(&bytes)?
            } else {
                serde_json::from_slice(&bytes)?
            };
            if matches!(
                verb,
                "report-compiler-inventory" | "report-compiler-session"
            ) || row.is_object()
            {
                return Ok(row);
            }
            if let Some([kind, Value::String(message)]) = row.as_array().map(Vec::as_slice) {
                if kind == "read-error" && !message.is_empty() {
                    return Err(Box::new(Retryable(message.clone().into())));
                }
            }
            Err(format!("invalid {verb} response").into())
        }
    }

    pub(crate) struct Remote<'a> {
        pub(crate) mask: &'a InterruptMask,
        pub(crate) reader: Option<Physical>,
    }

    // Only the read-only transport may outlive cancellation. It holds no
    // child handles and cannot publish a catalog, stage a plan or start a job.
    impl Remote<'_> {
        fn read<T: Send + 'static>(
            &mut self,
            plan: &Value,
            read: fn(&mut Physical, &Value) -> Result<T>,
        ) -> Result<T> {
            self.mask.check()?;
            let mut reader = self.reader.take().ok_or("compiler reader unavailable")?;
            let plan = plan.clone();
            let (sender, receive) = mpsc::sync_channel(1);
            let worker = thread::Builder::new().spawn(move || {
                let result = read(&mut reader, &plan)
                    .map_err(|error| report_cache::compiler_error(error.as_ref()));
                let _ = sender.send((reader, result));
            })?;
            loop {
                self.mask.check()?;
                match receive.recv_timeout(Duration::from_millis(100)) {
                    Err(mpsc::RecvTimeoutError::Timeout) => continue,
                    Err(_) => return Err("compiler Release reader stopped".into()),
                    Ok((reader, reply)) => {
                        worker
                            .join()
                            .map_err(|_| "compiler Release reader panicked")?;
                        self.reader = Some(reader);
                        return match reply {
                            Ok(rows) => Ok(rows),
                            Err((true, message)) => Err(Box::new(Retryable(message.into()))),
                            Err((false, message)) => Err(message.into()),
                        };
                    }
                }
            }
        }
    }

    impl Releases for Remote<'_> {
        fn checkpoints(&mut self, plan: &Value) -> Result<Vec<Value>> {
            self.read(plan, Physical::checkpoints)
        }
        fn splits(&mut self, plan: &Value) -> Result<BTreeMap<String, Value>> {
            self.read(plan, Physical::splits)
        }
        fn noncoherent(&mut self, plan: &Value) -> Result<BTreeMap<String, Value>> {
            self.read(plan, Physical::noncoherent)
        }
        fn origins(&self) -> Value {
            self.reader
                .as_ref()
                .expect("active compiler reader")
                .origins()
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use rustix::process::{getpid, kill_process, waitid, WaitId, WaitIdOptions};
        use std::{os::unix::process::ExitStatusExt, process::ExitStatus};

        #[test]
        fn action_reports_the_original_child_code() -> Result<()> {
            let mask = InterruptMask::block()?;
            for (command, code) in [("exit 27", "27"), ("kill -TERM $$", "null")] {
                let cmd = &mut Command::new("sh");
                let err =
                    action(&mask, cmd.args(["-c", command]), "Report publish", false).unwrap_err();
                assert_eq!(
                    err.to_string(),
                    format!("Report publish exited with {code}")
                );
            }
            Ok(())
        }

        #[test]
        fn action_drains_the_supervisor_after_the_launcher_exits() -> Result<()> {
            let temp = tempfile::tempdir()?;
            let mask = InterruptMask::block()?;
            let mut cmd = Command::new("sh");
            // An oversized reply aborts forwarding. The launcher exits as
            // soon as TERM arrives. Its child must still finish cleanup,
            // including more output than the pipe's capacity.
            cmd.current_dir(temp.path()).stderr(Stdio::null()).args([
                "-c",
                r#"
                trap 'exit 0' TERM
                (
                    trap 'sleep 0.05; dd if=/dev/zero bs=16384 count=16 && printf done > cleaned; exit 0' TERM
                    dd if=/dev/zero bs=16384 count=128
                    sleep 20
                ) &
                wait
                "#,
            ]);
            let error = action(&mask, &mut cmd, "fixture", true).unwrap_err();
            assert_eq!(error.to_string(), "Report action reply too large");
            assert_eq!(std::fs::read(temp.path().join("cleaned"))?, b"done");
            Ok(())
        }

        #[test]
        fn ordinary_group_ignoring_term_stops_before_source_worker_escalation() -> Result<()> {
            use rustix::process::test_kill_process;
            let mut child = Command::new("sh")
                .args(["-c", "trap '' TERM; printf R; exec sleep 30"])
                .process_group(0)
                .stdout(Stdio::piped())
                .spawn()?;
            let pid = Pid::from_child(&child);
            let mut output = child.stdout.take().unwrap();
            let pipe = Pipe {
                child: Some(child),
                until: None,
                grace: Duration::from_millis(super::super::cleanup_ms(true)),
            };
            let mut ready = [0];
            output.read_exact(&mut ready)?;
            assert_eq!(ready, *b"R");
            let start = Instant::now();
            drop(pipe);
            assert!(start.elapsed() < Duration::from_secs(1));
            assert_eq!(test_kill_process(pid), Err(rustix::io::Errno::SRCH));
            Ok(())
        }

        #[test]
        fn broken_session_input_reports_the_reader_exit_before_the_pipe_error() -> Result<()> {
            const MODE: &str = "REPORT_READER_EXIT_FIXTURE";
            if let Ok(mode) = env::var(MODE) {
                if mode == "signal" {
                    kill_process(getpid(), Signal::KILL)?;
                    unreachable!();
                }
                std::process::exit(mode.parse()?);
            }
            let mask = InterruptMask::block()?;
            let thread = thread::current();
            let test = thread.name().ok_or("missing test name")?;
            for (verb, mode, status) in [
                ("report-ensure-owners", "19", 19 << 8),
                ("report-compiler-session", "signal", libc::SIGKILL),
                ("report-compiler-session", "0", 0),
            ] {
                let mut cmd = Command::new(env::current_exe()?);
                cmd.args(["--exact", test]).env(MODE, mode);
                let pipe = Pipe::start(&mask, &mut cmd, None)?;
                let pid = Pid::from_child(pipe.child.as_ref().unwrap());
                // Ensure the next write hits EPIPE. Keep the child waitable for the reader.
                waitid(
                    WaitId::Pid(pid),
                    WaitIdOptions::EXITED | WaitIdOptions::NOWAIT,
                )?;
                let mut readers = Readers::new(&mask, 0)?;
                readers.sessions.insert(verb.to_owned(), pipe);
                let error = readers.request(verb, &Value::Null).unwrap_err();
                if status == 0 {
                    assert_eq!(
                        error.downcast_ref::<io::Error>().unwrap().kind(),
                        ErrorKind::BrokenPipe
                    );
                } else {
                    let expected = ExitStatus::from_raw(status);
                    assert_eq!(error.to_string(), format!("{verb} exited with {expected}"));
                }
                assert_eq!(
                    rustix::process::test_kill_process(pid),
                    Err(rustix::io::Errno::SRCH)
                );
            }
            Ok(())
        }
    }
}
