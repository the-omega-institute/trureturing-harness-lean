//! Process and Release lifetimes owned by one protected Report coordinator.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> !extra && (finished == !session) && (!session || (newline && !cr)),
))]
fn framed(session: bool, finished: bool, newline: bool, cr: bool, extra: bool) -> bool {
    !extra && finished != session && (!session || (newline && !cr))
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{Readers, Remote};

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
    }

    impl Drop for Pipe {
        fn drop(&mut self) {
            if let Some(mut child) = self.child.take() {
                let _ = kill_process_group(Pid::from_child(&child), Signal::TERM);
                let until = Instant::now() + Duration::from_secs(5);
                while Instant::now() < until
                    && matches!(child_group::group_exited(&child), Ok(false))
                {
                    thread::sleep(PAUSE);
                }
                let _ = child_group::finish_group(&mut child);
            }
        }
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

        fn send(&mut self, mask: &InterruptMask, mut payload: &[u8]) -> Result<()> {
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
                        while !child_group::group_exited(self.child.as_ref().unwrap())? {
                            self.check(mask)?;
                            thread::sleep(PAUSE);
                        }
                        let status = child_group::finish_group(&mut self.child.take().unwrap())?;
                        if !status.success() {
                            return Err(format!("{verb} exited with {status}").into());
                        }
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
            pipe.send(self.mask, &bytes)?;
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
            pipe.send(self.mask, &request)?;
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
}
