//! Lake's two-window handshake. Each child runs the same batch operation in
//! a new POSIX session. Only the parent can publish to the caller's paths.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (groups == 2 && first > 0 && second > 0)
))]
fn pair(groups: usize, first: usize, second: usize) -> bool {
    groups == 2 && first != 0 && second != 0
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (index < 2 && confirmed == index && success)
))]
fn may_publish(index: usize, confirmed: usize, success: bool) -> bool {
    index < 2 && confirmed == index && success
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (awaiting && index < 2 && exact)
))]
fn accepted(awaiting: bool, index: usize, exact: bool) -> bool {
    awaiting && index < 2 && exact
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::inspector_module::runtime::read;
    use crate::inspector_prepare::runtime::{io_message, optional, phase_with};
    use serde_json::Value;
    use signal_hook::iterator::Signals;
    use std::{
        collections::BTreeSet,
        ffi::OsString,
        fs::{self, File},
        io::{self, BufRead, BufReader, Write},
        os::unix::{
            fs::DirBuilderExt,
            process::{CommandExt, ExitStatusExt},
        },
        path::{Component, Path, PathBuf},
        process::{Command, ExitCode, Stdio},
        sync::mpsc::{self, Receiver, Sender},
        thread,
        time::Duration,
    };
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    type Operation = (String, [String; 6]);
    const BAD_ACK: &str = "invalid native report publication acknowledgement";
    const BAD_GROUP: &str = "expected two nonempty native report groups";
    const BAD_ROW: &str = "invalid native report request";
    const BAD_PATH: &str = "native report groups need disjoint outputs under one directory";

    enum Event {
        Reply(Vec<u8>),
        Stop(String),
        Worker(usize, i32),
    }
    struct Events {
        rx: Receiver<Event>,
        completed: [Option<i32>; 2],
    }
    impl Events {
        fn wait(&mut self, index: usize, ack: bool) -> Result<i32> {
            loop {
                if let (false, Some(code)) = (ack, self.completed[index]) {
                    return Ok(code);
                }
                match self.rx.recv()? {
                    Event::Worker(i, code) => self.completed[i] = Some(code),
                    Event::Stop(reason) => return Err(reason.into()),
                    Event::Reply(line) => {
                        if !accepted(
                            ack,
                            index,
                            line == format!("committed {index}\n").as_bytes(),
                        ) {
                            return Err(BAD_ACK.into());
                        }
                        return Ok(0);
                    }
                }
            }
        }
    }

    fn listen(tx: Sender<Event>) -> Result<signal_hook::iterator::Handle> {
        let mut signals = Signals::new([libc::SIGTERM, libc::SIGINT, libc::SIGHUP])?;
        let handle = signals.handle();
        let stop = tx.clone();
        thread::spawn(move || {
            for n in signals.forever() {
                if stop.send(Event::Stop(format!("signal {n}"))).is_err() {
                    break;
                }
            }
        });
        let input = File::from(rustix::io::dup(io::stdin())?);
        thread::spawn(move || {
            let mut source = BufReader::new(input);
            loop {
                let mut line = Vec::new();
                match source.read_until(b'\n', &mut line) {
                    Ok(0) | Err(_) => break,
                    Ok(_) => {
                        if tx.send(Event::Reply(line)).is_err() {
                            return;
                        }
                    }
                }
            }
            let _ = tx.send(Event::Stop("Lake input closed".into()));
        });
        Ok(handle)
    }

    struct Worker {
        pid: i32,
        index: usize,
        log: PathBuf,
        status: Receiver<i32>,
    }
    impl Worker {
        fn launch(
            index: usize,
            group: &[Operation],
            directory: &Path,
            events: Sender<Event>,
        ) -> Result<Self> {
            fs::create_dir(directory)?;
            let mut staged = group.to_vec();
            for (n, (_, args)) in staged.iter_mut().enumerate() {
                args[5] = directory.join(format!("{n}.zip")).display().to_string();
            }
            let request = directory.join("request.json");
            fs::write(&request, serde_json::to_vec(&staged)?)?;
            let log = directory.join("worker.log");
            let out = File::create(&log)?;
            let mut command = Command::new(std::env::current_exe()?);
            command
                .arg("inspector-batch")
                .arg(request)
                .stdin(Stdio::null())
                .stderr(out.try_clone()?)
                .stdout(out)
                .env("STRATALINT_NATIVE_WINDOW_SCRATCH", directory);
            // SAFETY: like start_new_session=True, only call async-signal-safe
            // setsid between fork and exec. Do not touch parent process groups.
            unsafe {
                command.pre_exec(|| {
                    if libc::setsid() < 0 {
                        return Err(io::Error::last_os_error());
                    }
                    Ok(())
                });
            }
            let mut child = command.spawn()?;
            let pid = child.id() as i32;
            let (send, status) = mpsc::channel();
            thread::spawn(move || {
                let code = match child.wait() {
                    Ok(s) => s.code().unwrap_or_else(|| -s.signal().unwrap_or(1)),
                    Err(_) => 1,
                };
                let _ = send.send(code);
                let _ = events.send(Event::Worker(index, code));
            });
            Ok(Self {
                pid,
                index,
                log,
                status,
            })
        }

        fn settle(self) -> Result<()> {
            let mut status = self.status.try_recv().ok();
            if status != Some(0) {
                for signal in [libc::SIGTERM, libc::SIGKILL] {
                    // SAFETY: the positive pid belongs to this worker's new session.
                    if unsafe { libc::killpg(self.pid, signal) } != 0 {
                        let error = io::Error::last_os_error();
                        if error.raw_os_error() == Some(libc::ESRCH) {
                            break;
                        }
                        return Err(error.into());
                    }
                    if status.is_none() {
                        // Match Popen.wait(timeout=1) while the waiter owns waitpid.
                        // An immediate notification can precede group teardown.
                        let deadline = std::time::Instant::now() + Duration::from_secs(1);
                        let mut delay = Duration::from_millis(1);
                        loop {
                            status = self.status.try_recv().ok();
                            let remaining =
                                deadline.saturating_duration_since(std::time::Instant::now());
                            if status.is_some() || remaining.is_zero() {
                                break;
                            }
                            thread::sleep(delay.min(remaining));
                            delay = (delay * 2).min(Duration::from_millis(50));
                        }
                    }
                }
            }
            let code = match status {
                Some(code) => code,
                None => self.status.recv()?,
            };
            let mut err = io::stderr().lock();
            if code != 0 {
                writeln!(err, "native report group {} exited {code}", self.index)?;
            }
            io::copy(&mut File::open(self.log)?, &mut err)?;
            Ok(())
        }
    }

    fn supervise(
        groups: &[Vec<Operation>],
        directory: &Path,
        tx: Sender<Event>,
        mut events: Events,
    ) -> Result<()> {
        let mut workers = Vec::new();
        let mut pending = Vec::new();
        let mut result = (|| -> Result<()> {
            for (index, group) in groups.iter().enumerate() {
                workers.push(Worker::launch(
                    index,
                    group,
                    &directory.join(index.to_string()),
                    tx.clone(),
                )?);
            }
            let mut confirmed = 0;
            for (index, group) in groups.iter().enumerate() {
                let status = events.wait(index, false)?;
                if !may_publish(index, confirmed, status == 0) {
                    return Err(
                        format!("native report group {index} failed with exit {status}").into(),
                    );
                }
                for (n, (_, args)) in group.iter().enumerate() {
                    let source = directory.join(index.to_string()).join(format!("{n}.zip"));
                    let target = Path::new(&args[5]);
                    fs::rename(&source, target).map_err(|e| {
                        format!("{} -> '{}'", io_message(&e, &source), target.display())
                    })?;
                    pending.push(target);
                }
                writeln!(io::stdout(), "ready {index}")?;
                io::stdout().flush()?;
                events.wait(index, true)?;
                pending.clear();
                confirmed += 1;
            }
            Ok(())
        })();
        // ExitStack unwinds in reverse launch order, then discards the
        // unconfirmed prefix. Outputs confirmed by Lake have left pending.
        for worker in workers.into_iter().rev() {
            if let Err(error) = worker.settle() {
                result = Err(error);
            }
        }
        for target in pending {
            match fs::remove_file(target) {
                Ok(()) => {}
                Err(e) if e.kind() == io::ErrorKind::NotFound => {}
                Err(e) => return Err(io_message(&e, target).into()),
            }
        }
        result
    }

    fn targets(groups: &[Vec<Operation>]) -> Result<PathBuf> {
        let mut outputs = BTreeSet::new();
        let mut parents = BTreeSet::new();
        for (kind, args) in groups.iter().flatten() {
            if kind != "produce" {
                return Err(BAD_ROW.into());
            }
            let path: PathBuf = Path::new(&args[5])
                .components()
                .filter(|c| *c != Component::CurDir)
                .collect();
            parents.insert(path.parent().unwrap_or(Path::new(".")).to_owned());
            if !outputs.insert(path) {
                return Err(BAD_PATH.into());
            }
        }
        if parents.len() != 1 {
            return Err(BAD_PATH.into());
        }
        Ok(parents.pop_first().unwrap())
    }

    fn windows(args: &[OsString]) -> Result<()> {
        let request = match args {
            [file] => file,
            [] => {
                return Err(
                    "windows() missing 1 required positional argument: 'request_file'".into(),
                );
            }
            _ => {
                return Err(format!(
                    "windows() takes 1 positional argument but {} were given",
                    args.len()
                )
                .into());
            }
        };
        let value = read(Path::new(request))?;
        let list = value.as_array().ok_or(BAD_GROUP)?;
        if !pair(
            list.len(),
            list.first().and_then(Value::as_array).map_or(0, Vec::len),
            list.get(1).and_then(Value::as_array).map_or(0, Vec::len),
        ) {
            return Err(BAD_GROUP.into());
        }
        let groups: Vec<Vec<Operation>> = serde_json::from_value(value).map_err(|_| BAD_ROW)?;
        let parent = targets(&groups)?;
        fs::create_dir_all(&parent).map_err(|e| io_message(&e, &parent))?;
        let directory =
            std::path::absolute(parent.join(format!(".report-windows.{}", uuid::Uuid::new_v4())))?;
        let (tx, rx) = mpsc::channel();
        let handle = listen(tx.clone())?;
        let result = (|| {
            fs::DirBuilder::new().mode(0o700).create(&directory)?;
            let result = supervise(
                &groups,
                &directory,
                tx,
                Events {
                    rx,
                    completed: [None, None],
                },
            );
            fs::remove_dir_all(&directory)?;
            result
        })();
        handle.close();
        result
    }

    pub(crate) fn run(args: &[OsString]) -> ExitCode {
        let log = optional("STRATALINT_INSPECTOR_PHASES");
        match phase_with(log.as_deref(), "native-windows", "", || windows(args)) {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("lean-inspector-native: {error}");
                ExitCode::FAILURE
            }
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        #[test]
        fn later_worker_status_does_not_grant_permission_to_publish() -> Result<()> {
            let (tx, rx) = mpsc::channel();
            let mut events = Events {
                rx,
                completed: [None, None],
            };
            tx.send(Event::Worker(1, 17))?;
            tx.send(Event::Worker(0, 0))?;
            tx.send(Event::Reply(b"committed 0\n".to_vec()))?;
            assert_eq!(events.wait(0, false)?, 0);
            assert!(!may_publish(1, 0, true));
            events.wait(0, true)?;
            assert_eq!(events.wait(1, false)?, 17);
            assert!(!may_publish(1, 1, false));
            Ok(())
        }
        #[test]
        fn only_an_exact_reply_after_ready_is_accepted() {
            for (ack, line) in [
                (false, "committed 0\n"),
                (true, "committed 1\n"),
                (true, "committed 0"),
                (true, "committed 0\r\n"),
            ] {
                let (tx, rx) = mpsc::channel();
                tx.send(Event::Reply(line.as_bytes().to_vec())).unwrap();
                let mut events = Events {
                    rx,
                    completed: [None, None],
                };
                assert_eq!(events.wait(0, ack).unwrap_err().to_string(), BAD_ACK);
            }
        }
        #[test]
        fn target_checks_respect_lexical_parent_and_aliases() {
            fn group(name: &str) -> Vec<Operation> {
                vec![(
                    "produce".into(),
                    std::array::from_fn(|i| if i == 5 { name.into() } else { String::new() }),
                )]
            }
            assert!(targets(&[group("a"), group("./b")]).is_ok());
            assert!(targets(&[group("./a"), group("a")]).is_err());
            assert!(targets(&[group("a"), group("other/b")]).is_err());
        }
    }
}
