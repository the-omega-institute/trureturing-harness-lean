//! Progress for one ordinary Report lane. Observations include parent work,
//! but only modules owned by this lane contribute to its reported counts.
use std::collections::BTreeSet;
#[cfg(verus_keep_ghost)]
use vstd::{laws_cmp::obeys_cmp, prelude::*};

#[cfg_attr(verus_keep_ghost, verus_spec(show => ensures
    show == (force || elapsed.is_none() || elapsed.unwrap() >= 60),
))]
fn due(force: bool, elapsed: Option<u64>) -> bool {
    force
        || match elapsed {
            Some(seconds) => seconds >= 60,
            None => true,
        }
}

#[cfg_attr(verus_keep_ghost, verus_spec(first =>
    requires obeys_cmp::<String>(),
    ensures
        seen@ == old(seen)@.union(owned@.intersect(names@.to_set())),
        first == (old(seen)@.is_empty() && !seen@.is_empty()),
))]
fn record(owned: &BTreeSet<String>, seen: &mut BTreeSet<String>, names: Vec<String>) -> bool {
    let empty = seen.is_empty();
    let mut pending = names;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            obeys_cmp::<String>(),
            seen@.union(owned@.intersect(pending@.to_set()))
                == old(seen)@.union(owned@.intersect(names@.to_set())),
        decreases pending.len(),
    ))]
    while !pending.is_empty() {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(pending@ =~= pending@.drop_last().push(pending@.last()));
            assert(pending@.to_set() =~= pending@.drop_last().to_set().insert(pending@.last()));
        }
        let Some(name) = pending.pop() else {
            return false;
        };
        if owned.contains(&name) {
            seen.insert(name);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(seen@.union(owned@.intersect(pending@.to_set()))
                =~= old(seen)@.union(owned@.intersect(names@.to_set())));
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(seen@ =~= seen@.union(owned@.intersect(pending@.to_set())));
    }
    empty && !seen.is_empty()
}

#[cfg_attr(verus_keep_ghost, verus_spec(next => ensures
    next.is_some() == (count <= ready && ready + published <= total),
    next matches Some((p, r)) ==> p == published + count && r + count == ready && p + r <= total,
))]
fn settle(published: usize, ready: usize, count: usize, total: usize) -> Option<(usize, usize)> {
    if count > ready || published > total || ready > total - published {
        None
    } else {
        Some((published + count, ready - count))
    }
}

#[cfg(any(test, verus_keep_ghost))]
mod tests;

#[cfg(not(verus_keep_ghost))]
pub(super) use native::{line, write_checked, Progress};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{due, record, settle};
    use crate::{
        report_cache::reuse::{Names, Result},
        report_shard::InstallMask,
    };
    use std::{
        collections::BTreeMap,
        env, fs,
        io::{self, Write},
        os::{
            fd::{AsFd, AsRawFd},
            unix::fs::{MetadataExt, OpenOptionsExt},
        },
        path::{Path, PathBuf},
        sync::{
            atomic::{AtomicBool, Ordering},
            Arc, Mutex, MutexGuard, TryLockError,
        },
        thread::{self, JoinHandle},
        time::{Duration, Instant},
    };

    // Match stat's inode, size, mtime and ctime, including nanoseconds.
    type Version = (u64, u64, i64, i64, i64, i64);

    struct Batch {
        directory: PathBuf,
        before: BTreeMap<String, Option<Version>>,
    }

    impl Batch {
        fn version(directory: &Path, name: &str) -> Option<Version> {
            let m = fs::metadata(directory.join(format!("{name}.zip"))).ok()?;
            Some((
                m.ino(),
                m.len(),
                m.mtime(),
                m.mtime_nsec(),
                m.ctime(),
                m.ctime_nsec(),
            ))
        }

        fn changed(&self) -> impl Iterator<Item = &String> {
            self.before.iter().filter_map(|(name, previous)| {
                let current = Self::version(&self.directory, name)?;
                (Some(current) != *previous).then_some(name)
            })
        }
    }

    #[derive(Default)]
    struct State {
        lane: usize,
        owned: Names,
        published: usize,
        recovered: usize,
        ready: Option<usize>,
        cached: Option<usize>,
        last: Option<Instant>,
        batch: String,
        stage: String,
        detail: String,
        started: Option<Instant>,
        stages: Names,
        inspection: Option<Batch>,
        restored: Names,
        generated: Names,
        cache: Names,
        release: Names,
    }

    impl State {
        fn cached(&mut self, count: usize) {
            self.cached = Some(self.cached.unwrap_or_default().max(count));
        }

        fn observe(&mut self, kind: &str, names: &Names) -> Result<bool> {
            let seen = match kind {
                "generated" => &mut self.generated,
                "restored" => &mut self.restored,
                "cache" => &mut self.cache,
                "release" => &mut self.release,
                _ => return Err("unknown Report observation".into()),
            };
            let first = record(&self.owned, seen, names.iter().cloned().collect());
            if matches!(kind, "restored" | "cache") {
                self.cached(self.restored.union(&self.cache).count());
            }
            Ok(first)
        }

        fn render(&mut self, phase: &str, force: bool, now: Instant) -> io::Result<Option<String>> {
            if !due(force, self.last.map(|t| now.duration_since(t).as_secs())) {
                return Ok(None);
            }
            self.last = Some(now);
            let total = self.owned.len();
            let waiting = total
                .checked_sub(self.published)
                .and_then(|n| n.checked_sub(self.ready.unwrap_or_default()))
                .ok_or_else(|| io::Error::other("Report counts exceed assignment"))?;
            let fraction = self.published as u128 * 1000 / total.max(1) as u128;
            let filled = (fraction / 50) as usize;
            let readiness = match self.ready {
                Some(n) => format!("ready {n} | awaiting physical report shard {waiting}"),
                None => format!("readiness unchecked {waiting}"),
            };
            let mut line = format!(
                "Early report lane {} {phase} | verified published modules [{}{}] {}/{total} ({}.{}%) | recovered {} | {readiness} | deferred conflicts 0 | deferred compiler inputs 0",
                self.lane, "#".repeat(filled), "-".repeat(20 - filled), self.published,
                fraction / 10, fraction % 10, self.recovered,
            );
            if let Some(n) = self.cached {
                line.push_str(&format!(" | confirmed Actions Cache modules {n}/{total}"));
            }
            if !self.batch.is_empty() {
                line.push_str(&format!(" | batch {}", self.batch));
            }
            if let Some(started) = self.started {
                line.push_str(&format!(
                    " | stage {} ({}s)",
                    self.stage,
                    now.duration_since(started).as_secs()
                ));
                if !self.detail.is_empty() {
                    line.push_str(&format!(" | {}", self.detail));
                }
                if phase == "heartbeat" {
                    if let Some(batch) = &self.inspection {
                        line.push_str(&format!(
                            " | ZIPs written in active batch {}/{} (awaiting Inspector exit)",
                            batch.changed().count(),
                            batch.before.len()
                        ));
                    }
                }
                line.push_str(&format!(
                    " | restored module cache hits {} | Inspector-generated ZIPs {} | upload-confirmed modules {} | reused Release reports {}",
                    self.restored.len(), self.generated.len(), self.cache.len(), self.release.len(),
                ));
            }
            line.push('\n');
            Ok(Some(line))
        }
    }

    // Keep inherited stdout blocking for subprocesses. As in the Lake relay,
    // poll before writes bounded by the portable PIPE_BUF lower bound. A full
    // runner pipe must not keep a cancelled heartbeat alive during cleanup.
    pub(super) fn relay(
        out: impl AsFd,
        mut bytes: &[u8],
        stop: &AtomicBool,
        mask: Option<&InstallMask>,
    ) -> io::Result<()> {
        let mut fd = libc::pollfd {
            fd: out.as_fd().as_raw_fd(),
            events: libc::POLLOUT,
            revents: 0,
        };
        while !bytes.is_empty() {
            if let Some(signals) = mask {
                signals.check()?;
            }
            // SAFETY: one initialized pollfd. The stream keeps its fd alive.
            match unsafe { libc::poll(&mut fd, 1, 20) } {
                -1 => return Err(io::Error::last_os_error()),
                0 if stop.load(Ordering::Acquire) => return Err(io::ErrorKind::WouldBlock.into()),
                0 => continue,
                _ => (),
            }
            match rustix::io::write(&out, &bytes[..bytes.len().min(512)]) {
                Err(rustix::io::Errno::AGAIN) if !stop.load(Ordering::Acquire) => (),
                Err(e) => return Err(e.into()),
                Ok(0) => return Err(io::ErrorKind::WriteZero.into()),
                Ok(n) => bytes = &bytes[n..],
            }
        }
        Ok(())
    }

    // A blocked heartbeat may already own the stream when Inspector is
    // cancelled. Keep checking the foreground mask while acquiring it too.
    fn stdout(bytes: &[u8], stop: &AtomicBool, mask: Option<&InstallMask>) -> io::Result<()> {
        static WRITER: Mutex<()> = Mutex::new(());
        loop {
            if let Some(signals) = mask {
                signals.check()?;
            }
            match WRITER.try_lock() {
                Ok(_writer) => return relay(io::stdout(), bytes, stop, mask),
                Err(TryLockError::WouldBlock) if !stop.load(Ordering::Acquire) => {
                    thread::sleep(Duration::from_millis(10));
                }
                Err(TryLockError::WouldBlock) => return Err(io::ErrorKind::WouldBlock.into()),
                Err(TryLockError::Poisoned(_)) => {
                    return Err(io::Error::other("Report output failed"))
                }
            }
        }
    }

    fn write(bytes: &[u8]) -> Result<()> {
        Ok(stdout(bytes, &AtomicBool::new(false), None)?)
    }

    pub(in crate::report_cache) fn write_checked(bytes: &[u8], mask: &InstallMask) -> Result<()> {
        Ok(stdout(bytes, &AtomicBool::new(false), Some(mask))?)
    }

    pub(in crate::report_cache) fn line(text: &str) -> Result<()> {
        write(format!("{text}\n").as_bytes())
    }

    type Output = dyn Fn(&str, &AtomicBool) -> io::Result<()> + Send + Sync;

    struct Shared {
        state: Mutex<State>,
        armed: AtomicBool,
        stopped: AtomicBool,
        output: Box<Output>,
    }

    impl Shared {
        fn state(&self) -> MutexGuard<'_, State> {
            self.state.lock().unwrap_or_else(|e| e.into_inner())
        }

        fn emit(&self, phase: &str, force: bool) -> io::Result<()> {
            let line = self.state().render(phase, force, Instant::now())?;
            if let Some(line) = line {
                (self.output)(&line, &self.stopped)?;
            }
            Ok(())
        }

        fn heartbeat(&self, interval: Duration) -> io::Result<()> {
            // Start the first minute only once the initial stage is visible.
            while !self.armed.load(Ordering::Acquire) {
                if self.stopped.load(Ordering::Acquire) {
                    return Ok(());
                }
                thread::park();
            }
            let mut start = Instant::now();
            while !self.stopped.load(Ordering::Acquire) {
                if let Some(wait) = interval.checked_sub(start.elapsed()) {
                    thread::park_timeout(wait);
                    continue;
                }
                self.emit("heartbeat", true)?;
                start = Instant::now();
            }
            Ok(())
        }
    }

    pub(in crate::report_cache) struct Progress {
        shared: Arc<Shared>,
        thread: Option<JoinHandle<io::Result<()>>>,
        summary: Option<PathBuf>,
    }

    impl Progress {
        pub(in crate::report_cache) fn new(lane: usize, owned: Names) -> Result<Self> {
            let summary = env::var_os("GITHUB_STEP_SUMMARY")
                .filter(|p| !p.is_empty())
                .map(PathBuf::from);
            Self::start(
                lane,
                owned,
                summary,
                Duration::from_secs(60),
                |line, stop| stdout(line.as_bytes(), stop, None),
            )
        }

        pub(super) fn start(
            lane: usize,
            owned: Names,
            summary: Option<PathBuf>,
            interval: Duration,
            output: impl Fn(&str, &AtomicBool) -> io::Result<()> + Send + Sync + 'static,
        ) -> Result<Self> {
            let shared = Arc::new(Shared {
                state: Mutex::new(State {
                    lane,
                    owned,
                    ..State::default()
                }),
                armed: AtomicBool::new(false),
                stopped: AtomicBool::new(false),
                output: Box::new(output),
            });
            let reader = Arc::clone(&shared);
            // Keep INT and TERM on the foreground thread even while the
            // installer temporarily defers them around a filesystem change.
            let _mask = InstallMask::block()?;
            let thread = thread::Builder::new()
                .name("report-progress".into())
                .spawn(move || reader.heartbeat(interval))?;
            Ok(Self {
                shared,
                thread: Some(thread),
                summary,
            })
        }

        pub(in crate::report_cache) fn assign(&self, label: &str, names: &Names) {
            let sample = names.iter().take(2).cloned().collect::<Vec<_>>().join(", ");
            let detail = if sample.is_empty() {
                String::new()
            } else {
                format!(" including {sample}")
            };
            self.shared.state().batch = format!("{label} ({} reports{detail})", names.len());
        }

        pub(in crate::report_cache) fn activity(&self, stage: &str, detail: &str) -> Result<()> {
            let first = {
                let mut state = self.shared.state();
                if state.stage != stage {
                    state.started = Some(Instant::now());
                    stage.clone_into(&mut state.stage);
                }
                detail.clone_into(&mut state.detail);
                state.stages.insert(stage.to_owned())
            };
            self.shared.emit("progress", first)?;
            if first && !self.shared.armed.swap(true, Ordering::AcqRel) {
                if let Some(handle) = &self.thread {
                    handle.thread().unpark();
                }
            }
            Ok(())
        }

        pub(in crate::report_cache) fn observe(&self, kind: &str, names: &Names) -> Result<()> {
            let first = self.shared.state().observe(kind, names)?;
            Ok(self.shared.emit("progress", first)?)
        }

        pub(in crate::report_cache) fn cached(&self, count: usize) {
            self.shared.state().cached(count);
        }

        pub(in crate::report_cache) fn recover(&self, count: usize) -> Result<()> {
            let mut state = self.shared.state();
            if state.ready.is_some() {
                return Err("Report recovery after readiness".into());
            }
            let (published, _) = settle(state.published, count, count, state.owned.len())
                .ok_or("recovered reports exceed assignment")?;
            state.recovered = published;
            state.published = published;
            Ok(())
        }

        pub(in crate::report_cache) fn inventory(&self, ready: usize) -> Result<()> {
            let mut state = self.shared.state();
            let (_, ready) = settle(state.published, ready, 0, state.owned.len())
                .ok_or("ready reports exceed assignment")?;
            state.ready = Some(ready);
            Ok(())
        }

        pub(in crate::report_cache) fn settled(&self, count: usize) -> Result<()> {
            let mut state = self.shared.state();
            let (published, ready) = settle(
                state.published,
                state.ready.ok_or("no ready Report inventory")?,
                count,
                state.owned.len(),
            )
            .ok_or("settled reports exceed ready owner shards")?;
            state.published = published;
            state.ready = Some(ready);
            Ok(())
        }

        pub(in crate::report_cache) fn inspection(
            &self,
            root: &Path,
            names: &Names,
            direct_inputs: usize,
        ) -> Result<Inspection<'_>> {
            let sample = names.first().ok_or("empty Report Inspector batch")?;
            let directory = root.join(".lake/build/lean-inspector/modules");
            let before = names
                .iter()
                .map(|name| (name.clone(), Batch::version(&directory, name)))
                .collect();
            let mut state = self.shared.state();
            if state.inspection.is_some() {
                return Err("a Report inspection is already active".into());
            }
            state.inspection = Some(Batch { directory, before });
            drop(state);
            let guard = Inspection(self);
            self.activity(
                "run Inspector",
                &format!(
                    "{} reports including {sample}, {direct_inputs} direct inputs",
                    names.len()
                ),
            )?;
            Ok(guard)
        }

        fn shutdown(&mut self) -> io::Result<()> {
            if let Some(handle) = self.thread.take() {
                self.shared.stopped.store(true, Ordering::Release);
                handle.thread().unpark();
                handle
                    .join()
                    .map_err(|_| io::Error::other("Report heartbeat panicked"))??;
            }
            Ok(())
        }

        pub(in crate::report_cache) fn finish(mut self, phase: &str) -> Result<()> {
            self.shutdown()?;
            let state = &mut *self.shared.state();
            let line = state
                .render(phase, true, Instant::now())?
                .ok_or("missing final Report progress")?;
            // A normal final line has the same backpressure as progress.
            // Cleanup after an error must not wait forever for the runner.
            (self.shared.output)(&line, &AtomicBool::new(phase == "failed"))?;
            if let Some(summary) = &self.summary {
                let mut out = fs::OpenOptions::new()
                    .create(true)
                    .append(true)
                    .custom_flags(libc::O_NONBLOCK)
                    .open(summary)?;
                writeln!(
                    out,
                    "### Early report lane {}\n\n```text\n{line}```",
                    state.lane
                )?;
            }
            Ok(())
        }
    }

    impl Drop for Progress {
        fn drop(&mut self) {
            let _ = self.shutdown();
        }
    }

    pub(in crate::report_cache) struct Inspection<'a>(&'a Progress);

    impl Inspection<'_> {
        pub(in crate::report_cache) fn complete(self) -> Result<()> {
            let changed = self
                .0
                .shared
                .state()
                .inspection
                .as_ref()
                .ok_or("missing active Report inspection")?
                .changed()
                .cloned()
                .collect();
            self.0.observe("generated", &changed)
        }
    }

    impl Drop for Inspection<'_> {
        fn drop(&mut self) {
            self.0.shared.state().inspection = None;
        }
    }
}
