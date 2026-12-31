//! Compiler scheduling progress uses a local snapshot during long GitHub reads.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(reset => ensures
    reset == (new_units < old_units || new_lanes < old_lanes)
))]
fn regressed(old_units: usize, old_lanes: usize, new_units: usize, new_lanes: usize) -> bool {
    new_units < old_units || new_lanes < old_lanes
}

#[cfg_attr(verus_keep_ghost, verus_spec(usable => ensures
    usable == (elapsed >= 60 && current > baseline && recent)
))]
fn measurable(elapsed: u64, current: usize, baseline: usize, recent: bool) -> bool {
    elapsed >= 60 && current > baseline && recent
}

#[cfg_attr(verus_keep_ghost, verus_spec(show => ensures
    show == (changed || terminal || age >= 60)
))]
fn publish(changed: bool, terminal: bool, age: u64) -> bool {
    changed || terminal || age >= 60
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use std::{
        collections::VecDeque,
        env,
        fs::OpenOptions,
        io::{self, Write},
        sync::{Mutex, mpsc},
        thread,
        time::{Duration, Instant},
    };

    type Counts = [usize; 2];
    type Sample = (Duration, Counts);
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    #[derive(Clone, Copy, Default)]
    pub(crate) struct Snapshot {
        pub(crate) done: Counts,
        pub(crate) flying: Counts,
        pub(crate) active: usize,
    }

    #[derive(Default)]
    struct Rate(VecDeque<Sample>);

    impl Rate {
        fn eta(&mut self, now: Duration, done: Counts, totals: Counts) -> String {
            while self
                .0
                .front()
                .is_some_and(|(t, _)| now - *t > Duration::from_secs(600))
            {
                self.0.pop_front();
            }
            if self
                .0
                .back()
                .is_none_or(|(t, _)| (now - *t).as_secs() >= 30)
            {
                self.0.push_back((now, done));
            }
            if done == totals {
                return "0m".into();
            }
            let (start, initial) = self.0[0];
            let elapsed = now - start;
            let mut minutes = 0u128;
            for i in 0..2 {
                if done[i] == totals[i] {
                    continue;
                }
                let recent = self
                    .0
                    .iter()
                    .any(|(t, s)| now - *t <= Duration::from_secs(300) && s[i] < done[i]);
                if !measurable(elapsed.as_secs(), done[i], initial[i], recent) {
                    return "sampling".into();
                }
                let remaining = (totals[i] - done[i]) as u128 * elapsed.as_nanos();
                let per_minute = (done[i] - initial[i]) as u128 * 60_000_000_000;
                minutes = minutes.max(remaining.div_ceil(per_minute));
            }
            format!("~{minutes}m at recent unit/lane rates")
        }
    }

    struct Status {
        dag: usize,
        totals: Counts,
        recovered: Counts,
        latest: Snapshot,
        rate: Rate,
        start: Instant,
        last: Option<Duration>,
    }

    impl Status {
        fn update(&mut self, data: Snapshot) {
            let [units, lanes] = self.latest.done;
            if regressed(units, lanes, data.done[0], data.done[1]) {
                self.rate.0.clear();
            }
            self.latest = data;
        }

        fn emit(&mut self, changed: bool, end: Option<&str>) -> io::Result<()> {
            let now = self.start.elapsed();
            let age = self.last.map_or(u64::MAX, |last| (now - last).as_secs());
            if !publish(changed, end.is_some(), age) {
                return Ok(());
            }
            self.last = Some(now);
            let Snapshot {
                done,
                flying,
                active,
            } = self.latest;
            let estimate = if end == Some("failed") {
                "stopped".into()
            } else {
                self.rate.eta(now, done, self.totals)
            };
            let s = now.as_secs();
            let elapsed = format!("{}:{:02}:{:02}", s / 3600, s / 60 % 60, s % 60);
            let mut text = format!(
                "Compiler scheduling {} | elapsed {elapsed} | scheduling ETA {estimate} | active batches {active} | pinned DAG units {}",
                end.unwrap_or("progress"),
                self.dag
            );
            for (i, label) in ["Required units", "Physical lanes"].iter().enumerate() {
                let total = self.totals[i];
                let n = done[i];
                let fraction = (n * 1000).checked_div(total).unwrap_or(1000);
                let width = fraction / 50;
                let bar = "#".repeat(width) + &"-".repeat(20 - width);
                let waiting = total - n - flying[i];
                text.push_str(&format!("\n{label} [{bar}] {n}/{total} ({}.{:01}%) | recovered at start {} | in flight {} | waiting {waiting}",fraction/10,fraction%10,self.recovered[i],flying[i]));
            }
            println!("{text}");
            if let Some(path) =
                env::var_os("GITHUB_STEP_SUMMARY").filter(|s| end.is_some() && !s.is_empty())
            {
                let mut file = OpenOptions::new().create(true).append(true).open(path)?;
                writeln!(file, "### Compiler scheduling\n\n```text\n{text}\n```")?;
            }
            Ok(())
        }
    }

    pub(crate) struct Progress(Mutex<Status>);
    impl Progress {
        pub(crate) fn report(&self, data: Snapshot, changed: bool) -> io::Result<()> {
            let mut status = self.0.lock().unwrap();
            status.update(data);
            status.emit(changed, None)
        }
        pub(crate) fn track(
            dag: usize,
            totals: Counts,
            initial: Snapshot,
            execute: impl FnOnce(&Self) -> (Result<()>, Snapshot),
        ) -> Result<()> {
            let progress = Self(Mutex::new(Status {
                dag,
                totals,
                recovered: initial.done,
                latest: initial,
                rate: Rate::default(),
                start: Instant::now(),
                last: None,
            }));
            progress.report(initial, false)?;
            thread::scope(|scope| {
                let (stop, rx) = mpsc::channel::<()>();
                let shared = &progress;
                scope.spawn(move || {
                    while let Err(mpsc::RecvTimeoutError::Timeout) =
                        rx.recv_timeout(Duration::from_secs(60))
                    {
                        let _ = shared.0.lock().unwrap().emit(false, None);
                    }
                });
                let (result, last) = execute(&progress);
                drop(stop);
                let mut status = progress.0.lock().unwrap();
                status.update(last);
                status.emit(
                    false,
                    Some(if result.is_ok() { "complete" } else { "failed" }),
                )?;
                result
            })
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        #[test]
        fn rates_require_recent_progress_in_each_incomplete_dimension() {
            let mut rate = Rate::default();
            let totals = [10, 3];
            for (s, counts, eta) in [
                (0, [0, 0], "sampling"),
                (30, [2, 0], "sampling"),
                (60, [3, 0], "sampling"),
                (120, [4, 1], "~4m at recent unit/lane rates"),
                (421, [7, 1], "sampling"),
                (722, [9, 3], "sampling"),
                (730, [10, 3], "0m"),
            ] {
                assert_eq!(rate.eta(Duration::from_secs(s), counts, totals), eta);
            }
            assert!(regressed(4, 2, 6, 1));
            assert!(regressed(4, 2, 3, 3));
            assert!(!regressed(4, 2, 4, 2));
            assert!(!publish(false, false, 59));
            assert!(publish(false, false, 60));
            assert!(publish(true, false, 1));
            assert!(publish(false, true, 0));
        }
    }
}
