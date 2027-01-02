//! Protected Report coordinator. Keep the assignment inventory across plan changes.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// A replacement supplies a complete plan. The immutable checkout inventory
// survives a wait, but a resume may never use an earlier run or attempt.
#[cfg_attr(not(verus_keep_ghost), derive(Default))]
struct Admission<T> {
    held: Option<(u64, u64, T)>,
    inventory: Option<T>,
}

impl<T> Admission<T> {
    #[cfg_attr(verus_keep_ghost, verus_spec(ensures
        self.held.is_none(), self.inventory == old(self).inventory,
    ))]
    fn wait(&mut self) {
        self.held = None;
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
        !ok ==> *self == *old(self),
        ok <==> run > 0 && attempt > 0 && match replacement {
            None => old(self).inventory.is_some()
                && (old(self).held matches Some(h) && h.0 == run && h.1 == attempt),
            Some(data) => old(self).inventory.is_some() || data.1.is_some(),
        },
        ok ==> self.inventory.is_some() && (self.held matches Some(h) && h.0 == run && h.1 == attempt),
        ok && replacement.is_none() ==> *self == *old(self),
        ok ==> (replacement matches Some(data) ==> self.held == Some((run, attempt, data.0))
            && self.inventory == if data.1.is_some() { data.1 } else { old(self).inventory }),
    ))]
    fn follow(&mut self, run: u64, attempt: u64, replacement: Option<(T, Option<T>)>) -> bool {
        if run == 0 || attempt == 0 {
            return false;
        }
        if let Some((plan, inventory)) = replacement {
            if let Some(data) = inventory {
                self.inventory = Some(data);
            } else if self.inventory.is_none() {
                return false;
            }
            self.held = Some((run, attempt, plan));
            return true;
        }
        match &self.held {
            Some((prior, version, _)) => {
                self.inventory.is_some() && *prior == run && *version == attempt
            }
            None => false,
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{positive_count, run, workflow_number};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::Admission;
    use crate::{
        checkout, checkout_request,
        child_group::InterruptMask,
        coordinator_inputs::{self, Releases},
        coordinator_io::{Readers, Remote},
        coordinator_wave::{Exchange, Wave},
        operation_budget, poll,
        report_cache::{physical::Physical, request},
        supervisor::{self, Operations},
    };
    use serde_json::{json, Value};
    use std::{
        env,
        error::Error,
        fs::File,
        path::{Path, PathBuf},
        thread,
        time::{Duration, Instant, SystemTime, UNIX_EPOCH},
    };
    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    const INVALID: &str = "missing admitted compiler plan or inventory";

    impl Admission<Value> {
        fn observe(
            &mut self,
            mut reply: Value,
            source: &str,
            load: impl FnOnce() -> Result<Value>,
        ) -> Result<Option<(u64, u64)>> {
            if reply.is_null() {
                self.wait();
                return Ok(None);
            }
            let run = reply["run"]
                .as_u64()
                .filter(|r| *r != 0)
                .ok_or("invalid compiler run")?;
            let attempt = reply["attempt"]
                .as_u64()
                .filter(|r| *r != 0)
                .ok_or("invalid compiler attempt")?;
            let replacement = if reply["changed"]
                .as_bool()
                .ok_or("invalid compiler session")?
            {
                let plan = load()?;
                if !plan.is_object() {
                    return Err(INVALID.into());
                }
                let inventory = if let Some(row) = reply.get_mut("inventory") {
                    if !["modules", "targets", "reported", "utilities"]
                        .iter()
                        .all(|&name| row[name].is_object())
                    {
                        return Err(INVALID.into());
                    }
                    Some(row.take())
                } else {
                    None
                };
                println!("Following compiler {run}/{attempt} at {source}.");
                Some((plan, inventory))
            } else {
                None
            };
            if !self.follow(run, attempt, replacement) {
                return Err(INVALID.into());
            }
            Ok(Some((run, attempt)))
        }
    }

    struct State<'a> {
        readers: Readers<'a>,
        remote: Remote<'a>,
        wave: Wave,
        root: String,
        staged: PathBuf,
        source: String,
        admission: Admission<Value>,
        compiler_deadline: u64,
    }

    impl Operations for State<'_> {
        fn poll(&mut self, request: Value) -> Result<Value> {
            self.readers.request("report-poll-workers", &request)
        }
        fn dispatch(&mut self, request: Value) -> Result<Value> {
            self.readers.request("report-dispatch-batch", &request)
        }
        fn discover(&mut self, free: usize, occupied: &[String]) -> Result<Value> {
            let reply = self
                .readers
                .request("report-compiler-session", &Value::Null)?;
            let Some((run, attempt)) = self.admission.observe(reply, &self.source, || {
                Ok(serde_json::from_reader(File::open(&self.staged)?)?)
            })?
            else {
                return Ok(Value::Null);
            };
            let (_, _, plan) = self.admission.held.as_ref().ok_or(INVALID)?;
            let inventory = self.admission.inventory.as_ref().ok_or(INVALID)?;
            let targets = &inventory["targets"];
            checkout_request::verify_plan_with(&self.root, &self.source, plan, |request| {
                crate::archives::publication_with(request, |root, args| {
                    self.readers.checkout_git(root, args)
                })
            })?;
            if !checkout::matches(&plan["targets"], targets) {
                return Err(checkout_request::INPUTS.into());
            }
            let layout = self.readers.request(
                "report-ensure-owners",
                &json!([plan, targets, free, run, attempt]),
            )?;
            let inputs = coordinator_inputs::discover(
                plan,
                targets,
                self.compiler_deadline,
                &mut self.remote,
                &mut self.readers,
            )?;
            let mut execution = self.wave.build(
                Path::new(&self.root),
                &layout,
                plan,
                inventory,
                free,
                occupied,
                &inputs.available,
                &inputs.paired,
                &inputs.receipts,
                &mut self.readers,
            )?;
            execution["wave"] = json!(1);
            execution["layout"] = layout;
            execution["compiler_origins"] = self.remote.origins();
            execution["unit_inventory"] = inputs.snapshot;
            execution["parent"] = json!({"run":run,"attempt":attempt});
            Ok(execution)
        }
        fn quota(&mut self) -> Value {
            self.readers.quota().unwrap_or(Value::Null)
        }
        fn now(&mut self) -> u64 {
            SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap_or_default()
                .as_secs()
        }
        fn sleep(&mut self, seconds: u64) -> Result<()> {
            let start = Instant::now();
            let wait = Duration::from_secs(seconds);
            loop {
                self.readers.mask.check()?;
                let remaining = wait.saturating_sub(start.elapsed());
                if remaining.is_zero() {
                    return Ok(());
                }
                thread::sleep(remaining.min(Duration::from_millis(100)));
            }
        }
    }

    // Match int() for positive workflow settings. Both consumers compare
    // against 64, so larger values only need a distinct overflow value.
    pub(crate) fn positive_count(raw: &str) -> Option<usize> {
        workflow_number(raw)
            .filter(|n| *n != 0)
            .map(|n| n.min(255) as usize)
    }

    pub(crate) fn workflow_number(raw: &str) -> Option<u128> {
        use unicode_general_category::{get_general_category, GeneralCategory::DecimalNumber};
        let raw = raw.trim();
        let mut number = 0u128;
        let mut digits = 0;
        let mut after_digit = false;
        for ch in raw.strip_prefix('+').unwrap_or(raw).chars() {
            if ch == '_' && after_digit {
                after_digit = false;
                continue;
            }
            let digit = if ch.is_ascii_digit() {
                ch as u8 - b'0'
            } else if get_general_category(ch) == DecimalNumber {
                // Consecutive Unicode decimal sets each run from zero to nine.
                let mut first = ch as u32;
                while first > 0
                    && char::from_u32(first - 1)
                        .is_some_and(|c| get_general_category(c) == DecimalNumber)
                {
                    first -= 1;
                }
                ((ch as u32 - first) % 10) as u8
            } else {
                return None;
            };
            digits += 1;
            if digits > 4300 {
                return None;
            }
            number = number.saturating_mul(10).saturating_add(u128::from(digit));
            after_digit = true;
        }
        after_digit.then_some(number)
    }

    pub(crate) fn run() -> Result<()> {
        let var = |name: &str| env::var(name).unwrap_or_default();
        let source = env::var("SOURCE")?;
        if !poll::authorized(
            request::publisher(&var, &var("GITHUB_EVENT_NAME")),
            source.as_bytes(),
        ) {
            return Err(
                "Report coordination requires the protected publisher and valid SOURCE".into(),
            );
        }
        // The protected publisher must have a run identity before the first poll.
        env::var("GITHUB_RUN_ID")?;
        env::var("GITHUB_RUN_ATTEMPT")?;
        let maximum = positive_count(&var("LEAN_REPORT_WORKERS"))
            .ok_or("expected a positive integer")?
            .min(64);
        let root = env::var("GITHUB_WORKSPACE")?;
        let runner = PathBuf::from(env::var("RUNNER_TEMP")?);
        if !Path::new(&root).is_absolute() || !runner.is_absolute() {
            return Err("Report sessions require absolute workspace and runner directories".into());
        }
        let timeout = operation_budget::operation_timeout(
            env::var_os("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS")
                .as_ref()
                .map(|v| v.as_encoded_bytes()),
        )
        .ok_or("invalid Report timeout")?;
        let deadline = || -> Result<u64> {
            Ok(poll::monotonic_ns()?
                .checked_add(u64::from(timeout) * 1_000_000_000)
                .ok_or("invalid Release deadline")?)
        };
        let report_deadline = deadline()?;
        let compiler_deadline = deadline()?;
        let physical = Physical::new(compiler_deadline, &source)?;
        // The Action observes SIGTERM as exit 143 and SIGINT as a signal.
        // Pending signals are delivered when the mask drops after the readers.
        signal_hook::flag::register_conditional_shutdown(
            libc::SIGTERM,
            128 + libc::SIGTERM,
            std::sync::Arc::new(std::sync::atomic::AtomicBool::new(true)),
        )?;
        let mask = InterruptMask::block()?;
        let mut readers = Readers::new(&mask, report_deadline)?;
        if readers.request("report-compiler-inventory", &Value::Null)? != true {
            return Err("compiler inventory refused the initial snapshot".into());
        }
        readers.start("report-compiler-session")?;
        let mut state = State {
            readers,
            remote: Remote {
                mask: &mask,
                reader: Some(physical),
            },
            wave: Wave::default(),
            root,
            source,
            staged: runner.join("report-progress/module-plan.json"),
            admission: Admission::default(),
            compiler_deadline,
        };
        supervisor::supervise(maximum, &mut state)?;
        state.readers.finish()
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        #[test]
        fn workflow_counts_keep_decimal_syntax_and_the_worker_cap() {
            for valid in ["10", "  +1_0 ", "０１０", "١٠", "𝟙𝟘"] {
                assert_eq!(positive_count(valid), Some(10));
            }
            for invalid in ["", "_2", "2_", "2__3", "-4", "0", "0_0", "4e0", "½"] {
                assert_eq!(positive_count(invalid), None);
            }
            assert_eq!(positive_count(&"9".repeat(4300)).unwrap().min(64), 64);
            assert_eq!(positive_count(&"9".repeat(4301)), None);
        }

        #[test]
        fn replacement_reuses_only_the_inventory_after_a_wait() -> Result<()> {
            let mut state = Admission::default();
            let first = json!({"run":73,"attempt":1,"changed":true,"inventory":{"modules":{},"targets":{},"reported":{},"utilities":{}}});
            let same = json!({"run":73,"attempt":1,"changed":false});
            let changed = json!({"run":73,"attempt":2,"changed":true});
            assert!(state.observe(same.clone(), "s", || panic!()).is_err());
            assert_eq!(
                state.observe(first, "s", || Ok(json!({"version":1})))?,
                Some((73, 1))
            );
            assert_eq!(
                state.observe(same.clone(), "s", || panic!())?,
                Some((73, 1))
            );
            assert!(state
                .observe(
                    json!({"run":73,"attempt":2,"changed":false}),
                    "s",
                    || panic!()
                )
                .is_err());
            assert_eq!(state.observe(Value::Null, "s", || panic!())?, None);
            assert!(state.observe(same, "s", || panic!()).is_err());
            assert_eq!(
                state.observe(changed, "s", || Ok(json!({"version":2})))?,
                Some((73, 2))
            );
            assert_eq!(state.held.unwrap().2["version"], 2);
            Ok(())
        }
    }
}
