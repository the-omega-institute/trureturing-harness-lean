//! Coordinate a compiler generation using the installed planner and worker protocols.
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

// This source worker accepts units and shards, but cannot unpack a matrix.
#[cfg_attr(verus_keep_ghost, verus_spec(matrix => ensures
    matrix == (requested && worker@ != "7e79944422d04e2b7f58beae50b513ee6d982d7c".spec_bytes())
))]
fn use_matrix(requested: bool, worker: &[u8]) -> bool {
    requested
        && !crate::publication_policy::equal_bytes(
            worker,
            "7e79944422d04e2b7f58beae50b513ee6d982d7c".as_bytes(),
        )
}

#[cfg_attr(verus_keep_ghost, verus_spec(work => ensures
    work == (waiting > 0 || lanes > 0 || active > 0)
))]
fn has_work(waiting: usize, lanes: usize, active: usize) -> bool {
    waiting != 0 || lanes != 0 || active != 0
}

#[cfg_attr(verus_keep_ghost, verus_spec(all => ensures
    all == (runs > 80)
))]
fn all_pages(runs: usize) -> bool {
    runs > 80
}

#[cfg_attr(verus_keep_ghost, verus_spec(accept => ensures
    accept == (id > 0 && !already_active)
))]
fn accepts_run(id: u64, already_active: bool) -> bool {
    id != 0 && !already_active
}

#[cfg_attr(verus_keep_ghost, verus_spec(sleep => ensures
    sleep == (wait && completed == 0)
))]
fn poll_later(wait: bool, completed: usize) -> bool {
    wait && completed == 0
}

#[cfg_attr(verus_keep_ghost, verus_spec(keep => ensures
    keep == (matches && !duplicate)
))]
fn assigned(matches: bool, duplicate: bool) -> bool {
    matches && !duplicate
}

enum Outcome {
    Restore,
    Units,
    Shards,
}

#[cfg_attr(verus_keep_ghost, verus_spec(outcome => ensures
    (outcome is Restore) == !success,
    (outcome is Units) == (success && !shards),
    (outcome is Shards) == (success && shards),
))]
fn outcome(success: bool, shards: bool) -> Outcome {
    if !success {
        Outcome::Restore
    } else if shards {
        Outcome::Shards
    } else {
        Outcome::Units
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::{
        compiler_children::runtime::{Children, since},
        compiler_dispatch::runtime::{self as dispatch, Dispatch, Recovery, Wave},
        compiler_matrix::runtime::{self as matrix, Group},
        compiler_pending::runtime as pending,
        compiler_status::runtime::{Progress, Snapshot},
        module_publication::runtime::check_publisher,
        observer_io::Scratch,
    };
    use serde_json::{Map, Value, json};
    use std::{
        collections::{BTreeMap, BTreeSet},
        env, fs,
        path::{Path, PathBuf},
        process::{Command, ExitCode},
        thread,
        time::Duration,
    };
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    type Keys = BTreeSet<String>;
    type Lanes = BTreeSet<usize>;
    type Failure = (u64, usize, String, Value, String);

    fn source_matrix(requested: bool, source: &str) -> Result<bool> {
        if !requested {
            return Ok(false);
        }
        let object = format!("{source}:.github/actions/lean-cache-shards/run.mjs");
        let result = Command::new("git")
            .args(["rev-parse", "--verify", "--end-of-options", &object])
            .output()
            .map_err(|e| format!("cannot read compiler source action: {e}"))?;
        let worker = result.stdout.strip_suffix(b"\n").unwrap_or_default();
        if !result.status.success() || !crate::publication_policy::commit_id(worker) {
            return Err(format!("cannot read compiler source action at {source}").into());
        }
        Ok(use_matrix(requested, worker))
    }

    fn positive(name: &str) -> Result<Option<usize>> {
        let Some(raw) = env::var_os(name).filter(|v| !v.is_empty()) else {
            return Ok(None);
        };
        let value = raw
            .to_str()
            .ok_or("invalid compiler setting")?
            .trim()
            .parse::<usize>()?;
        if value == 0 {
            return Err(format!("{name} must be a positive integer").into());
        }
        Ok(Some(value))
    }

    struct Limits {
        maximum: Option<usize>,
        units: usize,
        shards: usize,
        matrix: bool,
    }

    struct Child {
        id: u64,
        since: String,
        first: usize,
        phase: String,
        outstanding: BTreeSet<usize>,
    }
    struct Batch {
        phase: String,
        inputs: Value,
    }

    struct Schedule {
        plan: Value,
        embedded: bool,
        required: Keys,
        graph: Value,
        lanes: Lanes,
        lane_units: Value,
        finished: Lanes,
        waiting: Keys,
        receipts: Value,
        attempts: BTreeMap<String, Vec<u64>>,
        active: BTreeMap<usize, Batch>,
        runs: Vec<Child>,
        serial: usize,
    }

    fn keys(value: &Value) -> Result<Keys> {
        Ok(value
            .as_object()
            .ok_or("compiler receipts must be keyed by unit")?
            .keys()
            .cloned()
            .collect())
    }

    impl Schedule {
        fn load(root: &Path) -> Result<Self> {
            let plan: Value = serde_json::from_slice(&fs::read(root.join("module-plan.json"))?)?;
            dispatch::check(&plan)?;
            let mut work: Value = serde_json::from_slice(&fs::read(root.join("pending.json"))?)?;
            let saved = work
                .as_object_mut()
                .ok_or("invalid pending work")?
                .remove("receipts");
            let embedded = saved.is_some();
            let receipts = match saved {
                Some(value) => value,
                None => pending::refresh(&plan, false, false)?.0,
            };
            pending::verify_schedule(&plan, &work, &receipts)?;
            let required: Keys = serde_json::from_value(work["units"].take())?;
            let waiting = required.difference(&keys(&receipts)?).cloned().collect();
            let units = &plan["compiler_dag"]["units"];
            let graph = Value::Object(
                required
                    .iter()
                    .map(|key| {
                        let u = &units[key];
                        (key.clone(), json!({"rank":u["rank"],"deps":u["deps"]}))
                    })
                    .collect(),
            );
            let lanes: Lanes = serde_json::from_value(work["lanes"].take())?;
            let total = plan["lanes"]
                .as_array()
                .ok_or("missing physical lanes")?
                .len();
            let finished = (0..total).filter(|i| !lanes.contains(i)).collect();
            Ok(Self {
                plan,
                embedded,
                required,
                graph,
                lanes,
                lane_units: work["lane_units"].take(),
                finished,
                waiting,
                receipts,
                attempts: BTreeMap::new(),
                active: BTreeMap::new(),
                runs: Vec::new(),
                serial: 0,
            })
        }

        fn busy(&self) -> bool {
            has_work(self.waiting.len(), self.lanes.len(), self.active.len())
        }

        fn snapshot(&self) -> Snapshot {
            let mut flying = [0, 0];
            for batch in self.active.values() {
                for input in batch.inputs.as_array().unwrap() {
                    match input.as_str() {
                        Some(key) => flying[0] += usize::from(self.receipts.get(key).is_none()),
                        None => {
                            flying[1] += usize::from(
                                !self.finished.contains(&(input.as_u64().unwrap() as usize)),
                            )
                        }
                    }
                }
            }
            Snapshot {
                done: [
                    self.required
                        .iter()
                        .filter(|k| self.receipts.get(*k).is_some())
                        .count(),
                    self.finished.len(),
                ],
                flying,
                active: self.active.len(),
            }
        }

        fn wave(&self, limits: &Limits, sent: usize) -> Result<Value> {
            let lanes: Map<_, _> = self
                .lanes
                .iter()
                .map(|n| {
                    let k = n.to_string();
                    let v = self.lane_units[&k].clone();
                    (k, v)
                })
                .collect();
            dispatch::plan(Wave {
                matrix: limits.matrix,
                active: self.active.len(),
                maximum: limits.maximum,
                unit_size: limits.units,
                shard_size: limits.shards,
                sent,
                serial: self.serial,
                graph: json!({"units":self.graph,"waiting":self.waiting,"received":keys(&self.receipts)?,"lanes":lanes}),
            })
        }

        fn groups(&self, groups: &Value) -> Result<Vec<Group>> {
            let mut scopes =
                pending::receipt_groups(&self.plan, &self.receipts, groups)?.into_iter();
            let mut assignments = Vec::new();
            for (index, group) in groups
                .as_array()
                .ok_or("missing compiler assignments")?
                .iter()
                .enumerate()
            {
                let scope = scopes.next().ok_or("missing compiler scope")?;
                let id = u64::try_from(
                    self.serial
                        .checked_add(index + 1)
                        .ok_or("compiler batch id overflow")?,
                )?;
                assignments.push((
                    id,
                    group[0]
                        .as_str()
                        .ok_or("invalid compiler phase")?
                        .to_string(),
                    serde_json::from_value(group[1].clone())?,
                    serde_json::from_value(scope)?,
                ));
            }
            if scopes.next().is_some() {
                return Err("extra compiler scope".into());
            }
            Ok(assignments)
        }

        fn activate(&mut self, child: Child, groups: Vec<Group>) -> Result<()> {
            if !accepts_run(child.id, self.runs.iter().any(|item| item.id == child.id)) {
                return Err("multiple assignments resolved to the same workflow run".into());
            }
            for (batch, phase, values, _) in groups {
                let number = usize::try_from(batch)?;
                for value in &values {
                    let removed = match phase.as_str() {
                        "units" => self.waiting.remove(value.as_str().ok_or("invalid unit")?),
                        "shards" => self
                            .lanes
                            .remove(&usize::try_from(value.as_u64().ok_or("invalid lane")?)?),
                        _ => false,
                    };
                    if !removed {
                        return Err("assignment was not pending".into());
                    }
                }
                if !assigned(
                    child.outstanding.contains(&number),
                    self.active.contains_key(&number),
                ) {
                    return Err("invalid active compiler batch".into());
                }
                self.active.insert(
                    number,
                    Batch {
                        phase,
                        inputs: Value::Array(values),
                    },
                );
                self.serial = number;
            }
            self.runs.push(child);
            Ok(())
        }

        fn recover(&mut self, failed: Vec<Failure>, matrix: bool) -> Result<()> {
            let shards = failed.iter().any(|f| f.2 == "shards");
            let (fresh, pending_work) = pending::refresh(&self.plan, self.embedded, shards)?;
            self.apply_refresh(failed, matrix, fresh, pending_work)
        }

        fn apply_refresh(
            &mut self,
            failed: Vec<Failure>,
            matrix: bool,
            fresh: Value,
            pending_work: Option<Value>,
        ) -> Result<()> {
            let mut affected = Keys::new();
            if matrix {
                let groups = Value::Array(
                    failed
                        .iter()
                        .map(|(_, _, phase, inputs, _)| json!([phase, inputs]))
                        .collect(),
                );
                for scope in pending::receipt_groups(&self.plan, &self.receipts, &groups)? {
                    affected.extend(keys(&scope)?);
                }
            }
            let mut running = Keys::new();
            for batch in self.active.values().filter(|batch| batch.phase == "units") {
                running.extend(serde_json::from_value::<Keys>(batch.inputs.clone())?);
            }
            let mut state = dispatch::recover(Recovery {
                matrix,
                required: self.required.clone(),
                received: keys(&self.receipts)?,
                running,
                waiting: self.waiting.clone(),
                lanes: self.lanes.clone(),
                finished: self.finished.clone(),
                affected,
                fresh: Some(keys(&fresh)?),
                pending: pending_work
                    .map(|p| serde_json::from_value(p["lanes"].clone()))
                    .transpose()?,
                attempts: std::mem::take(&mut self.attempts),
                failed: serde_json::from_value(json!(failed))?,
            })?;
            let retained: Keys = serde_json::from_value(state["received"].take())?;
            let receipts = self.receipts.as_object_mut().unwrap();
            receipts.extend(serde_json::from_value::<Map<String, Value>>(fresh)?);
            receipts.retain(|key, _| retained.contains(key));
            self.waiting = serde_json::from_value(state["waiting"].take())?;
            self.lanes = serde_json::from_value(state["lanes"].take())?;
            self.finished = serde_json::from_value(state["finished"].take())?;
            if let Some(error) = state["error"].as_str() {
                return Err(error.to_owned().into());
            }
            let counts: Vec<usize> = serde_json::from_value(state["counts"].take())?;
            if counts.len() != failed.len() {
                return Err("invalid recovery counts".into());
            }
            for ((run, _, _, values, outcome), count) in failed.into_iter().zip(counts) {
                eprintln!(
                    "Compiler run {run} ended {outcome}, {count} of {} inputs remain",
                    values.as_array().unwrap().len()
                );
            }
            self.attempts = serde_json::from_value(state["attempts"].take())?;
            Ok(())
        }
    }

    struct Publisher<'a> {
        api: Children,
        parent: u64,
        attempt: u64,
        limits: Limits,
        temp: &'a Path,
    }

    impl Publisher<'_> {
        fn send(&mut self, state: &mut Schedule, groups: Vec<Group>) -> Result<()> {
            let since = since()?;
            let first = usize::try_from(groups.first().ok_or("empty compiler dispatch")?.0)?;
            let directory = Scratch::named(self.temp, "compiler-dispatch")?;
            let path = directory.0.join(if self.limits.matrix {
                "compiler-matrix.json"
            } else {
                "receipts.json"
            });
            let (phase, assignment) = if self.limits.matrix {
                let jobs = matrix::compose(&groups, path.as_os_str())?;
                ("matrix".to_string(), serde_json::from_value(jobs)?)
            } else {
                let [(_, phase, inputs, scope)] = groups.as_slice() else {
                    return Err("invalid single assignment".into());
                };
                fs::write(&path, pending::resume_bytes(&serde_json::to_value(scope)?)?)?;
                (phase.clone(), inputs.clone())
            };
            let request = Dispatch {
                parent_run: self.parent.to_string(),
                parent_attempt: self.attempt.to_string(),
                source: state.plan["source"].as_str().unwrap().to_owned(),
                batch: first.try_into()?,
                phase: phase.clone(),
                assignment,
                dispatch_limit: None,
                inline_limit: None,
            };
            let encoded = dispatch::encode(request, path.as_os_str())?;
            if let Some(digest) = encoded["digest"].as_str() {
                let status = Command::new("node")
                    .args([
                        ".github/actions/lean-cache-shards/run.mjs",
                        "compiler-receipts-put",
                        digest,
                    ])
                    .arg(&path)
                    .status()?;
                if !status.success() {
                    return Err("compiler receipt upload failed".into());
                }
            }
            drop(directory);
            let id = self.api.submit(&encoded["payload"], first, &phase)?;
            let outstanding = groups
                .iter()
                .map(|group| usize::try_from(group.0))
                .collect::<std::result::Result<_, _>>()?;
            state.activate(
                Child {
                    id,
                    since,
                    first,
                    phase,
                    outstanding,
                },
                groups,
            )?;
            println!(
                "Dispatched compiler batches {first}–{} in run {id}",
                state.serial
            );
            Ok(())
        }

        fn poll(&mut self, state: &mut Schedule) -> Result<usize> {
            let earliest = state
                .runs
                .iter()
                .map(|r| r.since.as_str())
                .min()
                .ok_or("missing active compiler run")?;
            let rows = self.api.runs(earliest, all_pages(state.runs.len()))?;
            let recent: BTreeMap<u64, &Value> = rows
                .iter()
                .filter_map(|row| row["id"].as_u64().map(|id| (id, row)))
                .collect();
            let mut failed = Vec::new();
            let mut completed = 0;
            for run in &mut state.runs {
                let results = self.api.results(
                    run.id,
                    run.first,
                    &run.phase,
                    &run.outstanding,
                    recent.get(&run.id).copied(),
                    self.limits.matrix,
                )?;
                for (batch, conclusion) in results {
                    if !run.outstanding.remove(&batch) {
                        return Err("unexpected compiler batch result".into());
                    }
                    let slot = state
                        .active
                        .remove(&batch)
                        .ok_or("inactive compiler batch")?;
                    match outcome(conclusion == "success", slot.phase == "shards") {
                        Outcome::Restore => {
                            failed.push((run.id, batch, slot.phase, slot.inputs, conclusion))
                        }
                        accepted => {
                            let result = self.api.result(run.id, batch)?;
                            pending::accept_batch(&state.plan, &slot.phase, &slot.inputs, &result)?;
                            if matches!(accepted, Outcome::Shards) {
                                state
                                    .finished
                                    .extend(serde_json::from_value::<Lanes>(slot.inputs)?);
                            } else {
                                state
                                    .receipts
                                    .as_object_mut()
                                    .unwrap()
                                    .extend(serde_json::from_value::<Map<String, Value>>(result)?);
                            }
                        }
                    }
                    completed += 1;
                }
            }
            state.runs.retain(|run| !run.outstanding.is_empty());
            if !failed.is_empty() {
                state.recover(failed, self.limits.matrix)?;
            }
            Ok(completed)
        }

        fn execute(&mut self, state: &mut Schedule, progress: &Progress) -> Result<()> {
            while state.busy() {
                let mut sent = 0;
                let wait = loop {
                    let wave = state.wave(&self.limits, sent)?;
                    let wait = wave["wait"].as_bool().ok_or("missing wave wait decision")?;
                    let groups = state.groups(&wave["groups"])?;
                    if groups.is_empty() {
                        break wait;
                    }
                    sent += groups.len();
                    self.send(state, groups)?;
                    progress.report(state.snapshot(), false)?;
                    if wave["again"] != true {
                        break wait;
                    }
                };
                if sent > 0 && state.serial == sent {
                    progress.report(state.snapshot(), true)?;
                }
                let completed = self.poll(state)?;
                progress.report(state.snapshot(), completed > 0)?;
                if poll_later(wait, completed) {
                    thread::sleep(Duration::from_secs(30));
                }
            }
            Ok(())
        }
    }

    fn coordinate() -> Result<()> {
        check_publisher(false)?;
        let mut limits = Limits {
            maximum: positive("COMPILER_MAX_ACTIVE")?,
            units: positive("COMPILER_UNITS_PER_BATCH")?.unwrap_or(3),
            shards: positive("COMPILER_SHARDS_PER_BATCH")?.unwrap_or(1),
            matrix: env::var("COMPILER_DISPATCH_MATRICES").as_deref() == Ok("true"),
        };
        let temp = PathBuf::from(env::var_os("RUNNER_TEMP").ok_or("missing RUNNER_TEMP")?);
        if !temp.is_absolute() {
            return Err("RUNNER_TEMP must be an absolute path".into());
        }
        let mut state = Schedule::load(&temp.join("compiler-resume"))?;
        let dag = state.plan["compiler_dag"]["units"]
            .as_object()
            .unwrap()
            .len();
        let totals = [
            state.required.len(),
            state.finished.len() + state.lanes.len(),
        ];
        Progress::track(dag, totals, state.snapshot(), |progress| {
            let result = (|| -> Result<()> {
                if !state.busy() {
                    return Ok(());
                }
                let parent = positive("GITHUB_RUN_ID")?
                    .ok_or("missing parent run")?
                    .try_into()?;
                let attempt = positive("GITHUB_RUN_ATTEMPT")?
                    .ok_or("missing parent attempt")?
                    .try_into()?;
                limits.matrix =
                    source_matrix(limits.matrix, state.plan["source"].as_str().unwrap())?;
                let api = Children::new(&env::var("GITHUB_REPOSITORY")?, parent, attempt)?;
                Publisher {
                    api,
                    parent,
                    attempt,
                    limits,
                    temp: &temp,
                }
                .execute(&mut state, progress)
            })();
            (result, state.snapshot())
        })
    }

    pub(crate) fn run() -> ExitCode {
        match coordinate() {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("{error}");
                ExitCode::FAILURE
            }
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn source_protocol_limits_but_never_enables_matrix_dispatch() {
            let old = b"7e79944422d04e2b7f58beae50b513ee6d982d7c";
            let new = b"2ce68b529a7f86d586fc9f89bf889e7582d7e9f3";
            assert!(!use_matrix(true, old));
            assert!(!use_matrix(false, old));
            assert!(!use_matrix(false, new));
            assert!(use_matrix(true, new));
        }

        #[test]
        fn a_failed_matrix_refresh_preserves_siblings_and_limits_retries() {
            let stale = "a".repeat(64);
            let sibling = "b".repeat(64);
            let running = "c".repeat(64);
            let plan = json!({"compiler_dag":{"units":{
                (&stale):{"members":["A"],"deps":[]},
                (&sibling):{"members":["B"],"deps":[]},
                (&running):{"members":["C"],"deps":[]}
            }},"lanes":[["A"],["B"],["C"]],"shards":{
                "A":{"members":["A"]},"B":{"members":["B"]},"C":{"members":["C"]}
            }});
            let mut state = Schedule {
                plan,
                embedded: true,
                required: Keys::from([stale.clone(), sibling.clone(), running.clone()]),
                graph: Value::Null,
                lanes: Lanes::new(),
                lane_units: Value::Null,
                finished: Lanes::from([1]),
                waiting: Keys::new(),
                receipts: json!({(&stale):{},(&sibling):{}}),
                attempts: BTreeMap::new(),
                active: BTreeMap::from([(
                    3,
                    Batch {
                        phase: "units".into(),
                        inputs: json!([running]),
                    },
                )]),
                runs: Vec::new(),
                serial: 3,
            };
            // Only lane 0 is still missing. Lane 2 published despite its failed child.
            let failed = |run| {
                (
                    run,
                    1,
                    "shards".to_owned(),
                    json!([0]),
                    "failure".to_owned(),
                )
            };
            let before = vec![
                failed(41),
                (41, 2, "shards".to_owned(), json!([2]), "failure".to_owned()),
            ];
            let pending = Some(json!({"lanes":[0]}));
            state
                .apply_refresh(before, true, json!({}), pending.clone())
                .unwrap();
            assert_eq!(state.finished, Lanes::from([1, 2]));
            assert_eq!(state.lanes, Lanes::from([0]));
            assert_eq!(state.waiting, Keys::from([stale]));
            assert_eq!(keys(&state.receipts).unwrap(), Keys::from([sibling]));
            assert_eq!(
                state.attempts,
                BTreeMap::from([("shards/0".to_string(), vec![41])])
            );
            state.lanes.clear();
            state
                .apply_refresh(vec![failed(42)], true, json!({}), pending.clone())
                .unwrap();
            state.lanes.clear();
            let rejected = state
                .apply_refresh(vec![failed(43)], true, json!({}), pending)
                .unwrap_err();
            assert!(rejected.to_string().contains("child runs [41, 42, 43]"));
        }

        #[test]
        fn polling_is_scoped_to_the_live_child_set() {
            assert!(!has_work(0, 0, 0));
            assert!(has_work(0, 0, 1));
            assert!(!all_pages(80));
            assert!(all_pages(81));
            assert!(!accepts_run(0, false));
            assert!(!accepts_run(29, true));
            assert!(accepts_run(29, false));
            assert!(poll_later(true, 0));
            assert!(!poll_later(false, 0));
            assert!(!poll_later(true, 1));
        }
    }
}
