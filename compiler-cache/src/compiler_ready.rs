//! Select runnable batches from the controller's current receipt snapshot.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (units > 0 && shards > 0 && slots > 0 && limit > 0 && limit <= 256)
))]
fn valid_limits(units: usize, shards: usize, slots: usize, limit: usize) -> bool {
    units > 0 && shards > 0 && slots > 0 && (1 <= limit && limit <= 256)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (next > 0 && used + next <= cap && !parallel)
))]
fn can_extend(used: usize, next: usize, cap: usize, parallel: bool) -> bool {
    next > 0 && used <= cap && next <= cap - used && !parallel
}

#[cfg_attr(verus_keep_ghost, verus_spec(count => ensures
    count <= cap,
    count <= desired || desired < 3 || desired < (cap as int + 1) / 2,
    cap > 0 ==> count > 0,
    desired >= cap ==> count == cap,
    cap >= 3 ==> count >= 3,
    count * 2 >= cap
))]
fn batch_target(cap: usize, desired: usize) -> usize {
    let half = cap / 2 + cap % 2;
    let minimum = if half > 3 { half } else { 3 };
    let target = if minimum > desired { minimum } else { desired };
    if target < cap { target } else { cap }
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use serde::Deserialize;
    use serde_json::{Value, json};
    use std::{
        cmp::Reverse,
        collections::{BTreeMap, BTreeSet},
        error::Error,
        ffi::OsStr,
        fs,
        process::ExitCode,
    };

    type Keys = BTreeSet<String>;
    type Units = BTreeMap<String, Unit>;
    type Lanes = BTreeMap<usize, Keys>;

    #[derive(Deserialize)]
    struct Unit {
        rank: u64,
        deps: Keys,
    }

    #[derive(Deserialize, PartialEq)]
    #[serde(rename_all = "lowercase")]
    enum Mode {
        Dispatch,
        Omega,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Request {
        units: Units,
        waiting: Vec<String>,
        received: Keys,
        lanes: Lanes,
        mode: Mode,
        unit_size: usize,
        shard_size: usize,
        slots: Option<usize>,
        limit: usize,
    }

    struct Graph {
        units: Units,
        successors: BTreeMap<String, Vec<String>>,
        cap: usize,
    }

    impl Graph {
        fn new(units: Units, cap: usize) -> Self {
            let mut successors = BTreeMap::<String, Vec<String>>::new();
            for (child, row) in &units {
                for parent in &row.deps {
                    successors
                        .entry(parent.clone())
                        .or_default()
                        .push(child.clone());
                }
            }
            Self {
                units,
                successors,
                cap,
            }
        }

        fn batch(&self, waiting: &Keys, receipts: &Keys, slots: usize) -> Vec<String> {
            let mut ready: Vec<_> = waiting
                .iter()
                .filter(|key| self.units[*key].deps.is_subset(receipts))
                .collect();
            if ready.is_empty() {
                return Vec::new();
            }
            ready.sort_unstable_by_key(|k| (Reverse(self.units[*k].rank), *k));
            let runners = waiting.len().div_ceil(self.cap).min(slots);
            let target = batch_target(self.cap, ready.len().div_ceil(runners));
            let mut selected = Vec::new();
            let mut available = receipts.clone();
            for root in ready {
                let mut key = root;
                loop {
                    selected.push(key.clone());
                    available.insert(key.clone());
                    if selected.len() == self.cap {
                        break;
                    }
                    let Some([child]) = self.successors.get(key).map(Vec::as_slice) else {
                        break;
                    };
                    if !waiting.contains(child)
                        || available.contains(child)
                        || !self.units[child].deps.is_subset(&available)
                    {
                        break;
                    }
                    key = child;
                }
                if selected.len() >= target {
                    break;
                }
            }
            selected
        }

        // Coalesce whole waves only until another worker or a physical lane can start.
        fn serial_prefix(
            &self,
            mut waiting: Keys,
            mut received: Keys,
            slots: usize,
            lanes: &Lanes,
        ) -> Vec<String> {
            let mut prefix = Vec::new();
            while !waiting.is_empty() && prefix.len() < self.cap {
                let batch = self.batch(&waiting, &received, slots);
                for key in &batch {
                    waiting.remove(key);
                }
                let parallel = waiting
                    .iter()
                    .any(|key| self.units[key].deps.is_subset(&received));
                if !can_extend(prefix.len(), batch.len(), self.cap, parallel) {
                    break;
                }
                received.extend(batch.iter().cloned());
                prefix.extend(batch);
                if lanes.values().any(|deps| deps.is_subset(&received)) {
                    break;
                }
            }
            let keys: Keys = prefix.iter().cloned().collect();
            if prefix
                .iter()
                .any(|k| self.units[k].deps.intersection(&keys).nth(1).is_some())
            {
                prefix
            } else {
                Vec::new()
            }
        }
    }

    fn select(req: Request) -> Result<Vec<Value>, Box<dyn Error>> {
        let Request {
            units,
            waiting,
            mut received,
            mut lanes,
            mode,
            unit_size,
            shard_size,
            slots,
            limit,
        } = req;
        let mut slots = slots.unwrap_or(usize::MAX);
        if !valid_limits(unit_size, shard_size, slots, limit) {
            return Err("invalid compiler batch limits".into());
        }
        let count = waiting.len();
        let mut waiting: Keys = waiting.into_iter().collect();
        if waiting.len() != count
            || !waiting.is_disjoint(&received)
            || !waiting.iter().all(|k| units.contains_key(k))
        {
            return Err("invalid pending compiler units".into());
        }
        let omega = mode == Mode::Omega;
        if omega && (slots != 1 || !lanes.is_empty()) {
            return Err("expected one serial Omega worker".into());
        }
        let graph = Graph::new(units, unit_size);
        let mut result = Vec::new();
        while omega || (result.len() < limit && slots > 0) {
            let ready: Vec<_> = lanes
                .iter()
                .filter(|(_, deps)| deps.is_subset(&received))
                .take(shard_size)
                .map(|(id, _)| *id)
                .collect();
            if ready.is_empty() {
                if waiting.is_empty() {
                    break;
                }
                let mut group = Vec::new();
                if !omega
                    && graph
                        .units
                        .keys()
                        .all(|k| received.contains(k) || waiting.contains(k))
                {
                    group = graph.serial_prefix(waiting.clone(), received.clone(), slots, &lanes);
                }
                if group.is_empty() {
                    group = graph.batch(&waiting, &received, slots);
                }
                if group.is_empty() {
                    if omega {
                        return Err("Omega assignment lacks prerequisite receipts".into());
                    }
                    break;
                }
                for key in &group {
                    waiting.remove(key);
                }
                if omega {
                    received.extend(group.iter().cloned());
                }
                result.push(json!(["units", group]));
            } else {
                for lane in &ready {
                    lanes.remove(lane);
                }
                result.push(json!(["shards", ready]));
            }
            if !omega {
                slots -= 1;
            }
        }
        Ok(result)
    }

    pub(crate) fn dispatch(graph: Value) -> Result<Vec<Value>, Box<dyn Error>> {
        select(serde_json::from_value(graph)?)
    }

    pub fn run(input: &OsStr) -> ExitCode {
        let batches =
            || -> Result<_, Box<dyn Error>> { select(serde_json::from_slice(&fs::read(input)?)?) };
        match batches() {
            Ok(groups) => {
                println!("{}", Value::Array(groups));
                ExitCode::SUCCESS
            }
            Err(error) => {
                eprintln!("{error}");
                ExitCode::FAILURE
            }
        }
    }
}
