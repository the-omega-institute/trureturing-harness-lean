//! Reconstruct the writable subset from the observed compiler inventory.
//! Keep the full assignment separately for exact settlement.
use std::collections::BTreeSet;
#[cfg(verus_keep_ghost)]
use vstd::{laws_cmp::obeys_cmp, prelude::*};

// The immutable assignment is read before any filtering. Selection can remove
// work from the current attempt, never from the receipts needed to settle it.
pub(super) struct Assignment {
    pub(super) units: BTreeSet<String>,
    pub(super) owners: BTreeSet<String>,
}

pub(super) struct Receipts {
    pub(super) saved: BTreeSet<String>,
    pub(super) published: BTreeSet<String>,
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    requires obeys_cmp::<String>(),
    ensures ok == (left@ <= right@),
))]
fn subset(left: &BTreeSet<String>, right: &BTreeSet<String>) -> bool {
    let mut entries = left.iter();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            obeys_cmp::<String>(),
            0 <= entries@.0 <= entries@.1.len(),
            entries@.1.to_set() == left@,
            forall|j:int| 0 <= j < entries@.0 ==>
                right@.contains(#[trigger] entries@.1[j]),
        decreases entries@.1.len() - entries@.0,
    ))]
    loop {
        let Some(name) = entries.next() else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|v:String| left@.contains(v) implies right@.contains(v) by {
                    let j = choose|j:int| 0 <= j < entries@.1.len() && entries@.1[j] == v;
                }
            }
            return true;
        };
        if !right.contains(name) {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(entries@.1[entries@.0 - 1] == *name);
                assert(entries@.1.contains(*name));
                assert(left@.contains(*name));
            }
            return false;
        }
    }
}

impl Assignment {
    #[cfg_attr(verus_keep_ghost, verus_spec(done =>
        requires obeys_cmp::<String>(),
        ensures done == (self.units@ == confirmed.saved@ && self.owners@ == confirmed.published@),
    ))]
    pub(super) fn settled(&self, confirmed: &Receipts) -> bool {
        let done = subset(&self.units, &confirmed.saved)
            && subset(&confirmed.saved, &self.units)
            && subset(&self.owners, &confirmed.published)
            && subset(&confirmed.published, &self.owners);
        #[cfg(verus_keep_ghost)]
        proof! {
            if done {
                assert(self.units@ =~= confirmed.saved@);
                assert(self.owners@ =~= confirmed.published@);
            }
        }
        done
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(result =>
        requires obeys_cmp::<String>(), run.requires((self,)),
        ensures
            result is Err ==> run.ensures((self,),Err(result->Err_0)),
            result == Ok::<bool,E>(true) ==>
                exists|r:Receipts| #[trigger] run.ensures((self,),Ok(Some(r))) &&
                    self.units@ == r.saved@ && self.owners@ == r.published@,
            result == Ok::<bool,E>(false) ==>
                run.ensures((self,), Ok(None)) ||
                exists|r:Receipts| #[trigger] run.ensures((self,),Ok(Some(r))) &&
                    (self.units@ != r.saved@ || self.owners@ != r.published@),
    ))]
    pub(super) fn execute<E>(
        &self,
        run: impl FnOnce(&Assignment) -> Result<Option<Receipts>, E>,
    ) -> Result<bool, E> {
        match run(self)? {
            None => Ok(false),
            Some(receipts) => Ok(self.settled(&receipts)),
        }
    }
}

enum Unit {
    Skip,
    Write,
    Outside,
}

#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    action == Unit::Outside <==> selected && !owned,
    action == Unit::Write <==> selected && owned,
    action == Unit::Skip <==> !selected,
))]
fn writable(selected: bool, owned: bool) -> Unit {
    if !selected {
        Unit::Skip
    } else if owned {
        Unit::Write
    } else {
        Unit::Outside
    }
}

enum Shard {
    Recovered,
    Publish,
    Waiting,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == Shard::Recovered <==> confirmed,
    result == Shard::Publish <==> !confirmed && restored,
    result == Shard::Waiting <==> !confirmed && !restored,
))]
fn shard(confirmed: bool, restored: bool) -> Shard {
    if confirmed {
        Shard::Recovered
    } else if restored {
        Shard::Publish
    } else {
        Shard::Waiting
    }
}

#[cfg(not(verus_keep_ghost))]
use super::command::{Inspector, Job};
#[cfg(not(verus_keep_ghost))]
use crate::{
    coordinator_wave, owner_layout, paired,
    report_cache::{
        base::Reader,
        publish_compilers::Inputs,
        publish_inspector,
        publish_inventory::Inventory,
        publish_progress::{line, Progress},
        publish_ready::{Builder, Inspection, Plan},
        reuse::{self, Lane, Names, Result as IoResult},
        reuse_groups,
        reuse_restore::Sources,
        reuse_units,
        unit_restore::Downloads,
    },
};
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::{json, Map, Value};
#[cfg(not(verus_keep_ghost))]
use std::{collections::BTreeMap, fs, path::Path};

#[cfg(not(verus_keep_ghost))]
type Units = Vec<(String, Value)>;

#[cfg(not(verus_keep_ghost))]
pub(super) struct Wave<'a> {
    pub job: &'a Job<'a>,
    pub progress: &'a Progress,
    pub owned: &'a Names,
    pub checkout: &'a Value,
    pub snapshot: bool,
    pub pending: &'a mut Option<crate::report_shard::InstallMask>,
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn resume(
    root: &Path,
    temp: &Path,
    tag: &str,
    targets: &Value,
    owned: &Names,
) -> IoResult<Names> {
    let path = temp.join("local-report-reuse.json");
    let mut seeded = Names::new();
    if !path.is_file() {
        return Ok(seeded);
    }
    let state = crate::unique_json::decode(&fs::read(path)?)?;
    let version = state.get("version").is_some_and(|v| v == tag);
    if !version {
        return Ok(seeded);
    }
    let modules = state["modules"]
        .as_object()
        .ok_or("missing checkpoint modules")?;
    for name in owned {
        let Some(row) = modules.get(name) else {
            continue;
        };
        let key = row.get("key").ok_or("missing checkpoint key")? == &targets[name]["key"];
        if !key {
            continue;
        }
        let files = row.get("files").ok_or("missing checkpoint files")?;
        let count = files.as_array().map_or(0, Vec::len);
        let current = count == 3 && *files == reuse::local_hashes(root, name)?;
        if super::seeded(owned.contains(name), version, key, count, current) {
            row.get("confirmed")
                .ok_or("missing checkpoint confirmation")?;
            seeded.insert(name.clone());
        }
    }
    Ok(seeded)
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn writes(
    scope: &Value,
    units: &Units,
    owned: &Names,
) -> IoResult<Option<Map<String, Value>>> {
    let ids = scope["unit_ids"]
        .as_object()
        .ok_or("missing assigned Report unit IDs")?;
    let mut result = Map::new();
    for (key, unit) in units {
        let selected = ids.get(key) == Some(&unit["id"]);
        let contained = selected
            && reuse_units::complete(&Vec::<String>::deserialize(&unit["members"])?, owned);
        match writable(selected, contained) {
            Unit::Outside => return Ok(None),
            Unit::Skip => continue,
            Unit::Write => {
                result.insert(key.clone(), unit.clone());
            }
        }
    }
    Ok(Some(result))
}

#[cfg(not(verus_keep_ghost))]
fn select(rows: &BTreeMap<String, &Value>, names: &Value) -> IoResult<Units> {
    let keys = Vec::<&str>::deserialize(names)?;
    Ok(keys
        .into_iter()
        .filter_map(|k| rows.get(k).map(|v| (k.to_owned(), (*v).clone())))
        .collect())
}

#[cfg(not(verus_keep_ghost))]
fn paired_rows(
    compiler: &Value,
    targets: &Value,
    physical: Units,
    owned: &Names,
    available: &Value,
) -> IoResult<BTreeMap<String, Value>> {
    let mut hashes = Map::new();
    for (name, row) in available.as_object().ok_or("invalid compiler inventory")? {
        if !row.is_object() {
            return Err("invalid compiler availability row".into());
        }
        hashes.insert(name.clone(), row["sha256"].clone());
    }
    let result = paired::paired(
        compiler["mathlib"].clone(),
        targets.clone(),
        serde_json::to_value(physical)?,
        json!(owned),
        Value::Object(hashes),
    )?;
    Ok(serde_json::from_value::<Units>(result)?
        .into_iter()
        .collect())
}

#[cfg(not(verus_keep_ghost))]
struct Build<'a, 'b> {
    inputs: &'a Inputs<'b>,
    external: Option<&'b Value>,
    inspector: &'a Inspector,
    installed: &'a mut BTreeMap<String, String>,
    compiler: &'a mut Reader,
}

#[cfg(not(verus_keep_ghost))]
impl Builder for Build<'_, '_> {
    fn prepare(&mut self, dependencies: &Names, reports: usize) -> IoResult<()> {
        self.inputs.progress.activity(
            "restore verified compiler inputs",
            &format!("{} inputs for {reports} reports", dependencies.len()),
        )?;
        publish_inspector::prepare(self.inputs.root, dependencies, self.external)
    }
    fn install(
        &mut self,
        available: &Value,
        dependencies: &Names,
        reports: &Names,
    ) -> IoResult<Option<String>> {
        self.inputs.progress.assign("independently ready", reports);
        self.inputs
            .install(available, dependencies, self.installed, self.compiler)
    }
    fn materialize(&mut self, reports: &Names, inputs: &Names) -> IoResult<Inspection> {
        let root = self.inputs.root;
        publish_inspector::materialize(
            root,
            self.inspector.command(root),
            reports,
            inputs,
            self.inputs.progress,
        )
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn obligations(original: &Value) -> IoResult<Assignment> {
    Ok(Assignment {
        units: original["unit_ids"]
            .as_object()
            .ok_or("missing Report unit IDs")?
            .keys()
            .cloned()
            .collect(),
        owners: Names::deserialize(&original["owners"])?,
    })
}

#[cfg(not(verus_keep_ghost))]
impl Wave<'_> {
    pub(super) fn publish(
        self,
        execution: &Value,
        compiler: &Value,
        tag: &str,
        inventory: Inventory,
        sources: &mut Sources<'_, Reader>,
    ) -> IoResult<bool> {
        let original = &execution["lanes"][self.job.index];
        obligations(original)?.execute(|owed| {
            self.attempt(original, owed, execution, compiler, tag, inventory, sources)
        })
    }

    fn attempt(
        self,
        original: &Value,
        owed: &Assignment,
        execution: &Value,
        compiler: &Value,
        tag: &str,
        inventory: Inventory,
        sources: &mut Sources<'_, Reader>,
    ) -> IoResult<Option<Receipts>> {
        let Inventory {
            mut available,
            rows,
            physical,
            receipts,
        } = inventory;
        let root = self.job.root;
        let targets = &self.checkout["targets"];
        let mut scope = original.clone();
        let report_keys = owner_layout::keys(targets)?;
        let graph = coordinator_wave::fact_graph(root, targets, &report_keys)?;
        let units = coordinator_wave::select(compiler, targets, &receipts, &graph.0)?
            .into_iter()
            .map(serde_json::from_value)
            .collect::<serde_json::Result<Units>>()?;
        let Some(writes) = writes(&scope, &units, self.owned)? else {
            return Ok(None);
        };
        scope["unit_ids"]
            .as_object_mut()
            .unwrap()
            .retain(|k, _| writes.contains_key(k));
        let paired = paired_rows(compiler, targets, physical, self.owned, &available)?;
        let mut owners = Map::new();
        for name in &owed.owners {
            if let Some(row) = paired.get(name) {
                if reuse_units::complete(&Vec::<String>::deserialize(&row["members"])?, self.owned)
                {
                    owners.insert(name.clone(), row.clone());
                }
            }
        }
        let mut source_shards = Map::new();
        if let Some(keys) = scope.get("source_shards") {
            for key in Vec::<String>::deserialize(keys)? {
                if let Some(row) = paired.get(&key) {
                    source_shards.insert(key, row.clone());
                }
            }
        }
        let mut lane_targets = Map::new();
        for (name, key) in report_keys {
            lane_targets.insert(name, json!({"key":key}));
        }
        let lane = Lane {
            source: self.job.source.into(),
            lane: self.job.index,
            width: execution["lanes"]
                .as_array()
                .ok_or("missing Report lanes")?
                .len(),
            scope,
            modules: coordinator_wave::module_rows(self.checkout)?,
            targets: Value::Object(lane_targets),
            plan: json!({"kind":"report","version":tag,"mathlib":compiler["mathlib"],"source_only":true,
                "shards":owners,"source_shards":source_shards,"report_units":writes,"fact_graph":graph}),
        };
        let mut seeded = resume(root, self.job.temp, tag, targets, self.owned)?;
        let reads = select(
            &units.iter().map(|(k, v)| (k.clone(), v)).collect(),
            &lane.scope["read_units"],
        )?;
        let mut cached = Downloads::new()?.reports(
            root,
            &lane,
            &reads,
            &(self.owned - &seeded),
            true,
            self.pending,
        )?;
        self.progress.restored(&cached)?;
        seeded.extend(cached.iter().cloned());
        let mut state = sources.ordinary(root, &lane, self.owned, seeded, self.progress)?;
        let plan = Plan::new(targets)?;
        let inputs = Inputs {
            root,
            modules: &self.checkout["modules"],
            targets,
            rows: &rows,
            progress: self.progress,
            snapshot: self.snapshot,
            deadline: sources.compiler_deadline,
        };
        let mut installed = BTreeMap::new();
        let mut generate = |missing: &Names, reader: &mut Reader| {
            let mut builder = Build {
                inputs: &inputs,
                external: self.checkout.get("external").filter(|v| !v.is_null()),
                inspector: &self.job.inspector,
                installed: &mut installed,
                compiler: reader,
            };
            plan.generate(&mut available, missing, &mut builder)
        };
        state
            .restored
            .extend(generate(&(self.owned - &state.restored), sources.compiler)?);
        let saved = {
            let mut downloads = Downloads::new()?;
            reuse_units::save_with_parents(
                root,
                &lane,
                &mut state.restored,
                &mut |parent, missing| {
                    if parent {
                        return downloads.reports(
                            root,
                            &lane,
                            &units,
                            missing,
                            false,
                            self.pending,
                        );
                    }
                    let mut restored = sources.parents(root, &lane, missing)?;
                    restored.extend(generate(&(missing - &restored), sources.compiler)?);
                    Ok(restored)
                },
            )?
        };
        for key in &saved {
            cached.extend(Vec::<String>::deserialize(
                &lane.plan["report_units"][key]["members"],
            )?);
        }
        self.progress.cached(cached.len());
        let mut pending = BTreeMap::new();
        for (name, row) in owners {
            let members = Names::deserialize(&row["members"])?;
            match shard(
                subset(&members, &state.confirmed),
                subset(&members, &state.restored),
            ) {
                Shard::Recovered => {
                    state.published.insert(name);
                }
                Shard::Publish => {
                    pending.insert(name, members.difference(&state.confirmed).count());
                }
                Shard::Waiting => (),
            }
        }
        self.progress.inventory(pending.values().sum())?;
        if !pending.is_empty() {
            reuse_groups::publish(
                root,
                &lane,
                &mut state,
                sources.reports,
                sources.report_deadline,
                Some(self.progress),
            )?;
            for (name, count) in pending {
                if state.published.contains(&name) {
                    self.progress.settled(count)?;
                }
            }
        }
        line(&format!(
            "Report worker confirmed {}/{} compiler units and {}/{} physical Report shards.",
            saved.len(),
            owed.units.len(),
            state.published.len(),
            owed.owners.len()
        ))?;
        Ok(Some(Receipts {
            saved,
            published: state.published,
        }))
    }
}
