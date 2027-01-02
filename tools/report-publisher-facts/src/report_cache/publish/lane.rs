#![cfg(not(verus_keep_ghost))]
//! Reconstruct the writable subset from the observed compiler inventory.
//! Keep the full assignment separately for exact settlement.
use super::command::{Inspector, Job};
use crate::{
    coordinator_wave, owner_layout, paired,
    report_cache::{
        base::Reader,
        publish_compilers::Inputs,
        publish_inspector,
        publish_inventory::Inventory,
        publish_progress::{line, Progress},
        publish_ready::{Builder, Inspection, Plan},
        reuse::{self, Lane, Names, Result},
        reuse_groups,
        reuse_restore::Sources,
        reuse_units,
        unit_restore::Downloads,
    },
};
use serde::Deserialize;
use serde_json::{json, Map, Value};
use std::{collections::BTreeMap, fs, path::Path};

type Units = Vec<(String, Value)>;

pub(super) struct Wave<'a> {
    pub job: &'a Job<'a>,
    pub progress: &'a Progress,
    pub owned: &'a Names,
    pub checkout: &'a Value,
    pub snapshot: bool,
    pub pending: &'a mut Option<crate::report_shard::InstallMask>,
}

pub(super) fn resume(
    root: &Path,
    temp: &Path,
    tag: &str,
    targets: &Value,
    owned: &Names,
) -> Result<Names> {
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

pub(super) fn writes(
    scope: &Value,
    units: &Units,
    owned: &Names,
) -> Result<Option<Map<String, Value>>> {
    let ids = scope["unit_ids"]
        .as_object()
        .ok_or("missing assigned Report unit IDs")?;
    let mut result = Map::new();
    for (key, unit) in units {
        if ids.get(key) != Some(&unit["id"]) {
            continue;
        }
        let members = Vec::<String>::deserialize(&unit["members"])?;
        if !reuse_units::complete(&members, owned) {
            return Ok(None);
        }
        result.insert(key.clone(), unit.clone());
    }
    Ok(Some(result))
}

fn select(rows: &BTreeMap<String, &Value>, names: &Value) -> Result<Units> {
    let keys = Vec::<&str>::deserialize(names)?;
    Ok(keys
        .into_iter()
        .filter_map(|k| rows.get(k).map(|v| (k.to_owned(), (*v).clone())))
        .collect())
}

fn paired_rows(
    compiler: &Value,
    targets: &Value,
    physical: Units,
    owned: &Names,
    available: &Value,
) -> Result<BTreeMap<String, Value>> {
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

struct Build<'a, 'b> {
    inputs: &'a Inputs<'b>,
    external: Option<&'b Value>,
    inspector: &'a Inspector,
    installed: &'a mut BTreeMap<String, String>,
    compiler: &'a mut Reader,
}

impl Builder for Build<'_, '_> {
    fn prepare(&mut self, dependencies: &Names, reports: usize) -> Result<()> {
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
    ) -> Result<Option<String>> {
        self.inputs.progress.assign("independently ready", reports);
        self.inputs
            .install(available, dependencies, self.installed, self.compiler)
    }
    fn materialize(&mut self, reports: &Names, inputs: &Names) -> Result<Inspection> {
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

impl Wave<'_> {
    pub(super) fn publish(
        self,
        execution: &Value,
        compiler: &Value,
        tag: &str,
        inventory: Inventory,
        sources: &mut Sources<'_, Reader>,
    ) -> Result<bool> {
        let Inventory {
            mut available,
            rows,
            physical,
            receipts,
        } = inventory;
        let root = self.job.root;
        let targets = &self.checkout["targets"];
        let mut scope = execution["lanes"][self.job.index].clone();
        let assigned: Names = scope["unit_ids"]
            .as_object()
            .ok_or("missing Report unit IDs")?
            .keys()
            .cloned()
            .collect();
        let expected = Names::deserialize(&scope["owners"])?;
        let report_keys = owner_layout::keys(targets)?;
        let graph = coordinator_wave::fact_graph(root, targets, &report_keys)?;
        let units = coordinator_wave::select(compiler, targets, &receipts, &graph.0)?
            .into_iter()
            .map(serde_json::from_value)
            .collect::<serde_json::Result<Units>>()?;
        let Some(writes) = writes(&scope, &units, self.owned)? else {
            return Ok(false);
        };
        scope["unit_ids"]
            .as_object_mut()
            .unwrap()
            .retain(|k, _| writes.contains_key(k));
        let paired = paired_rows(compiler, targets, physical, self.owned, &available)?;
        let mut owners = Map::new();
        for name in &expected {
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
        self.progress.observe("restored", &cached)?;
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
            if members.is_subset(&state.confirmed) {
                state.published.insert(name);
            } else if members.is_subset(&state.restored) {
                pending.insert(name, members.difference(&state.confirmed).count());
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
            assigned.len(),
            state.published.len(),
            expected.len()
        ))?;
        fn keys(set: &Names) -> Vec<&str> {
            set.iter().map(String::as_str).collect()
        }
        Ok(reuse::settlement(
            &keys(&saved),
            &keys(&assigned),
            &keys(&state.published),
            &keys(&expected),
            false,
        )
        .0)
    }
}
