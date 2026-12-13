//! Compiler ownership and live receipts before dependency scheduling.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(limit => ensures limit == 250))]
fn cold_limit() -> u64 {
    250
}

#[cfg_attr(verus_keep_ghost, verus_spec(split => ensures
    split == (!finished && !resumed && !confirmed && count > 250)
))]
fn split_cold(finished: bool, resumed: bool, confirmed: bool, count: usize) -> bool {
    !finished && !resumed && !confirmed && count > cold_limit() as usize
}

#[cfg_attr(verus_keep_ghost, verus_spec(query => ensures
    query == (resumed || unmatched)
))]
fn measured(resumed: bool, unmatched: bool) -> bool {
    resumed || unmatched
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use crate::module_promotion::runtime::{
        confirmed_rows, expand, load_splits, publication_inputs, recover_rows,
    };
    use crate::shard_plan::runtime::{cold_groups, compiler_groups};
    use crate::staged_compiler::runtime::matches_plan;
    use serde::Deserialize;
    use serde_json::{Value, json};
    use std::{
        collections::{BTreeMap, BTreeSet},
        error::Error,
        ffi::OsStr,
        fs,
        process::ExitCode,
    };

    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    type Rows = BTreeMap<String, Value>;

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Request {
        source: String,
        mathlib: String,
        mathlib_version: String,
        capacity: u64,
        targets: Rows,
        #[serde(default)]
        base: Value,
        #[serde(default)]
        legacy: Value,
    }

    fn observe(plan: &Value, previous: &Value, existing: &mut Rows) -> Result<()> {
        let mut matching = Rows::new();
        for (group, shard) in plan["shards"]
            .as_object()
            .ok_or("missing compiler shards")?
        {
            if !existing.contains_key(group) && matches_plan(&previous[group], shard, false) {
                matching.insert(group.clone(), previous[group].clone());
            }
        }
        existing.extend(confirmed_rows(&matching, false)?);
        let mut lookup = plan.clone();
        let missing = lookup["shards"]
            .as_object_mut()
            .ok_or("missing compiler shards")?;
        missing.retain(|name, _| !existing.contains_key(name));
        if !missing.is_empty() {
            let recovered: Rows = serde_json::from_value(recover_rows(&lookup)?)?;
            for (name, row) in recovered {
                if matches_plan(&row, &plan["shards"][&name], false) {
                    existing.insert(name, row);
                }
            }
        }
        Ok(())
    }

    fn cold(
        plan: &mut Value,
        finished: bool,
        resumed: bool,
        previous: &Value,
        existing: &mut Rows,
    ) -> Result<()> {
        let mut splits = Rows::new();
        let mut children = BTreeSet::new();
        for (name, row) in plan["shards"]
            .as_object()
            .ok_or("missing compiler shards")?
        {
            let members = row["members"]
                .as_array()
                .ok_or("missing compiler members")?;
            if split_cold(
                finished,
                resumed,
                existing.contains_key(name),
                members.len(),
            ) {
                let layout = cold_groups(name, members, cold_limit())?;
                children.extend(
                    layout
                        .as_object()
                        .ok_or("invalid cold groups")?
                        .keys()
                        .cloned(),
                );
                splits.insert(name.clone(), layout);
            }
        }
        if splits.is_empty() {
            return Ok(());
        }
        expand(plan, splits)?;
        // A cold child can already have a measured byte split from an earlier attempt.
        let mut lookup = plan.clone();
        lookup["shards"]
            .as_object_mut()
            .ok_or("missing children")?
            .retain(|key, _| children.contains(key));
        expand(plan, load_splits(&lookup)?)?;
        observe(plan, previous, existing)
    }

    pub(crate) fn layout(req: Value) -> Result<Value> {
        recover(serde_json::from_value(req)?)
    }

    fn recover(req: Request) -> Result<Value> {
        let Request {
            source,
            mathlib,
            mathlib_version,
            capacity,
            mut targets,
            base,
            legacy,
        } = req;
        let version = format!("lean-modules-{source}");
        let recovered = publication_inputs(
            json!({"kind":"compiler","source":source,"mathlib":mathlib,
            "mathlib_version":mathlib_version,"capacity":capacity,"targets":targets,"base":base,"legacy":legacy}),
        )?;
        let base = &recovered["base"];
        let previous = if base.is_null() {
            json!({})
        } else {
            base["shards"].clone()
        };
        let finished = recovered["finished"] == true;
        let checkpoint = &recovered["layout"];
        let resumed = !checkpoint.is_null();
        if recovered["historical_index"] == true {
            let mut plan = base.clone();
            plan["kind"] = json!("compiler");
            plan["historical_index"] = json!(true);
            plan["lanes"] = json!([]);
            plan["inherited"] = previous;
            return Ok(json!({"plan":plan,"finished":true,"resumed":false,"base":base}));
        }
        let groups = if finished {
            let mut groups = Rows::new();
            for (name, row) in previous.as_object().ok_or("invalid prior groups")? {
                groups.insert(name.clone(), row["members"].clone());
            }
            json!(groups)
        } else {
            checkpoint["groups"].clone()
        };
        let allocation = compiler_groups(
            json!({"kind":"compiler","mathlib":mathlib,"mathlib_version":mathlib_version,
            "capacity":recovered["capacity"],"workers":1,"legacy":recovered["legacy"],"previous":previous,
            "targets":targets,"groups":groups}),
        )?;
        for (name, row) in allocation["shards"]
            .as_object()
            .ok_or("missing allocated groups")?
        {
            for member in row["members"].as_array().ok_or("missing members")? {
                targets
                    .get_mut(member.as_str().ok_or("invalid member")?)
                    .ok_or("unknown member")?["shard"] = json!(name);
            }
        }
        let mut plan = json!({"schema":"lean-module-shards-v1","kind":"compiler","source":source,"version":version,
            "mathlib":mathlib,"mathlib_version":mathlib_version,"capacity":recovered["capacity"],"targets":targets,
            "shards":allocation["shards"],"base_version":base["version"],"source_only":finished||resumed});
        let combined = if base.get("kind").is_none() {
            &base["version"]
        } else {
            &base["combined_report_version"]
        };
        if combined.is_string() {
            plan["combined_report_version"] = combined.clone();
        }
        let unmatched = plan["shards"]
            .as_object()
            .ok_or("missing shards")?
            .iter()
            .any(|(name, row)| !matches_plan(&previous[name], row, false));
        if measured(resumed, unmatched) {
            let splits = load_splits(&plan)?;
            expand(&mut plan, splits)?;
        }
        let mut prior = previous.clone();
        if resumed {
            for (name, row) in checkpoint["partials"]
                .as_object()
                .ok_or("missing checkpoint partials")?
            {
                prior[name] = row.clone();
            }
        }
        let mut existing = Rows::new();
        observe(&plan, &prior, &mut existing)?;
        cold(&mut plan, finished, resumed, &previous, &mut existing)?;
        plan["inherited"] = json!(existing);
        Ok(
            json!({"plan":plan,"finished":finished,"resumed":resumed,"sizes":allocation["sizes"],
            "legacy":recovered["legacy"],"base":base}),
        )
    }

    pub fn run(path: &OsStr) -> ExitCode {
        let outcome = fs::read(path)
            .map_err(Into::into)
            .and_then(|bytes| recover(serde_json::from_slice(&bytes)?));
        match outcome {
            Ok(value) => {
                println!("{value}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("compiler layout: {e}");
                ExitCode::FAILURE
            }
        }
    }
}
