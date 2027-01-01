//! Join inherited, physical and cached compiler outputs observed during one Report poll.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> index < count && (!owner || index < physical),
))]
fn valid_reference(index: usize, count: usize, owner: bool, physical: usize) -> bool {
    index < count && (!owner || index < physical)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{discover, Releases};

#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::{
        availability,
        compiler_receipts::runtime::{assembly_rows, checked},
        coordinator_wave::Exchange,
        owner_layout, paired,
        receipt_selection::runtime::{complete_rows, field, observed_selection, strings},
        report_cache::physical,
    };
    use serde::Deserialize;
    use serde_json::{json, Value};
    use std::collections::{BTreeMap, BTreeSet};

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    type Rows = BTreeMap<String, Value>;
    type Pairs = Vec<(String, Value)>;
    const MISSING: &str = "invalid report-inherited-compilers response";

    pub(crate) trait Releases {
        fn checkpoints(&mut self, plan: &Value) -> Result<Vec<Value>>;
        fn splits(&mut self, ready: &Value) -> Result<Rows>;
        fn noncoherent(&mut self, plan: &Value) -> Result<Rows>;
        fn origins(&self) -> Value;
    }

    pub(crate) struct Inputs {
        pub(crate) available: Vec<String>,
        pub(crate) paired: Value,
        pub(crate) receipts: Pairs,
        pub(crate) snapshot: Value,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Inherited {
        physical: Vec<String>,
        members: BTreeMap<String, String>,
        seeds: BTreeMap<String, String>,
    }

    #[derive(Default)]
    struct Selection {
        // Each member needs only its owner's digest. Keep complete physical
        // rows in observation order for Report shard membership.
        groups: Pairs,
        addresses: Rows,
    }

    impl Selection {
        fn inherit(plan: &Value, rows: Inherited) -> Result<Self> {
            let mut selected = Self::default();
            let mut seen = BTreeSet::new();
            let inherited = &plan["inherited"];
            for group in rows.physical {
                if !seen.insert(group.clone()) {
                    return Err(MISSING.into());
                }
                let row = inherited.get(&group).ok_or(MISSING)?;
                selected.groups.push((group, row.clone()));
            }
            for (members, owners) in [
                (rows.members, inherited),
                (rows.seeds, &plan["compiler_dag"]["seeds"]["rows"]),
            ] {
                for (name, group) in members {
                    let row = owners
                        .get(&group)
                        .filter(|v| v.is_object())
                        .ok_or(MISSING)?;
                    if selected
                        .addresses
                        .insert(name, row["sha256"].clone())
                        .is_some()
                    {
                        return Err(MISSING.into());
                    }
                }
            }
            Ok(selected)
        }

        fn historical(&mut self, rows: Rows) -> Result<()> {
            let mut indices: BTreeMap<_, _> = self
                .groups
                .iter()
                .enumerate()
                .map(|(i, (key, _))| (key.clone(), i))
                .collect();
            for (group, row) in rows {
                for name in strings(&row["members"])? {
                    self.addresses
                        .insert(name.to_owned(), row["sha256"].clone());
                }
                if let Some(index) = indices.remove(&group) {
                    self.groups[index].1 = row;
                } else {
                    self.groups.push((group, row));
                }
            }
            Ok(())
        }

        fn current(
            &mut self,
            plan: &mut Value,
            entries: &Value,
            parts: Vec<Value>,
            releases: &mut impl Releases,
        ) -> Result<Pairs> {
            let cache = entries.as_object().ok_or("invalid compiler inventory")?;
            let mut order = Vec::new();
            let selected =
                observed_selection(plan, cache, &parts, |key| order.push(key.to_owned()))
                    .ok_or("invalid compiler receipt graph or checkpoint")?;
            let sizes: Vec<_> = cache
                .iter()
                .map(|(id, row)| json!({"id":id,"bytes":row["bytes"]}))
                .collect();
            let mut raw = complete_rows(plan, &selected, &Value::Array(sizes), &parts)?;
            for key in &order {
                let row = &mut raw[key];
                if row.get("physical").is_none() {
                    let entry = &cache[field(row, "cache_id")?];
                    for (k, v) in entry.as_object().ok_or("invalid compiler cache entry")? {
                        if row.get(k).is_some()
                            && matches!(k.as_str(), "cache_id" | "sha256" | "bytes" | "version")
                            && row[k] != *v
                        {
                            return Err("conflicting compiler cache entry".into());
                        }
                        row[k] = v.clone();
                    }
                }
            }
            let mut verified = checked(plan, &raw)?;
            let mut expected = json!({});
            if !parts.is_empty() {
                let ready = assembly_rows(plan, &selected, true)?;
                if ready.as_object().is_some_and(|o| !o.is_empty()) {
                    let original = std::mem::replace(&mut plan["shards"], ready);
                    let splits = releases.splits(plan)?;
                    plan["shards"] = original;
                    physical::expand(plan, splits)?;
                }
                expected = assembly_rows(plan, &selected, true)?;
            }
            let mut ordered = Vec::with_capacity(order.len());
            let mut result = Vec::with_capacity(order.len());
            for key in order {
                ordered.push(json!([key, raw[&key].take()]));
                result.push((key.clone(), verified[&key].take()));
            }
            let mut digests: Vec<_> = parts.iter().map(|row| row["sha256"].clone()).collect();
            digests.extend(ordered.iter().map(|pair| pair[1]["sha256"].clone()));
            let count = parts.len();
            let physical = Value::Array(parts);
            let observations = availability::current(
                plan["compiler_dag"]["units"].take(),
                physical.clone(),
                Value::Array(ordered),
                entries.clone(),
                expected,
            )?;
            let mut seen = BTreeSet::new();
            for (name, index) in Vec::<(String, usize)>::deserialize(&observations["available"])? {
                if !super::valid_reference(index, digests.len(), false, count)
                    || !seen.insert(name.clone())
                {
                    return Err("invalid compiler availability index".into());
                }
                self.addresses.insert(name, digests[index].clone());
            }
            let mut known: BTreeSet<_> = self.groups.iter().map(|(name, _)| name.clone()).collect();
            for (group, index) in Vec::<(String, usize)>::deserialize(&observations["owners"])? {
                if !super::valid_reference(index, digests.len(), true, count) {
                    return Err("invalid compiler owner index".into());
                }
                if known.insert(group.clone()) {
                    self.groups.push((group, physical[index].clone()));
                }
            }
            Ok(result)
        }
    }

    pub(crate) fn discover(
        plan: &Value,
        targets: &Value,
        deadline: u64,
        releases: &mut impl Releases,
        sessions: &mut impl Exchange,
    ) -> Result<Inputs> {
        let coherent = plan["compiler_dag"]["coherent"] == true;
        let mut snapshot = if coherent {
            sessions.request("report-compiler-inventory", &json!("snapshot"))?
        } else {
            json!({})
        };
        let inherited: Vec<_> = plan["inherited"]
            .as_object()
            .ok_or(MISSING)?
            .iter()
            .collect();
        if !snapshot["entries"].is_object() && coherent {
            return Err("missing compiler inventory".into());
        }
        let request = json!({"deadline_ns":deadline,"shards":plan["shards"],
            "inherited":inherited,"dag":plan.get("compiler_dag").cloned().unwrap_or_else(||json!({}))});
        let reply = sessions.request("report-inherited-compilers", &request)?;
        let mut selected = Selection::inherit(plan, serde_json::from_value(reply)?)?;
        let mut scoped = plan.clone();
        scoped["source_only"] = json!(true);
        let receipts = if coherent {
            let parts = releases.checkpoints(&scoped)?;
            let mut changes = sessions.request("report-compiler-inventory", &json!("poll"))?;
            if !changes["entries"].is_object() {
                return Err("missing compiler inventory".into());
            }
            snapshot["entries"] = changes["entries"].take();
            if changes.get("gaps").is_some() {
                snapshot["gaps"] = changes["gaps"].take();
            }
            selected.current(&mut scoped, &snapshot["entries"], parts, releases)?
        } else {
            selected.historical(releases.noncoherent(&scoped)?)?;
            Vec::new()
        };
        let keys = owner_layout::keys(targets)?;
        let available = selected.addresses.keys().cloned().collect();
        let pairs = paired::paired(
            plan["mathlib"].clone(),
            targets.clone(),
            serde_json::to_value(selected.groups)?,
            json!(keys.keys().collect::<Vec<_>>()),
            serde_json::to_value(selected.addresses)?,
        )?;
        let rows: Pairs = serde_json::from_value(pairs)?;
        let paired = Value::Object(rows.into_iter().collect());
        Ok(Inputs {
            available,
            paired,
            receipts,
            snapshot,
        })
    }
}
