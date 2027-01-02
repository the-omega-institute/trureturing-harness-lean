//! Join inherited, physical and cached compiler outputs observed during one Report poll.
use std::collections::{BTreeMap, BTreeSet};
#[cfg(verus_keep_ghost)]
use vstd::{laws_cmp::obeys_cmp, prelude::*};

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> index < count && (!owner || index < physical),
))]
fn valid_reference(index: usize, count: usize, owner: bool, physical: usize) -> bool {
    index < count && (!owner || index < physical)
}

// An inherited group or an earlier physical owner keeps its row and position.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires obeys_cmp::<String>(),
    ensures known@ == old(known)@.insert(group),
        old(known)@.contains(group) ==> groups@ == old(groups)@,
        !old(known)@.contains(group) ==> groups@ == old(groups)@.push((group, groups@.last().1))
            && vstd::pervasive::cloned(*row, groups@.last().1),
))]
fn add_owner<T: Clone>(
    known: &mut BTreeSet<String>,
    groups: &mut Vec<(String, T)>,
    group: String,
    row: &T,
) {
    if known.insert(group.clone()) {
        groups.push((group, row.clone()));
    }
}

// Only entries and explicitly supplied gaps belong to the poll. All other
// fields, including the inventory's original timestamps, stay pinned.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires obeys_cmp::<K>(), entries_key != gaps_key,
    ensures
        snapshot@.contains_key(entries_key) && snapshot@[entries_key] == entries,
        snapshot@ == match gaps {
            Some(value) => old(snapshot)@.insert(entries_key, entries).insert(gaps_key, value),
            None => old(snapshot)@.insert(entries_key, entries),
        },
        forall|key: K| old(snapshot)@.contains_key(key) && key != entries_key
            && (key != gaps_key || gaps.is_none()) ==>
            snapshot@.contains_key(key) && #[trigger] snapshot@[key] == old(snapshot)@[key],
))]
fn apply_poll<K: Ord, T>(
    snapshot: &mut BTreeMap<K, T>,
    entries_key: K,
    entries: T,
    gaps_key: K,
    gaps: Option<T>,
) {
    snapshot.insert(entries_key, entries);
    if let Some(value) = gaps {
        snapshot.insert(gaps_key, value);
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{discover, receipt_rows, Releases, Selection};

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

    pub(crate) fn receipt_rows(
        plan: &Value,
        entries: Option<&Value>,
        parts: &[Value],
    ) -> Result<(
        Vec<String>,
        crate::receipt_selection::runtime::Selected,
        Value,
        Value,
    )> {
        let empty = serde_json::Map::new();
        let cache = match entries {
            Some(v) => v.as_object().ok_or("invalid compiler inventory")?,
            None => &empty,
        };
        let mut order = Vec::new();
        let selected = observed_selection(plan, cache, parts, |key| order.push(key.to_owned()))
            .ok_or("invalid compiler receipt graph or checkpoint")?;
        let sizes: Vec<_> = cache
            .iter()
            .map(|(id, row)| json!({"id":id,"bytes":row["bytes"]}))
            .collect();
        let mut raw = complete_rows(plan, &selected, &Value::Array(sizes), parts)?;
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
        let verified = checked(plan, &raw)?;
        Ok((order, selected, raw, verified))
    }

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

    // The coordinator consumes digests. An ordinary worker retains the
    // matching compiler rows as well, indexed once per archive.
    pub(crate) struct Selection<P> {
        pub(crate) groups: Pairs,
        pub(crate) addresses: Rows,
        project: P,
    }

    impl<P: FnMut(&Value, bool) -> Value> Selection<P> {
        pub(crate) fn inherit(plan: &Value, reply: Value, project: P) -> Result<Self> {
            let rows: Inherited = serde_json::from_value(reply)?;
            let mut selected = Self {
                groups: Vec::new(),
                addresses: Rows::new(),
                project,
            };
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
                let mut addresses = Rows::new();
                for (name, group) in members {
                    let row = owners
                        .get(&group)
                        .filter(|v| v.is_object())
                        .ok_or(MISSING)?;
                    let address = addresses
                        .entry(group)
                        .or_insert_with(|| (selected.project)(row, false));
                    if selected.addresses.insert(name, address.clone()).is_some() {
                        return Err(MISSING.into());
                    }
                }
            }
            Ok(selected)
        }

        pub(crate) fn historical(&mut self, rows: Rows) -> Result<()> {
            let mut indices: BTreeMap<_, _> = self
                .groups
                .iter()
                .enumerate()
                .map(|(i, (key, _))| (key.clone(), i))
                .collect();
            for (group, row) in rows {
                let address = (self.project)(&row, false);
                for name in strings(&row["members"])? {
                    self.addresses.insert(name.to_owned(), address.clone());
                }
                if let Some(index) = indices.remove(&group) {
                    self.groups[index].1 = row;
                } else {
                    self.groups.push((group, row));
                }
            }
            Ok(())
        }

        pub(crate) fn current(
            &mut self,
            plan: &mut Value,
            entries: Option<&Value>,
            parts: Vec<Value>,
            splits: impl FnOnce(&Value) -> Result<Rows>,
        ) -> Result<Pairs> {
            let (order, selected, mut raw, mut verified) = receipt_rows(plan, entries, &parts)?;
            let mut expected = json!({});
            if !parts.is_empty() {
                let ready = assembly_rows(plan, &selected, true)?;
                if ready.as_object().is_some_and(|o| !o.is_empty()) {
                    let original = std::mem::replace(&mut plan["shards"], ready);
                    let splits = splits(plan)?;
                    plan["shards"] = original;
                    physical::expand(plan, splits)?;
                }
                expected = assembly_rows(plan, &selected, true)?;
            }
            let mut ordered = Vec::with_capacity(order.len());
            let mut result = Vec::with_capacity(order.len());
            for key in order {
                // Move each receipt with its cover. Serializing through
                // json! here would copy every nested physical descriptor.
                ordered.push(Value::Array(vec![
                    Value::String(key.clone()),
                    raw[&key].take(),
                ]));
                let row = verified[&key].take();
                result.push((key, row));
            }
            let mut sources: Vec<_> = parts.iter().map(|row| (self.project)(row, false)).collect();
            if entries.is_some() {
                sources.extend(ordered.iter().map(|pair| (self.project)(&pair[1], true)));
            }
            let count = parts.len();
            let physical = Value::Array(parts);
            let observations = availability::current(
                plan["compiler_dag"]["units"].take(),
                physical.clone(),
                Value::Array(ordered),
                entries.cloned().unwrap_or(Value::Null),
                expected,
            )?;
            let mut seen = BTreeSet::new();
            for (name, index) in Vec::<(String, usize)>::deserialize(&observations["available"])? {
                if !super::valid_reference(index, sources.len(), false, count)
                    || !seen.insert(name.clone())
                {
                    return Err("invalid compiler availability index".into());
                }
                self.addresses.insert(name, sources[index].clone());
            }
            let mut known: BTreeSet<_> = self.groups.iter().map(|(name, _)| name.clone()).collect();
            for (group, index) in Vec::<(String, usize)>::deserialize(&observations["owners"])? {
                if !super::valid_reference(index, sources.len(), true, count) {
                    return Err("invalid compiler owner index".into());
                }
                super::add_owner(&mut known, &mut self.groups, group, &physical[index]);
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
        let mut selected = Selection::inherit(plan, reply, |row, _| row["sha256"].clone())?;
        let mut scoped = plan.clone();
        scoped["source_only"] = json!(true);
        let receipts = if coherent {
            let parts = releases.checkpoints(&scoped)?;
            let mut changes = sessions.request("report-compiler-inventory", &json!("poll"))?;
            if !changes["entries"].is_object() {
                return Err("missing compiler inventory".into());
            }
            let Value::Object(fields) = snapshot else {
                return Err("missing compiler inventory".into());
            };
            let mut pinned: Rows = fields.into_iter().collect();
            super::apply_poll(
                &mut pinned,
                "entries".to_owned(),
                changes["entries"].take(),
                "gaps".to_owned(),
                changes.get_mut("gaps").map(Value::take),
            );
            snapshot = Value::Object(pinned.into_iter().collect());
            selected.current(&mut scoped, Some(&snapshot["entries"]), parts, |plan| {
                releases.splits(plan)
            })?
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
