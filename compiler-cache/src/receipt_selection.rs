//! Choose a complete physical compiler output or the cached address for each Report dependency.
use crate::publication_policy::equal_bytes;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (expected@ == actual@ && complete && members>0)
))]
fn usable_origin(expected: &[u8], actual: &[u8], complete: bool, members: usize) -> bool {
    complete && members > 0 && equal_bytes(expected, actual)
}

#[cfg_attr(verus_keep_ghost,verus_spec(chosen => ensures
    physical.is_some() ==> chosen == physical,
    physical.is_none() ==> chosen == cached
))]
fn prefer_physical<T>(physical: Option<T>, cached: Option<T>) -> Option<T> {
    match physical {
        Some(output) => Some(output),
        None => cached,
    }
}

// The caller recognizes exactly one unsupported response. Decoding and
// materialization errors must propagate before this decision.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    match rows {
        Some(value) => result == Ok::<T, &str>(value),
        None => result is Err && result->Err_0@ == "report receipts require the rolling reader"@,
    }
))]
pub(crate) fn observed_response<T>(rows: Option<T>) -> Result<T, &'static str> {
    match rows {
        Some(value) => Ok(value),
        None => Err("report receipts require the rolling reader"),
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (known && !duplicate && selected==required)
))]
fn ready(known: bool, duplicate: bool, selected: usize, required: usize) -> bool {
    known && !duplicate && selected == required
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures ok == (remaining < prior)))]
pub(crate) fn contributes(prior: usize, remaining: usize) -> bool {
    remaining < prior
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::observer_io::fingerprint;
    use serde_json::json;
    use serde_json::{Map, Value};
    use std::collections::{BTreeMap, BTreeSet, VecDeque};
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    pub(crate) type Rows = Map<String, Value>;
    pub(crate) type Selected = BTreeMap<String, (String, String)>;
    pub(crate) type Inventory = BTreeMap<String, String>;

    pub(crate) fn field<'a>(row: &'a Value, key: &str) -> Result<&'a str> {
        row[key]
            .as_str()
            .ok_or_else(|| format!("invalid compiler {key}").into())
    }
    pub(crate) fn strings(v: &Value) -> Result<Vec<&str>> {
        v.as_array()
            .ok_or("missing compiler members")?
            .iter()
            .map(|s| s.as_str().ok_or_else(|| "invalid compiler member".into()))
            .collect()
    }
    pub(crate) fn units(plan: &Value) -> Result<&Rows> {
        plan["compiler_dag"]["units"]
            .as_object()
            .ok_or_else(|| "invalid compiler units".into())
    }
    // Only a complete set for the same cache ID, digest and archive size
    // represents one compiler output. Combining alternatives is unsound.
    #[derive(Default)]
    pub struct Physical(
        BTreeMap<String, BTreeMap<String, BTreeMap<(String, u64), BTreeSet<String>>>>,
    );
    impl Physical {
        pub(crate) fn record(
            &mut self,
            key: &str,
            id: &str,
            sha: &str,
            size: u64,
            members: impl IntoIterator<Item = String>,
        ) {
            self.0
                .entry(key.to_owned())
                .or_default()
                .entry(id.to_owned())
                .or_default()
                .entry((sha.to_owned(), size))
                .or_default()
                .extend(members);
        }
        fn select<'a>(&'a self, key: &str, id: &str, members: &[&str]) -> Option<&'a String> {
            let (actual, outputs) = self.0.get(key)?.get_key_value(id)?;
            outputs.iter().find_map(|((digest, _), present)| {
                usable_origin(
                    id.as_bytes(),
                    actual.as_bytes(),
                    members.iter().all(|m| present.contains(*m)),
                    members.len(),
                )
                .then_some(digest)
            })
        }
    }
    pub fn select(plan: &Value, cache: &Inventory, physical: &Physical) -> Result<Selected> {
        select_in_order(plan, cache, physical, |_| {})
    }

    fn select_in_order(
        plan: &Value,
        cache: &Inventory,
        physical: &Physical,
        mut emit: impl FnMut(&str),
    ) -> Result<Selected> {
        let units = units(plan)?;
        let mut remaining = BTreeMap::new();
        let mut reverse: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
        // TopologicalSorter encounters each node immediately before its
        // prerequisites. A later root may already have appeared as a dependency.
        let mut seen = BTreeSet::new();
        let mut encounter = Vec::new();
        for (key, unit) in units {
            let deps = strings(&unit["deps"])?;
            for name in std::iter::once(key.as_str()).chain(deps.iter().copied()) {
                if seen.insert(name) {
                    encounter.push(name);
                }
            }
            let mut unique = BTreeSet::new();
            for dep in &deps {
                if !units.contains_key(*dep) || !unique.insert(*dep) {
                    return Err("invalid compiler dependency".into());
                }
                reverse.entry(*dep).or_default().push(key);
            }
            remaining.insert(key.as_str(), deps.len());
        }
        let mut queue: VecDeque<_> = encounter
            .into_iter()
            .filter(|name| remaining[name] == 0)
            .collect();
        let mut selected = Selected::new();
        let mut visited = 0;
        while let Some(key) = queue.pop_front() {
            visited += 1;
            let unit = &units[key];
            let mut deps = strings(&unit["deps"])?;
            deps.sort_unstable();
            let parents: Vec<_> = deps
                .iter()
                .filter_map(|d| selected.get(*d).map(|(id, digest)| json!([d, id, digest])))
                .collect();
            if ready(
                units.contains_key(key),
                selected.contains_key(key),
                parents.len(),
                deps.len(),
            ) {
                let id = if unit.get("context").is_some() {
                    fingerprint(&json!(["lean-compiler-checkpoint-v3", key, parents]))?
                } else {
                    key.to_owned()
                };
                let members = strings(&unit["members"])?;
                if let Some(sha) =
                    prefer_physical(physical.select(key, &id, &members), cache.get(&id))
                {
                    emit(key);
                    selected.insert(key.to_owned(), (id, sha.clone()));
                }
            }
            for child in reverse.get(key).into_iter().flatten() {
                let count = remaining.get_mut(child).ok_or("unknown dependent")?;
                *count -= 1;
                if *count == 0 {
                    queue.push_back(child);
                }
            }
        }
        if visited != units.len() {
            return Err("compiler dependency cycle".into());
        }
        Ok(selected)
    }

    // The report reader already observed both inventories. Do not poll again or
    // apply the compiler inventory's address checks ahead of checked_receipts.
    pub(crate) fn observed_selection(
        plan: &Value,
        entries: &Rows,
        parts: &[Value],
        emit: impl FnMut(&str),
    ) -> Option<Selected> {
        for unit in units(plan).ok()?.values() {
            if strings(&unit["members"]).ok()?.is_empty() {
                return None;
            }
        }
        let mut cache = Inventory::new();
        for (id, entry) in entries {
            cache.insert(id.clone(), entry["sha256"].as_str()?.to_owned());
        }
        let mut physical = Physical::default();
        for part in parts {
            part["asset"].as_str()?;
            part["version"].as_str()?;
            let members = strings(&part["members"]).ok()?;
            for (key, origin) in part["origins"].as_object()? {
                let [Value::String(id), Value::String(sha), size] = origin.as_array()?.as_slice()
                else {
                    return None;
                };
                physical.record(
                    key,
                    id,
                    sha,
                    size.as_u64()?,
                    members.iter().copied().map(str::to_owned),
                );
            }
        }
        // Cycles, missing vertices and duplicate edges need graphlib's semantics.
        select_in_order(plan, &cache, &physical, emit).ok()
    }

    pub(crate) fn observed(units: Value, entries: Value, physical: Value) -> Result<Option<Value>> {
        let plan = json!({"compiler_dag": {"units": units}});
        let (Some(entries), Value::Array(mut parts)) = (entries.as_object(), physical) else {
            return Ok(None);
        };
        let Some(selected) = observed_selection(&plan, entries, &parts, |_| {}) else {
            return Ok(None);
        };
        for (index, part) in parts.iter_mut().enumerate() {
            part["index"] = json!(index);
        }
        let sizes = Value::Array(
            entries
                .iter()
                .map(|(id, entry)| json!({"id": id, "bytes": entry["bytes"]}))
                .collect(),
        );
        let mut result = complete_rows(&plan, &selected, &sizes, &parts)?;
        // Return references into the caller's snapshot. It retains the original
        // cache fields, physical objects and graphlib insertion order.
        for row in result
            .as_object_mut()
            .ok_or("invalid selected rows")?
            .values_mut()
        {
            let indices: Vec<_> = row["physical"]
                .as_array()
                .into_iter()
                .flatten()
                .map(|part| &part["index"])
                .collect();
            *row = json!([row["cache_id"], indices]);
        }
        Ok(Some(result))
    }

    pub(crate) fn unit_row(key: &str, unit: &Value) -> Result<Value> {
        let asset = format!("compiler-unit-{key}.tar.gz");
        let mut members = strings(&unit["members"])?;
        members.sort_unstable();
        Ok(
            json!({"key":asset,"asset":asset,"members":members,"fingerprint":key,"artifact_kind":"compiler"}),
        )
    }

    // Recover the complete, ordered ownership list for the selected address.
    // Two compressed alternatives cannot jointly cover one logical unit.
    pub(crate) fn complete_rows(
        plan: &Value,
        selected: &Selected,
        cache: &Value,
        parts: &[Value],
    ) -> Result<Value> {
        let mut sizes = BTreeMap::new();
        for entry in cache.as_array().ok_or("missing unit inventory")? {
            sizes.entry(field(entry, "id")?).or_insert(&entry["bytes"]);
        }
        let mut owners = BTreeMap::<&str, BTreeMap<u64, Vec<&Value>>>::new();
        for row in parts {
            for (key, address) in row["origins"]
                .as_object()
                .ok_or("missing physical origins")?
            {
                let Some((id, sha)) = selected.get(key) else {
                    continue;
                };
                if address[0] == *id && address[1] == *sha {
                    let size = address[2].as_u64().ok_or("invalid origin size")?;
                    owners
                        .entry(key)
                        .or_default()
                        .entry(size)
                        .or_default()
                        .push(row);
                }
            }
        }
        let mut receipts = Rows::new();
        for (key, (id, sha)) in selected {
            let mut row = unit_row(key, &units(plan)?[key])?;
            row["version"] = json!("actions-cache");
            row["cache_id"] = json!(id);
            row["sha256"] = json!(sha);
            if let Some(alternatives) = owners.get_mut(key.as_str()) {
                for (size, candidates) in alternatives {
                    let mut remaining: BTreeSet<_> =
                        strings(&row["members"])?.into_iter().collect();
                    fn order<'a>(r: &&'a Value) -> (Option<&'a str>, Option<&'a str>) {
                        (r["asset"].as_str(), r["version"].as_str())
                    }
                    candidates.sort_by_key(order);
                    let mut cover = Vec::new();
                    for &part in candidates.iter() {
                        let prior = remaining.len();
                        for member in strings(&part["members"])? {
                            remaining.remove(member);
                        }
                        if contributes(prior, remaining.len()) {
                            cover.push(part)
                        }
                        if remaining.is_empty() {
                            break;
                        }
                    }
                    if remaining.is_empty() {
                        row["physical"] = json!(cover);
                        row["bytes"] = json!(size);
                        break;
                    }
                }
            }
            if row.get("physical").is_none() {
                row["bytes"] =
                    (*sizes.get(id.as_str()).ok_or("missing selected unit size")?).clone();
            }
            receipts.insert(key.to_owned(), row);
        }
        Ok(Value::Object(receipts))
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn report_order_encounters_prerequisites_before_unrelated_roots() {
            let plan = json!({"compiler_dag":{"units":{
                "a":{"members":["A"],"deps":["z","b"]},
                "b":{"members":["B"],"deps":[]},
                "c":{"members":["C"],"deps":[]},
                "z":{"members":["Z"],"deps":[]}
            }}});
            let entries = json!({"a":{"sha256":"a"},"b":{"sha256":"b"},
                "c":{"sha256":"c"},"z":{"sha256":"z"}});
            let mut order = Vec::new();
            observed_selection(&plan, entries.as_object().unwrap(), &[], |key| {
                order.push(key.to_owned())
            })
            .unwrap();
            assert_eq!(order, ["z", "b", "c", "a"]);
        }

        #[test]
        fn observed_complete_cover_binds_the_child_before_cache_fallback() {
            let units = json!({
                "P": {"deps": [], "members": ["a", "b"]},
                "例😀": {"deps": ["P"], "context": "x", "members": ["c"]}
            });
            let child = "8383325228c5fee5c26241ee4c97723354cb735e49fceac9df4253049ce40d70";
            let entries = json!({"P": {"sha256": "cached", "bytes": 1},
                                 (child): {"sha256": "child", "bytes": 2}});
            let part = |asset: &str, member: &str, sha: &str, size: u64| {
                json!({"asset": asset, "version": "v", "members": [member],
                       "origins": {"P": ["P", sha, size]}})
            };
            let mut parts = vec![
                part("z", "a", "A", 3),
                part("x", "b", "A", 2),
                part("a", "b", "B", 3),
            ];
            let read = |rows: &[Value]| {
                observed(units.clone(), entries.clone(), json!(rows))
                    .unwrap()
                    .unwrap()
            };
            assert_eq!(read(&parts), json!({"P": ["P", []]}));
            parts.extend([
                part("x", "b", "A", 3),
                part("x", "b", "A", 3),
                part("a", "a", "B", 3),
            ]);
            assert_eq!(
                read(&parts),
                json!({"P": ["P", [3, 0]], "例😀": [child, []]})
            );
        }

        #[test]
        fn observed_missing_parent_blocks_children_and_invalid_graph_defers() {
            let mut units = json!({"P": {"deps": [], "members": ["a"]},
                                   "C": {"deps": ["P"], "members": ["b"]}});
            let entries = json!({"C": {"sha256": "cached", "bytes": 1}});
            assert_eq!(
                observed(units.clone(), entries.clone(), json!([])).unwrap(),
                Some(json!({}))
            );
            units["C"]["deps"] = json!(["P", "P"]);
            assert_eq!(observed(units, entries, json!([])).unwrap(), None);
        }
    }
}
