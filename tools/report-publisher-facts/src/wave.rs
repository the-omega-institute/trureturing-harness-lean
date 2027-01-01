//! Project the selected Report lanes onto the exact inputs consumed by each worker.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> selected@ == observed@,
))]
fn same_unit(selected: &[u8], observed: &[u8]) -> bool {
    crate::inspector_rows::equal_bytes(selected, observed)
}

// Each observation corresponds to a module in the regrouped lane. A cached
// unit and both generations of Release inputs can coexist for the same module.
struct Sources {
    unit: bool,
    published: bool,
    previous: bool,
    legacy: bool,
}

struct Reads {
    units: Vec<usize>,
    shards: Vec<usize>,
    previous: Vec<usize>,
    legacy: Vec<usize>,
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn projects(indices: Seq<usize>, evidence: Seq<Sources>, n: int, use_it: spec_fn(Sources) -> bool) -> bool {
        forall|i: usize| (#[trigger] indices.contains(i)) <==>
            (i < n && use_it(evidence[i as int]))
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    projects(r.units@, rows@, rows@.len() as int, |s: Sources| s.unit),
    projects(r.shards@, rows@, rows@.len() as int, |s: Sources| s.published),
    projects(r.previous@, rows@, rows@.len() as int, |s: Sources| s.previous),
    projects(r.legacy@, rows@, rows@.len() as int, |s: Sources| s.legacy),
))]
fn reads(rows: &[Sources]) -> Reads {
    let mut r = Reads {
        units: Vec::new(),
        shards: Vec::new(),
        previous: Vec::new(),
        legacy: Vec::new(),
    };
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= rows.len(),
            projects(r.units@, rows@, i as int, |s: Sources| s.unit),
            projects(r.shards@, rows@, i as int, |s: Sources| s.published),
            projects(r.previous@, rows@, i as int, |s: Sources| s.previous),
            projects(r.legacy@, rows@, i as int, |s: Sources| s.legacy),
        decreases rows.len() - i,
    ))]
    while i < rows.len() {
        if rows[i].unit {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|k: usize| (#[trigger] r.units@.push(i).contains(k)) <==>
                    (k <= i && rows@[k as int].unit) by {
                    vstd::seq_lib::lemma_seq_contains_after_push(r.units@, i, k);
                }
            }
            r.units.push(i);
        }
        if rows[i].published {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|k: usize| (#[trigger] r.shards@.push(i).contains(k)) <==>
                    (k <= i && rows@[k as int].published) by {
                    vstd::seq_lib::lemma_seq_contains_after_push(r.shards@, i, k);
                }
            }
            r.shards.push(i);
        }
        if rows[i].previous {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|k: usize| (#[trigger] r.previous@.push(i).contains(k)) <==>
                    (k <= i && rows@[k as int].previous) by {
                    vstd::seq_lib::lemma_seq_contains_after_push(r.previous@, i, k);
                }
            }
            r.previous.push(i);
        }
        if rows[i].legacy {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|k: usize| (#[trigger] r.legacy@.push(i).contains(k)) <==>
                    (k <= i && rows@[k as int].legacy) by {
                    vstd::seq_lib::lemma_seq_contains_after_push(r.legacy@, i, k);
                }
            }
            r.legacy.push(i);
        }
        i += 1;
    }
    r
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{project, run};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{reads, same_unit, Sources};
    use crate::{report_inventory::native::Domain, wave_inputs};
    use serde_json::{json, Value};
    use std::{
        collections::{BTreeMap, BTreeSet},
        error::Error,
        io::{self, BufWriter, Read, Write},
    };

    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    type Names<'a> = BTreeSet<&'a str>;
    type Rows<'a> = BTreeMap<&'a str, &'a Value>;

    fn names(value: &Value) -> Result<Vec<&str>> {
        value
            .as_array()
            .ok_or("missing Report member list")?
            .iter()
            .map(|n| n.as_str().ok_or_else(|| "invalid Report member".into()))
            .collect()
    }

    fn id(row: &Value) -> Result<&str> {
        row["id"]
            .as_str()
            .filter(|id| crate::policy::report_digest(id.as_bytes()))
            .ok_or_else(|| "invalid Report unit ID".into())
    }

    pub(crate) fn project(input: &Value) -> Result<Value> {
        let mut units = Rows::new();
        let mut receipts = Vec::new();
        let mut cached_modules = Names::new();
        let mut owner = BTreeMap::new();
        let mut cached = BTreeMap::new();
        let addresses = input["cached"]
            .as_object()
            .ok_or("invalid Report addresses")?;
        let domain = Domain::new(true);
        for pair in input["units"].as_array().ok_or("missing Report units")? {
            let [key, row] = pair.as_array().ok_or("invalid Report receipt")?.as_slice() else {
                return Err("invalid Report receipt".into());
            };
            let key = key.as_str().ok_or("missing Report unit key")?;
            let members = names(&row["members"])?;
            let identity = id(row)?;
            if units.insert(key, row).is_some() {
                return Err("duplicate Report unit".into());
            }
            if let Some(raw) = addresses.get(key) {
                let address = raw.as_str().ok_or("invalid Report address")?;
                let entry = domain
                    .address(address)
                    .ok_or("invalid Report unit address")?;
                if !same_unit(identity.as_bytes(), entry.id.as_bytes()) {
                    return Err("Report address differs from unit ID".into());
                }
                cached.insert(key, address);
                cached_modules.extend(members.iter().copied());
            }
            for &member in &members {
                if owner.insert(member, key).is_some() {
                    return Err("overlapping Report unit members".into());
                }
            }
            receipts.push((key, members));
        }
        if cached.len() != addresses.len() {
            return Err("unknown cached Report unit".into());
        }
        let previous: Names = names(&input["previous"])?.into_iter().collect();
        let legacy: Names = names(&input["legacy"])?.into_iter().collect();
        let mut published = BTreeMap::new();
        let shards = input["paired"]
            .as_object()
            .ok_or("missing paired Report shards")?;
        let groups = names(&input["published"])?;
        for &key in &groups {
            let row = shards.get(key).ok_or("missing published Report shard")?;
            for member in names(&row["members"])? {
                if published.insert(member, key).is_some() {
                    return Err("overlapping published Report shards".into());
                }
            }
        }

        let mut lanes = wave_inputs::assign(input, &receipts, &cached_modules, &published)?;
        let mut used_units = Rows::new();
        let mut used_shards = BTreeMap::new();
        let mut used_modules = BTreeMap::new();
        let mut writing = Names::new();
        for lane in &mut lanes {
            let mut writes = BTreeMap::new();
            if let Some(keys) = lane.get("units") {
                for key in names(keys)? {
                    let (key, row) = units.get_key_value(key).ok_or("unknown Report writer")?;
                    writes.insert(*key, id(row)?);
                    used_units.insert(*key, *row);
                    if let Some(facts) = row.get("facts") {
                        writing.extend(
                            facts
                                .as_object()
                                .ok_or("invalid Report unit facts")?
                                .keys()
                                .map(String::as_str),
                        );
                    }
                }
            }
            let members = names(&lane["modules"])?;
            let mut sources = Vec::with_capacity(members.len());
            for &name in &members {
                let module = input["modules"]
                    .get(name)
                    .ok_or("missing assigned Report module")?;
                used_modules.insert(name.to_owned(), module);
                sources.push(Sources {
                    unit: owner.get(name).is_some_and(|k| cached.contains_key(k)),
                    published: published.contains_key(name),
                    previous: previous.contains(name),
                    legacy: legacy.contains(name),
                });
            }
            let r = reads(&sources);
            let keys: Names = r.units.iter().map(|&i| owner[members[i]]).collect();
            let source_shards: Names = r.shards.iter().map(|&i| published[members[i]]).collect();
            let mut bound = BTreeMap::new();
            for &key in &keys {
                used_units.insert(key, units[key]);
                bound.insert(id(units[key])?, cached[key]);
            }
            for key in names(&lane["owners"])?
                .into_iter()
                .chain(source_shards.iter().copied())
            {
                let row = shards.get(key).ok_or("unknown Report shard owner")?;
                used_shards.insert(key.to_owned(), row);
            }
            let selected = |indices: Vec<usize>| -> Value {
                json!(indices.into_iter().map(|i| members[i]).collect::<Names>())
            };
            let earlier = selected(r.previous);
            let historical = selected(r.legacy);
            lane["previous"] = earlier;
            lane["legacy"] = historical;
            lane["source_shards"] = json!(source_shards);
            lane["read_units"] = json!(keys);
            lane["unit_ids"] = json!(writes);
            lane["addresses"] = json!(bound);
        }

        let mut reuse = json!({"modules": used_modules, "shards": used_shards, "units": used_units, "cached": {}});
        let facts = input["facts"].as_object().ok_or("missing Report facts")?;
        if !facts.is_empty() {
            let mut parents = BTreeMap::new();
            for name in writing {
                let mut dependencies = Rows::new();
                for parent in names(&input["fact_parents"][name])? {
                    dependencies.insert(
                        parent,
                        facts.get(parent).ok_or("missing parent Report fact")?,
                    );
                }
                parents.insert(name, dependencies);
            }
            reuse["fact_parents"] = json!(parents);
        }
        Ok(
            json!({"lanes": lanes, "reuse": reuse, "observation": [units.len(),cached.len(),cached_modules.len(),groups.len()]}),
        )
    }

    pub(crate) fn run() -> Result<()> {
        let mut bytes = Vec::new();
        io::stdin().lock().read_to_end(&mut bytes)?;
        let input: Value = serde_json::from_slice(&bytes)?;
        drop(bytes);
        let output = project(&input)?;
        let mut out = BufWriter::new(io::stdout().lock());
        serde_json::to_writer(&mut out, &output)?;
        out.write_all(b"\n")?;
        out.flush()?;
        Ok(())
    }
}
