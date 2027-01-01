//! Bind one Report worker to its checkout, durable owner layout and compiler units.
use crate::{archives, inspector_rows::equal_bytes, layout_check};
use std::collections::BTreeSet;
#[cfg(verus_keep_ghost)]
use vstd::{laws_cmp::obeys_cmp, prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid <==> (schema@ == "report-progress-v1".spec_bytes()
        && kind@ == "compiler-owners".spec_bytes()
        && source@ == expected@ && 0 < parent.0 == requested.0 && 0 < parent.1 == requested.1
        && lane < width <= 64),
))]
fn protected_lane(
    schema: &[u8],
    kind: &[u8],
    source: &[u8],
    expected: &[u8],
    parent: (u64, u64),
    requested: (u64, u64),
    lane: usize,
    width: usize,
) -> bool {
    equal_bytes(schema, "report-progress-v1".as_bytes())
        && layout_check::owner_kind(kind)
        && equal_bytes(source, expected)
        && archives::same_session(parent.0, parent.1, requested.0, requested.1)
        && lane < width
        && width <= 64
}

// An owner supplies an entire physical shard without sharing a member with
// another owner. A published source may also include another lane's modules.
#[cfg_attr(verus_keep_ghost, verus_spec(valid =>
    requires obeys_cmp::<K>(),
    ensures valid <==> (members.len() > 0 && if owner {
        forall|j: int| 0 <= j < members.len() ==>
            names@.contains(#[trigger] members@[j]) && !claimed@.contains(members@[j])
    } else {
        exists|j: int| 0 <= j < members.len() && names@.contains(#[trigger] members@[j])
    }),
))]
fn eligible<K: Ord>(
    names: &BTreeSet<K>,
    members: &[K],
    claimed: &BTreeSet<K>,
    owner: bool,
) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            obeys_cmp::<K>(), i <= members.len(),
            forall|j: int| 0 <= j < i ==> (
                names@.contains(#[trigger] members@[j]) == owner
                && (owner ==> !claimed@.contains(members@[j]))),
        decreases members.len() - i,
    ))]
    while i < members.len() {
        let local = names.contains(&members[i]);
        if owner && (!local || claimed.contains(&members[i])) {
            #[cfg(verus_keep_ghost)]
            proof! { assert(!names@.contains(members@[i as int]) || claimed@.contains(members@[i as int])); }
            return false;
        }
        if !owner && local {
            #[cfg(verus_keep_ghost)]
            proof! { assert(names@.contains(members@[i as int])); }
            return true;
        }
        i += 1;
    }
    owner && !members.is_empty()
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid <==> (compiler@ == versioned@ || compiler@ == archived@ || compiler@ == bare@),
))]
fn owner_key(compiler: &[u8], versioned: &[u8], archived: &[u8], bare: &[u8]) -> bool {
    equal_bytes(compiler, versioned)
        || equal_bytes(compiler, archived)
        || equal_bytes(compiler, bare)
}

#[cfg(not(verus_keep_ghost))]
pub(super) use native::checked;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{eligible, owner_key, protected_lane};
    use crate::{
        archives, inputs, layout_check, policy,
        report_cache::reuse::{Lane, Result},
    };
    use serde::Deserialize;
    use serde_json::{json, Map, Value};
    use std::{
        collections::{BTreeMap, BTreeSet},
        fs::File,
        path::Path,
    };

    type Rows = Map<String, Value>;
    type LayoutKeys<'a> = BTreeMap<&'a str, &'a Value>;
    const UNBOUND: &str = "report reuse differs from the protected assignment";
    const MODULE: &str = "invalid report module in the protected assignment";
    const UNIT: &str = "report unit differs from its protected compiler assignment";

    pub(super) struct Assignment<'a> {
        pub root: &'a Path,
        pub execution: &'a Value,
        pub compiler: &'a Value,
        pub source: &'a str,
        pub run: u64,
        pub attempt: u64,
        pub lane: usize,
    }

    pub(in crate::report_cache) fn checked(
        root: &Path,
        execution: &Value,
        compiler: &Value,
        source: &str,
        run: u64,
        attempt: u64,
        lane: usize,
        durable: impl FnOnce(&str, &Value) -> Result<()>,
    ) -> Result<Lane> {
        Assignment {
            root,
            execution,
            compiler,
            source,
            run,
            attempt,
            lane,
        }
        .checked(archives::publication, durable)
    }

    fn string(value: &Value) -> Result<&str> {
        value.as_str().ok_or_else(|| UNBOUND.into())
    }

    // Serialized POSIX paths must already be in their canonical spelling.
    fn module_path(value: &Value) -> Result<()> {
        if string(value)?
            .split('/')
            .any(|part| matches!(part, "" | "." | ".."))
        {
            return Err(MODULE.into());
        }
        Ok(())
    }

    impl Assignment<'_> {
        pub(super) fn checked(
            self,
            publication: impl FnOnce(Value) -> Result<Value>,
            durable: impl FnOnce(&str, &Value) -> Result<()>,
        ) -> Result<Lane> {
            let Self {
                root,
                execution,
                compiler,
                source,
                run,
                attempt,
                lane,
            } = self;
            let layout = &execution["layout"];
            let mathlib = string(&layout["mathlib"])?;
            let release = string(&layout["mathlib_version"])?;
            let lanes = execution["lanes"].as_array().ok_or(UNBOUND)?;
            let width = lanes.len();
            let parent = &execution["parent"];
            let observed = (
                parent["run"].as_u64().ok_or(UNBOUND)?,
                parent["attempt"].as_u64().ok_or(UNBOUND)?,
            );
            if parent.as_object().ok_or(UNBOUND)?.len() != 2
                || !protected_lane(
                    string(&layout["schema"])?.as_bytes(),
                    string(&layout["layout_kind"])?.as_bytes(),
                    string(&layout["source"])?.as_bytes(),
                    source.as_bytes(),
                    observed,
                    (run, attempt),
                    lane,
                    width,
                )
                || !archives::compiler_header(
                    source.as_bytes(),
                    string(&compiler["schema"])?.as_bytes(),
                    string(&compiler["source"])?.as_bytes(),
                    string(&compiler["version"])?.as_bytes(),
                    string(&compiler["kind"])?.as_bytes(),
                )
                || compiler["mathlib"] != mathlib
                || compiler["mathlib_version"] != release
                || publication(json!([root, source, mathlib, release, [lane, width]]))? != source
            {
                return Err(UNBOUND.into());
            }
            let reuse = &execution["reuse"];
            let units = reuse["units"]
                .as_object()
                .ok_or("report reuse requires a protected compiler unit assignment")?;
            let tag = format!("lean-modules-{source}-report");
            durable(&tag, layout)?;
            let scope = &lanes[lane];
            let list = Vec::<&str>::deserialize(&scope["modules"])?;
            let names: BTreeSet<_> = list.iter().copied().collect();
            let mut keys = LayoutKeys::new();
            for group in layout["groups"].as_object().ok_or(UNBOUND)?.values() {
                for (name, key) in group["members"].as_object().ok_or(UNBOUND)? {
                    keys.insert(name, key);
                }
            }
            if names.is_empty()
                || names.len() != list.len()
                || !names.iter().all(|n| keys.contains_key(n))
            {
                return Err("report reuse requires exact assigned module keys".into());
            }
            let mut modules = Rows::new();
            let mut targets = Rows::new();
            for &name in &names {
                let key = string(keys[name])?;
                if !inputs::report_name(name)
                    || !policy::report_digest(key.as_bytes())
                    || compiler["targets"].get(name).is_none()
                {
                    return Err(MODULE.into());
                }
                let row = &reuse["modules"][name];
                let [source_path, build_path, _] = row.as_array().ok_or(MODULE)?.as_slice() else {
                    return Err(MODULE.into());
                };
                module_path(source_path)?;
                if build_path != "." {
                    module_path(build_path)?;
                }
                modules.insert(name.to_owned(), row.clone());
                targets.insert(name.to_owned(), json!({"key":key}));
            }
            let binding = Binding {
                keys,
                names,
                mathlib,
                release,
            };
            let shards = binding.shards(&reuse["shards"], Some(&scope["owners"]), true)?;
            // The producer can name earlier hits or bind exact addresses. Both
            // forms are valid even though a unit assignment owns its own reads.
            if !matches!(
                reuse.get("cached"),
                Some(Value::Object(_) | Value::Array(_))
            ) {
                return Err("missing protected Report cache selection".into());
            }
            let sources = binding.shards(&reuse["shards"], scope.get("source_shards"), false)?;
            let writes = scope["unit_ids"].as_object().ok_or(UNIT)?;
            let reads = BTreeSet::<&str>::deserialize(&scope["read_units"])?;
            let rows = binding.units(units, &compiler["compiler_dag"]["units"], writes, reads)?;
            let mut plan =
                json!({"kind":"report","version":tag,"mathlib":mathlib,"source_only":true});
            plan["shards"] = Value::Object(shards);
            plan["source_shards"] = Value::Object(sources);
            if let Some(assigned) = reuse.get("fact_parents") {
                plan["fact_graph"] = fact_graph(root, writes, &rows, &targets, assigned)?;
            }
            plan["report_units"] = Value::Object(rows);
            Ok(Lane {
                source: source.to_owned(),
                lane,
                width,
                scope: scope.clone(),
                modules: Value::Object(modules),
                targets: Value::Object(targets),
                plan,
            })
        }
    }

    struct Binding<'a> {
        keys: LayoutKeys<'a>,
        names: BTreeSet<&'a str>,
        mathlib: &'a str,
        release: &'a str,
    }

    impl Binding<'_> {
        fn shards(&self, shards: &Value, groups: Option<&Value>, owner: bool) -> Result<Rows> {
            let invalid = if owner {
                "report physical owner differs from the protected assignment"
            } else {
                "published Report shard differs from protected input keys"
            };
            let mut result = Rows::new();
            let mut claimed = BTreeSet::new();
            let Some(groups) = groups else {
                return Ok(result);
            };
            for group in BTreeSet::<&str>::deserialize(groups)? {
                let row = &shards[group];
                let members = Vec::<&str>::deserialize(&row["members"])?;
                let compiler = string(&row["key"])?
                    .strip_suffix("-report")
                    .ok_or(invalid)?;
                if !layout_check::valid_group(group, members.len())
                    || (owner
                        && !owner_key(
                            compiler.as_bytes(),
                            format!("{}-{group}.tar.gz", self.release).as_bytes(),
                            format!("{}-{group}.tar.gz", self.mathlib).as_bytes(),
                            format!("{}-{group}", self.mathlib).as_bytes(),
                        ))
                    || !eligible(&self.names, &members, &claimed, owner)
                {
                    return Err(invalid.into());
                }
                let pairs = members
                    .iter()
                    .map(|&name| Ok((name, self.keys.get(name).ok_or(invalid)?)))
                    .collect::<Result<Vec<_>>>()?;
                if *row != inputs::shard_row(json!([self.mathlib, compiler, pairs]))? {
                    return Err(invalid.into());
                }
                claimed.extend(members);
                result.insert(group.to_owned(), row.clone());
            }
            Ok(result)
        }

        fn units<'a>(
            &self,
            units: &Rows,
            dag: &Value,
            writes: &'a Rows,
            mut reads: BTreeSet<&'a str>,
        ) -> Result<Rows> {
            let mut result = Rows::new();
            reads.extend(writes.keys().map(String::as_str));
            for key in reads {
                let unit = units.get(key).ok_or(UNIT)?;
                let planned = BTreeSet::<&str>::deserialize(&dag[key]["members"])?;
                let members: Vec<_> = planned
                    .into_iter()
                    .filter(|n| self.keys.contains_key(n))
                    .collect();
                let pairs: Vec<_> = members.iter().map(|&n| (n, self.keys[n])).collect();
                let expected = inputs::unit_row(json!([
                    key,
                    unit["compiler_receipt"],
                    self.mathlib,
                    pairs,
                    unit["facts"]
                ]))?;
                if *unit != expected {
                    return Err(UNIT.into());
                }
                if let Some(id) = writes.get(key) {
                    if id != &unit["id"] || !eligible(&self.names, &members, &BTreeSet::new(), true)
                    {
                        return Err(UNIT.into());
                    }
                }
                result.insert(key.to_owned(), unit.clone());
            }
            Ok(result)
        }
    }

    fn fact_graph(
        root: &Path,
        writes: &Rows,
        units: &Rows,
        targets: &Rows,
        assigned: &Value,
    ) -> Result<Value> {
        let pin = root.join("Meta/tools-release.json");
        let producer = if pin.is_file() {
            let row: Value = serde_json::from_reader(File::open(pin)?)?;
            Some(
                row["sha256"]
                    .as_str()
                    .ok_or("missing producer digest")?
                    .to_owned(),
            )
        } else {
            None
        };
        let mut facts = BTreeMap::new();
        for key in writes.keys() {
            if let Some(row) = units[key].get("facts") {
                facts.extend(BTreeMap::<String, String>::deserialize(row)?);
            }
        }
        let mut inputs = BTreeMap::new();
        let mut parents = BTreeMap::new();
        for name in facts.keys() {
            inputs.insert(name.clone(), string(&targets[name]["key"])?.to_owned());
            parents.insert(name.clone(), BTreeMap::deserialize(&assigned[name])?);
        }
        Ok(serde_json::to_value(inputs::assigned_facts(
            producer, facts, inputs, parents,
        )?)?)
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests;
