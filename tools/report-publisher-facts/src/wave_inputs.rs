//! Project compiler and publication evidence into the Report wave scheduler.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

type CompilerInput = (bool, Vec<usize>);

#[cfg(verus_keep_ghost)]
verus! {
    spec fn earlier_dependencies(deps: Seq<usize>, node: int, end: int) -> bool {
        forall|j: int| 0 <= j < end ==> ((#[trigger] deps[j]) as int) < node
    }

    spec fn usable_dependencies(deps: Seq<usize>, usable: Seq<bool>, end: int) -> bool {
        forall|j: int| 0 <= j < end ==> usable[(#[trigger] deps[j]) as int]
    }

    spec fn resolved(nodes: Seq<CompilerInput>, usable: Seq<bool>, i: int) -> bool {
        let deps = nodes[i].1@;
        earlier_dependencies(deps, i, deps.len() as int)
            && (usable[i] == (nodes[i].0
                && usable_dependencies(deps, usable.take(i), deps.len() as int)))
    }

    proof fn extend_availability(nodes: Seq<CompilerInput>, before: Seq<bool>, ready: bool)
        requires
            before.len() < nodes.len(),
            forall|i: int| 0 <= i < before.len() ==> #[trigger] resolved(nodes, before, i),
            earlier_dependencies(nodes[before.len() as int].1@, before.len() as int,
                nodes[before.len() as int].1@.len() as int),
            ready == (nodes[before.len() as int].0 && usable_dependencies(
                nodes[before.len() as int].1@, before, nodes[before.len() as int].1@.len() as int)),
        ensures
            forall|i: int| 0 <= i < before.len() + 1 ==>
                #[trigger] resolved(nodes, before.push(ready), i),
    {
        let after = before.push(ready);
        assert forall|i: int| 0 <= i < before.len() + 1 implies
            #[trigger] resolved(nodes, after, i) by {
            assert(after.take(i) =~= before.take(i));
            if i < before.len() {
                assert(resolved(nodes, before, i));
                assert(after[i] == before[i]);
            } else {
                assert(i == before.len());
                assert(after[i] == ready);
                assert(before.take(i) =~= before);
            }
        }
    }
}

// A node is usable exactly when its compiler is present and every prerequisite
// is usable. Check the dependency positions even when the compiler is absent.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    match result {
        Ok(usable) => usable@.len() == nodes@.len()
            && (forall|i: int| 0 <= i < nodes@.len() ==> #[trigger] resolved(nodes@, usable@, i)),
        Err((i, j)) => i < nodes@.len() && j < nodes@[i as int].1@.len()
            && nodes@[i as int].1@[j as int] >= i,
    },
))]
fn compiler_availability(nodes: &[CompilerInput]) -> Result<Vec<bool>, (usize, usize)> {
    let mut usable = Vec::with_capacity(nodes.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= nodes.len(), usable.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] resolved(nodes@, usable@, k),
        decreases nodes.len() - i,
    ))]
    while i < nodes.len() {
        let node = &nodes[i];
        let deps = &node.1;
        let mut ready = node.0;
        let mut j = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i < nodes.len(), node == &nodes@[i as int],
                deps == &node.1, j <= deps.len(), usable.len() == i,
                earlier_dependencies(deps@, i as int, j as int),
                ready == (node.0 && usable_dependencies(deps@, usable@, j as int)),
            decreases deps.len() - j,
        ))]
        while j < deps.len() {
            let dep = deps[j];
            if dep >= i {
                return Err((i, j));
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(earlier_dependencies(deps@, i as int, j as int + 1));
                assert(usable_dependencies(deps@, usable@, j as int + 1)
                    == (usable_dependencies(deps@, usable@, j as int) && usable@[dep as int]));
            }
            ready = ready && usable[dep];
            j += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! { extend_availability(nodes@, usable@, ready); }
        usable.push(ready);
        i += 1;
    }
    Ok(usable)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::assign;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{compiler_availability, CompilerInput};
    use crate::{inputs, report_ready};
    use serde::Deserialize;
    use serde_json::{json, Value};
    use std::collections::{BTreeMap, BTreeSet};
    use std::error::Error;

    const INVALID: &str = "invalid Report wave inputs";

    fn compiler_usable(
        mut graph: BTreeMap<String, BTreeSet<String>>,
        available: &BTreeSet<&str>,
    ) -> Result<Vec<String>, Box<dyn Error>> {
        // Dependencies missing from targets participate as leaf nodes.
        let leaves: BTreeSet<_> = graph
            .values()
            .flatten()
            .filter(|dep| !graph.contains_key(*dep))
            .cloned()
            .collect();
        for leaf in leaves {
            if available.contains(leaf.as_str()) {
                return Err("compiler receipt without a target".into());
            }
            graph.insert(leaf, BTreeSet::new());
        }
        let ordered = inputs::order(&graph);
        if ordered.len() != graph.len() {
            return Err("cycle in Report compiler dependencies".into());
        }
        let positions: BTreeMap<_, _> = ordered.iter().copied().zip(0..ordered.len()).collect();
        let nodes: Vec<CompilerInput> = ordered
            .iter()
            .map(|&name| {
                let deps = graph[name]
                    .iter()
                    .map(|dep| positions[dep.as_str()])
                    .collect();
                (available.contains(name), deps)
            })
            .collect();
        let usable =
            compiler_availability(&nodes).map_err(|_| "invalid Report dependency order")?;
        Ok(ordered
            .into_iter()
            .zip(usable)
            .filter(|&(_, ready)| ready)
            .map(|(name, _)| name.to_owned())
            .collect())
    }

    fn regroup_reads(
        lanes: &mut [Value],
        units: &BTreeMap<&str, &[&str]>,
        published_owner: &BTreeMap<&str, &str>,
    ) -> Result<(), Box<dyn Error>> {
        let unit_lanes: Vec<_> = lanes
            .iter_mut()
            .filter(|lane| {
                lane["units"]
                    .as_array()
                    .is_some_and(|keys| !keys.is_empty())
            })
            .collect();
        if unit_lanes.len() < 2 || published_owner.is_empty() {
            return Ok(());
        }
        let mut reads = Vec::with_capacity(unit_lanes.len());
        for lane in &unit_lanes {
            let mut batch = Vec::new();
            for key in Vec::<&str>::deserialize(&lane["units"])? {
                let members = units.get(key).ok_or("unknown scheduled Report unit")?;
                let sources: Vec<_> = members
                    .iter()
                    .map(|&name| (name, published_owner.get(name).copied()))
                    .collect();
                batch.push((key, sources));
            }
            reads.push(batch);
        }
        let grouped: Vec<(Value, Value)> =
            serde_json::from_value(report_ready::group_reads(json!(reads))?)?;
        if grouped.is_empty() {
            return Ok(());
        }
        if grouped.len() != unit_lanes.len() {
            return Err("invalid grouped Report read count".into());
        }
        for (lane, (keys, names)) in unit_lanes.into_iter().zip(grouped) {
            lane["units"] = keys;
            lane["modules"] = names;
        }
        Ok(())
    }

    pub(crate) fn assign(
        input: &Value,
        receipts: &[(&str, Vec<&str>)],
        cached_modules: &BTreeSet<&str>,
        published_owner: &BTreeMap<&str, &str>,
    ) -> Result<Vec<Value>, Box<dyn Error>> {
        let targets = input["targets"].as_object().ok_or(INVALID)?;
        let mut graph = BTreeMap::new();
        let mut report_inputs = BTreeMap::new();
        for (name, row) in targets {
            graph.insert(name.clone(), BTreeSet::<String>::deserialize(&row["deps"])?);
            if let Some(deps) = row.get("report_inputs") {
                report_inputs.insert(name.as_str(), Vec::<&str>::deserialize(deps)?);
            }
        }
        let available = BTreeSet::<&str>::deserialize(&input["available"])?;
        let usable = compiler_usable(graph, &available)?;

        // Feed the original receipt order to the scheduler. The index is used
        // for cache membership and published reads only.
        let mut restorable = BTreeSet::<&str>::deserialize(&input["previous"])?;
        restorable.extend(Vec::<&str>::deserialize(&input["legacy"])?);

        let mut physical = BTreeMap::new();
        for (key, row) in input["paired"].as_object().ok_or(INVALID)? {
            physical.insert(key.as_str(), Vec::<&str>::deserialize(&row["members"])?);
        }
        let published = BTreeSet::<&str>::deserialize(&input["published"])?;
        // An empty receipt array still selects the scheduler's receipt path.
        let mut lanes: Vec<Value> = serde_json::from_value(report_ready::assign(json!([
            input["workers"],
            input["shards_per_batch"],
            report_inputs,
            usable,
            cached_modules,
            restorable,
            input["exclude"],
            physical,
            published,
            receipts,
            {},
        ]))?)?;

        let units: BTreeMap<_, _> = receipts
            .iter()
            .map(|(key, members)| (*key, members.as_slice()))
            .collect();
        regroup_reads(&mut lanes, &units, published_owner)?;
        Ok(lanes)
    }
}
