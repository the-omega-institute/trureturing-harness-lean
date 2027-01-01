#[path = "report_name.rs"]
pub(crate) mod names;

use std::collections::BTreeSet;
#[cfg(verus_keep_ghost)]
use vstd::{laws_cmp::obeys_cmp, prelude::*};

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result <==> (members > 0 && !duplicate && valid),
))]
pub fn report_shard_inputs(members: usize, duplicate: bool, valid: bool) -> bool {
    members > 0 && !duplicate && valid
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result <==> (valid_receipt && bytes > 0 && (facts.is_none() || (facts != Some(0usize) && bound))),
))]
pub fn report_unit_inputs(
    valid_receipt: bool,
    bytes: u64,
    facts: Option<usize>,
    bound: bool,
) -> bool {
    valid_receipt
        && bytes > 0
        && match facts {
            None => true,
            Some(count) => count > 0 && bound,
        }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result <==> (characters <= 512),
))]
pub fn report_key_length(characters: usize) -> bool {
    characters <= 512
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == if schema && source { Some(mathlib) } else { None },
))]
fn early_layout(schema: bool, source: bool, mathlib: bool) -> Option<bool> {
    if schema && source {
        Some(mathlib)
    } else {
        None
    }
}

enum EarlyGroup {
    Empty,
    Skip,
    Invalid,
    Unbound,
    Duplicate,
    Select,
}

// A member already selected from a previous group matters only on an exact hit.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    forall|i: usize| (#[trigger] result.0@.contains(i)) <==>
        (i < members.len() && members@[i as int].0),
    forall|i: int| 0 <= i < result.0.len() ==> (#[trigger] result.0@[i]) < members.len(),
    forall|i: int, j: int| 0 <= i < j < result.0.len() ==>
        #[trigger] result.0@[i] < #[trigger] result.0@[j],
    result.1 <==> exists|i: int| 0 <= i < members.len()
        && (#[trigger] members@[i]).0 && members@[i].1,
))]
fn early_matches(members: &[(bool, bool)]) -> (Vec<usize>, bool) {
    let mut hits = Vec::new();
    let mut overlap = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= members.len(),
            forall|k: usize| (#[trigger] hits@.contains(k)) <==>
                (k < i && members@[k as int].0),
            forall|k: int| 0 <= k < hits.len() ==> (#[trigger] hits@[k]) < i,
            forall|k: int, j: int| 0 <= k < j < hits.len() ==>
                #[trigger] hits@[k] < #[trigger] hits@[j],
            overlap <==> exists|k: int| 0 <= k < i
                && (#[trigger] members@[k]).0 && members@[k].1,
        decreases members.len() - i,
    ))]
    while i < members.len() {
        if members[i].0 {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|k: usize| (#[trigger] hits@.push(i).contains(k)) <==>
                    (k <= i && members@[k as int].0) by {
                    vstd::seq_lib::lemma_seq_contains_after_push(hits@, i, k);
                }
            }
            hits.push(i);
            overlap = overlap || members[i].1;
        }
        i += 1;
    }
    (hits, overlap)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == EarlyGroup::Empty) <==> count == 0,
    (result == EarlyGroup::Skip) <==> count > 0 && hits == 0,
    (result == EarlyGroup::Invalid) <==> count > 0 && hits > 0 && !valid,
    (result == EarlyGroup::Unbound) <==> count > 0 && hits > 0 && valid && (!digest || !asset),
    (result == EarlyGroup::Duplicate) <==> count > 0 && hits > 0 && valid && digest && asset && overlap,
    (result == EarlyGroup::Select) <==> count > 0 && hits > 0 && valid && digest && asset && !overlap,
))]
fn early_group(
    count: usize,
    hits: usize,
    valid: bool,
    digest: bool,
    asset: bool,
    overlap: bool,
) -> EarlyGroup {
    if count == 0 {
        EarlyGroup::Empty
    } else if hits == 0 {
        EarlyGroup::Skip
    } else if !valid {
        EarlyGroup::Invalid
    } else if !digest || !asset {
        EarlyGroup::Unbound
    } else if overlap {
        EarlyGroup::Duplicate
    } else {
        EarlyGroup::Select
    }
}

#[derive(Clone, Copy)]
enum Field {
    Reports,
    Facts,
}

#[cfg(verus_keep_ghost)]
verus! {
    // Decoding supplies the names in a single field, or a malformed field.
    spec fn covered<K, F: Fn(usize, Field) -> Option<Vec<K>>>(
        read: F, i: usize, field: Field, known: Set<K>, result: Option<bool>,
    ) -> bool {
        match result {
            None => read.ensures((i, field), None::<Vec<K>>),
            Some(ok) => exists|names: Vec<K>|
                #[trigger] read.ensures((i, field), Some(names))
                && ok == (forall|j: int| 0 <= j < names.len() ==> known.contains(#[trigger] names@[j])),
        }
    }

    spec fn row<K, F: Fn(usize, Field) -> Option<Vec<K>>>(
        read: F, reports: Set<K>, facts: Set<K>, i: usize, result: Option<bool>,
    ) -> bool {
        (covered(read, i, Field::Reports, reports, None) && result is None)
        || (covered(read, i, Field::Reports, reports, Some(false)) && result == Some(false))
        || (covered(read, i, Field::Reports, reports, Some(true))
            && covered(read, i, Field::Facts, facts, result))
    }

    // Each row before end was decoded successfully. A selected row contributes
    // its own index exactly once, after every earlier selected row.
    spec fn prefix<K, F: Fn(usize, Field) -> Option<Vec<K>>>(
        read: F, reports: Set<K>, facts: Set<K>, end: usize, selected: Seq<usize>,
    ) -> bool
        decreases end,
    {
        if end == 0 { selected.len() == 0 }
        else {
            let i = (end - 1) as usize;
            (row(read, reports, facts, i, Some(false))
                && prefix(read, reports, facts, i, selected))
            || (row(read, reports, facts, i, Some(true)) && selected.len() > 0
                && selected.last() == i && prefix(read, reports, facts, i, selected.drop_last()))
        }
    }

    proof fn advance<K, F: Fn(usize, Field) -> Option<Vec<K>>>(
        read: F, reports: Set<K>, facts: Set<K>, i: usize, selected: Seq<usize>, save: bool,
    )
        requires i < usize::MAX, prefix(read, reports, facts, i, selected),
            row(read, reports, facts, i, Some(save)),
        ensures prefix(read, reports, facts, (i + 1) as usize,
            if save { selected.push(i) } else { selected }),
    {
        assert((((i + 1) as usize) - 1) as usize == i);
        assert(selected.push(i).drop_last() =~= selected);
    }

    spec fn positions(batches: Seq<Vec<usize>>) -> Seq<usize>
        decreases batches.len(),
    {
        if batches.len() == 0 { Seq::empty() }
        else { positions(batches.drop_last()) + batches.last()@ }
    }

    proof fn seal(batches: Seq<Vec<usize>>, tail: Vec<usize>)
        requires full(batches), 0 < tail.len() <= 16,
        ensures
            positions(batches.push(tail)) == positions(batches) + tail@,
            tail.len() == 16 ==> full(batches.push(tail)),
            full(batches.push(tail).drop_last()),
            batches.push(tail).last() == tail,
    {
        assert(batches.push(tail).drop_last() =~= batches);
    }

    spec fn intact<K, F: Fn(usize, Field) -> Option<Vec<K>>>(
        read: F, reports: Set<K>, facts: Set<K>, i: usize, batches: Seq<Vec<usize>>,
    ) -> bool {
        full(batches) && row(read, reports, facts, i, None)
            && exists|tail: Seq<usize>| tail.len() < 16
                && #[trigger] prefix(read, reports, facts, i, positions(batches) + tail)
    }

    spec fn full(batches: Seq<Vec<usize>>) -> bool {
        forall|j: int| 0 <= j < batches.len() ==> (#[trigger] batches[j]).len() == 16
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires obeys_cmp::<K>(), read.requires((i, field)),
    ensures covered(*read, i, field, known@, result),
))]
fn includes<K: Ord, F: Fn(usize, Field) -> Option<Vec<K>>>(
    read: &F,
    i: usize,
    field: Field,
    known: &BTreeSet<K>,
) -> Option<bool> {
    let Some(names) = read(i, field) else {
        return None;
    };
    let mut j = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            obeys_cmp::<K>(), j <= names.len(), read.ensures((i, field), Some(names)),
            forall|k: int| 0 <= k < j ==> known@.contains(#[trigger] names@[k]),
        decreases names.len() - j,
    ))]
    while j < names.len() {
        if !known.contains(&names[j]) {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(!known@.contains(names@[j as int]));
            }
            return Some(false);
        }
        j += 1;
    }
    Some(true)
}

// Commit only complete batches while scanning. The writer handles an
// uncommitted suffix itself when decoding fails.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires obeys_cmp::<K>(),
        forall|i: usize, f: Field| i < count ==> #[trigger] read.requires((i, f)),
    ensures match result.1 {
        Some(i) => i < count && intact(read, reports@, facts@, i, result.0@),
        None => prefix(read, reports@, facts@, count, positions(result.0@))
            && (full(result.0@) || (result.0.len() > 0 && full(result.0@.drop_last())
                && 0 < result.0@.last().len() < 16)),
    },
))]
fn write_plan<K: Ord, F: Fn(usize, Field) -> Option<Vec<K>>>(
    count: usize,
    reports: &BTreeSet<K>,
    facts: &BTreeSet<K>,
    read: F,
) -> (Vec<Vec<usize>>, Option<usize>) {
    let mut batches = Vec::new();
    let mut tail = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            obeys_cmp::<K>(), i <= count, tail.len() < 16, full(batches@),
            prefix(read, reports@, facts@, i, positions(batches@) + tail@),
            forall|j: usize, f: Field| j < count ==> #[trigger] read.requires((j, f)),
        decreases count - i,
    ))]
    while i < count {
        let ready = match includes(&read, i, Field::Reports, reports) {
            Some(true) => includes(&read, i, Field::Facts, facts),
            other => other,
        };
        let Some(save) = ready else {
            return (batches, Some(i));
        };
        #[cfg(verus_keep_ghost)]
        proof! { advance(read, reports@, facts@, i, positions(batches@) + tail@, save); }
        if save {
            tail.push(i);
            #[cfg(verus_keep_ghost)]
            proof! {
                let selected = positions(batches@) + tail@;
                assert(selected =~= (positions(batches@) + tail@.drop_last()).push(i));
            }
            if tail.len() == 16 {
                #[cfg(verus_keep_ghost)]
                proof! { seal(batches@, tail); }
                batches.push(tail);
                tail = Vec::new();
                #[cfg(verus_keep_ghost)]
                proof! { assert(positions(batches@) + tail@ =~= positions(batches@)); }
            }
        }
        i += 1;
    }
    if !tail.is_empty() {
        #[cfg(verus_keep_ghost)]
        proof! { seal(batches@, tail); }
        batches.push(tail);
    } else {
        #[cfg(verus_keep_ghost)]
        proof! { assert(positions(batches@) + tail@ =~= positions(batches@)); }
    }
    (batches, None)
}

// The confirmation set has its own traversal of the input. It has no access
// to the write plan, its batch boundary or any upload acknowledgement.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires obeys_cmp::<K>(),
        forall|i: usize, f: Field| i < count ==> #[trigger] read.requires((i, f)),
    ensures match result {
        Some(indices) => prefix(read, reports@, facts@, count, indices@),
        None => exists|i: usize, before: Seq<usize>| i < count
            && #[trigger] prefix(read, reports@, facts@, i, before)
            && row(read, reports@, facts@, i, None),
    },
))]
fn expected_indices<K: Ord, F: Fn(usize, Field) -> Option<Vec<K>>>(
    count: usize,
    reports: &BTreeSet<K>,
    facts: &BTreeSet<K>,
    read: F,
) -> Option<Vec<usize>> {
    let mut expected = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            obeys_cmp::<K>(), i <= count,
            prefix(read, reports@, facts@, i, expected@),
            forall|j: usize, f: Field| j < count ==> #[trigger] read.requires((j, f)),
        decreases count - i,
    ))]
    while i < count {
        let complete = includes(&read, i, Field::Reports, reports)?
            && includes(&read, i, Field::Facts, facts)?;
        #[cfg(verus_keep_ghost)]
        proof! { advance(read, reports@, facts@, i, expected@, complete); }
        if complete {
            expected.push(i);
        }
        i += 1;
    }
    Some(expected)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::*;

#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::policy;
    use sha2::{Digest, Sha256};
    use std::collections::{BTreeMap, BTreeSet, VecDeque};
    use std::error::Error;
    use std::fmt::Write;
    use std::io;

    type Names = BTreeSet<String>;
    type Graph = BTreeMap<String, Names>;
    type Keys = BTreeMap<String, String>;

    pub(crate) use super::names::valid_name as report_name;

    // A reference to a compiler-only input outside the selected graph is a leaf.
    // Cyclic utility references leave only their downstream component unscheduled.
    pub(crate) fn order(graph: &Graph) -> Vec<&str> {
        let mut counts = BTreeMap::new();
        let mut next = BTreeMap::<&str, Vec<&str>>::new();
        let mut ready = VecDeque::new();
        for (name, deps) in graph {
            let count = deps.iter().filter(|dep| graph.contains_key(*dep)).count();
            counts.insert(name.as_str(), count);
            if count == 0 {
                ready.push_back(name.as_str());
            }
            for dep in deps {
                next.entry(dep).or_default().push(name);
            }
        }
        let mut order = Vec::new();
        while let Some(name) = ready.pop_front() {
            order.push(name);
            for child in next.remove(name).unwrap_or_default() {
                let count = counts.get_mut(child).unwrap();
                *count -= 1;
                if *count == 0 {
                    ready.push_back(child);
                }
            }
        }
        order
    }

    fn parents(imports: &Graph, reports: &Graph) -> Result<Graph, Box<dyn Error>> {
        let ordered = order(imports);
        if ordered.len() != imports.len() {
            return Err("cycle in compiler imports".into());
        }
        let mut nearest = Graph::new();
        let mut result = Graph::new();
        for name in ordered {
            let mut deps = Names::new();
            for dep in &imports[name] {
                if let Some(found) = nearest.get(dep) {
                    deps.extend(found.iter().cloned());
                }
            }
            if let Some(references) = reports.get(name) {
                deps.extend(
                    references
                        .iter()
                        .filter(|other| *other != name && reports.contains_key(*other))
                        .cloned(),
                );
                result.insert(name.to_owned(), deps);
                nearest.insert(name.to_owned(), Names::from([name.to_owned()]));
            } else {
                nearest.insert(name.to_owned(), deps);
            }
        }
        Ok(result)
    }

    // The publisher uses compact, ASCII-only JSON with lowercase UTF-16 escapes.
    fn fact_key(
        producer: &Option<String>,
        name: &str,
        own: &str,
        parents: Vec<(&str, &str)>,
    ) -> String {
        let raw =
            serde_json::to_string(&("lean-report-root-facts-v1", producer, name, own, parents))
                .unwrap();
        ascii_digest(&raw)
    }

    // A physical Report shard binds every archived member, including siblings
    // that the current consumer does not plan to install.
    fn fingerprint(
        mathlib: &str,
        members: &mut [(String, String)],
    ) -> Result<String, Box<dyn Error>> {
        members.sort_by(|a, b| a.0.cmp(&b.0));
        if !super::report_shard_inputs(
            members.len(),
            members.windows(2).any(|pair| pair[0].0 == pair[1].0),
            members
                .iter()
                .all(|(_, key)| policy::report_digest(key.as_bytes())),
        ) {
            return Err("invalid report fingerprint inputs".into());
        }
        member_digest(mathlib, members)
    }

    // The observer reads just the first manifest. Its keys come from the
    // published layout. Both readers sort by module before encoding the wire.
    pub(crate) fn member_digest(
        mathlib: &str,
        members: &[(String, String)],
    ) -> Result<String, Box<dyn Error>> {
        let raw = serde_json::to_string(&(["lean-module-shards-v1", "report"], mathlib, members))?;
        Ok(ascii_digest(&raw))
    }

    // Groups arrive as pairs in publication order. Only a selected group needs its
    // full physical fingerprint, which also covers unrequested siblings.
    pub fn early_groups(request: serde_json::Value) -> Result<serde_json::Value, &'static str> {
        use super::EarlyGroup;
        use serde_json::{json, Value};

        let bad_layout = "invalid early report layout";
        let (layout, source, mathlib, wanted): (Value, String, String, Keys) =
            serde_json::from_value(request).map_err(|_| bad_layout)?;
        let groups = layout["groups"].as_array().ok_or(bad_layout)?;
        let compatible = super::early_layout(
            layout["schema"] == "report-progress-v1",
            layout["source"] == source,
            layout["mathlib"] == mathlib,
        )
        .ok_or(bad_layout)?;
        let mut selected = Vec::new();
        if !compatible {
            return Ok(Value::Array(selected));
        }
        let mut seen = BTreeSet::new();
        let mut ids = BTreeSet::new();
        for entry in groups {
            let [group, row] = entry.as_array().ok_or(bad_layout)?.as_slice() else {
                return Err(bad_layout);
            };
            if !ids.insert(group.as_str().ok_or(bad_layout)?) {
                return Err(bad_layout);
            }
            let members = row["members"]
                .as_object()
                .ok_or("invalid early report members")?;
            let mut pairs = Vec::with_capacity(members.len());
            let mut flags = Vec::with_capacity(members.len());
            for (name, key) in members {
                let hit = match (wanted.get(name), key.as_str()) {
                    (Some(current), Some(key)) => {
                        crate::inspector_rows::equal_bytes(current.as_bytes(), key.as_bytes())
                    }
                    _ => false,
                };
                flags.push((hit, seen.contains(name)));
                pairs.push((name.clone(), key.as_str().unwrap_or_default().to_owned()));
            }
            let (hits, overlap) = super::early_matches(&flags);
            let mut chosen: Vec<_> = hits.iter().map(|&i| pairs[i].0.clone()).collect();
            chosen.sort_unstable();
            let fp = if !hits.is_empty() && pairs.iter().all(|(name, _)| report_name(name)) {
                fingerprint(&mathlib, &mut pairs).ok()
            } else {
                None
            };
            let asset = fp.as_ref().map(|s| format!("early-report-{s}.tar.gz"));
            match super::early_group(
                members.len(),
                hits.len(),
                fp.is_some(),
                row["fingerprint"].as_str() == fp.as_deref(),
                row["asset"].as_str() == asset.as_deref(),
                overlap,
            ) {
                EarlyGroup::Empty => return Err("invalid early report members"),
                EarlyGroup::Skip => continue,
                EarlyGroup::Invalid => return Err("invalid early report input map"),
                EarlyGroup::Unbound => {
                    return Err("early report fingerprint or asset differs from its input map")
                }
                EarlyGroup::Duplicate => {
                    return Err("a requested report belongs to multiple early shards")
                }
                EarlyGroup::Select => {
                    seen.extend(chosen.iter().cloned());
                    let names: Vec<_> = pairs.into_iter().map(|(name, _)| name).collect();
                    selected.push(json!([group, {
                        "asset":asset, "key":asset, "artifact_kind":"report",
                        "fingerprint":fp, "members":names,
                    }, chosen]));
                }
            }
        }
        Ok(Value::Array(selected))
    }

    pub fn shard_fingerprint(
        request: serde_json::Value,
    ) -> Result<serde_json::Value, Box<dyn Error>> {
        let (mathlib, mut members): (String, Vec<(String, String)>) =
            serde_json::from_value(request)?;
        Ok(serde_json::Value::String(fingerprint(
            &mathlib,
            &mut members,
        )?))
    }

    pub fn shard_row(request: serde_json::Value) -> Result<serde_json::Value, Box<dyn Error>> {
        let (mathlib, compiler, mut members): (String, String, Vec<(String, String)>) =
            serde_json::from_value(request)?;
        let key = format!("{compiler}-report");
        if !super::report_key_length(key.chars().count()) {
            return Err("Actions key exceeds 512 characters".into());
        }
        let digest = fingerprint(&mathlib, &mut members)?;
        let names: Vec<_> = members.into_iter().map(|(name, _)| name).collect();
        Ok(serde_json::json!({"members":names, "key":key, "asset":key,
                               "artifact_kind":"report", "fingerprint":digest}))
    }

    // Rows are ordered by the caller. Return positions, leaving IDs, paths
    // and the distinction between absent and empty facts with the writer.
    pub fn unit_writes(request: serde_json::Value) -> Result<serde_json::Value, Box<dyn Error>> {
        use super::Field;
        use serde::Deserialize;
        use serde_json::{json, Value};
        let (rows, available, prepared): (Vec<Value>, Names, Names) =
            serde_json::from_value(request)?;
        let (batches, error) = super::write_plan(rows.len(), &available, &prepared, |i, field| {
            let [reports, facts] = rows[i].as_array()?.as_slice() else {
                return None;
            };
            Vec::deserialize(match field {
                Field::Reports => reports,
                Field::Facts => facts,
            })
            .ok()
        });
        match error {
            Some(index) => Ok(json!({"batches": batches, "error_at": index})),
            None => Ok(serde_json::to_value(batches)?),
        }
    }

    fn expected_units(request: &serde_json::Value) -> Option<Vec<usize>> {
        use super::Field;
        use serde::Deserialize;
        let [rows, available, prepared] = request.as_array()?.as_slice() else {
            return None;
        };
        let rows = rows.as_array()?;
        let available = BTreeSet::<&str>::deserialize(available).ok()?;
        let prepared = BTreeSet::<&str>::deserialize(prepared).ok()?;
        super::expected_indices(rows.len(), &available, &prepared, |i, field| {
            let pair = rows[i].as_array()?;
            if pair.len() != 2 {
                return None;
            }
            let names = &pair[match field {
                Field::Reports => 0,
                Field::Facts => 1,
            }];
            names
                .as_array()?
                .iter()
                .map(serde_json::Value::as_str)
                .collect()
        })
    }

    pub fn backfill_units(request: serde_json::Value) -> Result<serde_json::Value, Box<dyn Error>> {
        let expected = expected_units(&request);
        let plan = unit_writes(request)?;
        // A malformed row is handled lazily by the caller, after any complete batches.
        Ok(serde_json::json!({"plan": plan, "expected": expected}))
    }

    #[test]
    fn backfill_expectations_do_not_depend_on_the_plan() {
        use serde_json::json;
        let rows = json!([[["A", "A"], []], [["B"], null], [["C"], ["C"]], [[], []]]);
        let request = json!([rows, ["C", "A"], ["A"]]);
        let response = backfill_units(request.clone()).unwrap();
        assert_eq!(response["plan"], unit_writes(request).unwrap());
        assert_eq!(response["expected"], json!([0, 3]));
        for wrong in [json!([]), json!([0, 2, 3])] {
            assert_ne!(response["expected"], wrong);
        }
        let mut broken = vec![json!([["A"], []]); 17];
        broken.push(json!([["A"], null]));
        let response = backfill_units(json!([broken, ["A"], []])).unwrap();
        assert_eq!(response["plan"]["error_at"], 17);
        assert_eq!(response["plan"]["batches"].as_array().unwrap().len(), 1);
        assert!(response["expected"].is_null());
        assert!(backfill_units(json!(null)).is_err());
    }

    #[test]
    fn invalid_unit_preserves_only_batches_yielded_before_the_error() {
        use serde_json::json;
        for n in [0, 15, 16, 17, 31, 32, 33] {
            let mut rows = vec![json!([["A"], []]); n];
            rows.push(json!([["B"], null]));
            rows.push(json!([["A"], null]));
            rows.push(json!([["A"], []]));
            let result = unit_writes(json!([rows, ["A"], []])).unwrap();
            let indices: Vec<usize> = (0..n).collect();
            let full: Vec<_> = indices.chunks_exact(16).collect();
            assert_eq!(result, json!({"batches": full, "error_at": n + 1}));
        }
    }

    #[test]
    fn unit_write_batches_count_only_complete_rows() {
        use serde_json::json;
        for count in [0, 1, 15, 16, 17, 31, 32, 33] {
            let mut rows = Vec::new();
            let mut expected = Vec::new();
            for i in 0..count {
                rows.push(json!([["missing"], []]));
                rows.push(json!([["A"], ["B"]]));
                expected.push(rows.len());
                rows.push(if i % 2 == 0 {
                    json!([["A", "A"], ["A"]])
                } else {
                    json!([["B"], []])
                });
            }
            let result = unit_writes(json!([rows, ["A", "B"], ["A"]])).unwrap();
            assert_eq!(result, json!(expected.chunks(16).collect::<Vec<_>>()));
        }
    }

    pub fn unit_row(request: serde_json::Value) -> Result<serde_json::Value, Box<dyn Error>> {
        use serde_json::json;
        type Receipt = (String, String, u64);
        type Unit = (String, Receipt, String, Vec<(String, String)>, Option<Keys>);
        let (key, receipt, mathlib, mut members, facts): Unit = serde_json::from_value(request)?;
        let digest = fingerprint(&mathlib, &mut members)?;
        let names: Vec<_> = members.into_iter().map(|(name, _)| name).collect();
        let valid_receipt = [&key, &receipt.0, &receipt.1]
            .iter()
            .all(|value| policy::report_digest(value.as_bytes()));
        let bound = facts.as_ref().is_none_or(|values| {
            values.iter().all(|(name, digest)| {
                names.binary_search(name).is_ok() && policy::report_digest(digest.as_bytes())
            })
        });
        if !super::report_unit_inputs(
            valid_receipt,
            receipt.2,
            facts.as_ref().map(Keys::len),
            bound,
        ) {
            return Err("invalid report unit inputs".into());
        }
        let mut identity = vec![
            json!("lean-report-unit-v1"),
            json!(key),
            json!(receipt),
            json!(digest),
        ];
        let mut row = json!({"members":names,"compiler_receipt":receipt,"fingerprint":digest});
        // Omitting facts preserves the identity of units published before fact composition.
        if let Some(facts) = facts {
            identity.push(json!(facts));
            row["facts"] = json!(facts);
        }
        row["id"] = json!(ascii_digest(&serde_json::to_string(&identity)?));
        Ok(row)
    }

    fn ascii_digest(raw: &str) -> String {
        let mut bytes = String::with_capacity(raw.len());
        for unit in raw.encode_utf16() {
            if unit >= 127 {
                write!(&mut bytes, "\\u{unit:04x}").unwrap();
            } else {
                bytes.push(unit as u8 as char);
            }
        }
        format!("{:x}", Sha256::digest(bytes.as_bytes()))
    }

    pub(crate) fn fact_inputs(
        producer: &Option<String>,
        imports: &Graph,
        reports: &Graph,
        inputs: &Keys,
    ) -> Result<(Keys, Graph), Box<dyn Error>> {
        if !reports.keys().all(|name| imports.contains_key(name)) {
            return Err("unknown report target".into());
        }
        let graph = parents(imports, reports)?;
        let mut keys = Keys::new();
        for name in order(&graph) {
            let Some(own) = inputs
                .get(name)
                .filter(|key| policy::report_digest(key.as_bytes()))
            else {
                continue;
            };
            let bindings: Option<Vec<_>> = graph[name]
                .iter()
                .map(|parent| Some((parent.as_str(), keys.get(parent)?.as_str())))
                .collect();
            if let Some(bindings) = bindings {
                let digest = fact_key(producer, name, own, bindings);
                keys.insert(name.to_owned(), digest);
            }
        }
        Ok((keys, graph))
    }

    pub fn run() -> Result<(), Box<dyn Error>> {
        let (producer, imports, reports, inputs): (Option<String>, Graph, Graph, Keys) =
            serde_json::from_reader(io::stdin().lock())?;
        let result = fact_inputs(&producer, &imports, &reports, &inputs)?;
        serde_json::to_writer(io::stdout().lock(), &result)?;
        Ok(())
    }

    pub fn assigned() -> Result<(), Box<dyn Error>> {
        let (producer, writes, inputs, assigned) = serde_json::from_reader(io::stdin().lock())?;
        let result = assigned_facts(producer, writes, inputs, assigned)?;
        serde_json::to_writer(io::stdout().lock(), &result)?;
        Ok(())
    }

    // A worker owns only some reports. Parents on another lane have no local
    // inputs, but every use of a given parent must agree on its protected key.
    pub(crate) fn assigned_facts(
        producer: Option<String>,
        writes: Keys,
        inputs: Keys,
        assigned: BTreeMap<String, Keys>,
    ) -> Result<(Keys, Graph), Box<dyn Error>> {
        if !writes.keys().eq(inputs.keys()) || !writes.keys().eq(assigned.keys()) {
            return Err("incomplete report assignment".into());
        }
        let mut keys = writes.clone();
        let mut graph = Graph::new();
        for (name, deps) in assigned {
            let own = &inputs[&name];
            if !report_name(&name) || !policy::report_digest(own.as_bytes()) {
                return Err("invalid report input".into());
            }
            for (parent, value) in &deps {
                if !policy::accepts_report_parent(
                    name == *parent,
                    report_name(parent),
                    value.as_bytes(),
                    keys.get(parent).is_none_or(|key| key == value),
                ) {
                    return Err("invalid or inconsistent report parent input".into());
                }
                keys.insert(parent.clone(), value.clone());
            }
            let bindings = deps.iter().map(|(p, k)| (p.as_str(), k.as_str())).collect();
            if fact_key(&producer, &name, own, bindings) != writes[&name] {
                return Err("report fact differs from its protected input".into());
            }
            graph.insert(name, deps.into_keys().collect());
        }
        Ok((keys, graph))
    }
}
