//! Select inherited Release owners and their available compiler members.
use std::collections::{BTreeMap, BTreeSet};
#[cfg(verus_keep_ghost)]
use vstd::{laws_cmp::obeys_cmp, prelude::*};

#[cfg(verus_keep_ghost)]
verus! {
    spec fn overlay<K, G>(
        initial: Map<K, G>, names: Seq<K>, group: G, end: nat,
    ) -> Map<K, G>
        recommends end <= names.len()
        decreases end,
    {
        if end == 0 {
            initial
        } else {
            overlay(initial, names, group, (end - 1) as nat).insert(names[end as int - 1], group)
        }
    }

    spec fn cold_prefix<K>(initial: Set<K>, names: Seq<K>, end: nat) -> Set<K>
        recommends end <= names.len()
        decreases end,
    {
        if end == 0 {
            initial
        } else {
            cold_prefix(initial, names, (end - 1) as nat).insert(names[end as int - 1])
        }
    }
}

// Later warm rows supersede overlapping earlier members.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires obeys_cmp::<K>(),
    ensures
        members@ == overlay(old(members)@, names@, group, names@.len()),
))]
fn record_inherited<K: Ord + Copy, G: Copy>(members: &mut BTreeMap<K, G>, group: G, names: &[K]) {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant obeys_cmp::<K>(), i <= names.len(),
            members@ == overlay(old(members)@, names@, group, i as nat),
        decreases names.len() - i,
    ))]
    while i < names.len() {
        members.insert(names[i], group);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(members@ == overlay(old(members)@, names@, group, (i + 1) as nat)) by {
                reveal_with_fuel(overlay, 2);
            }
        }
        i += 1;
    }
}

// Wire observations stay in the plan's order. The two bits describe physical
// confirmation and the later read of the same address by the warm reader.
type Observation<K, G> = (G, bool, bool, Vec<K>);

#[cfg(verus_keep_ghost)]
verus! {
    spec fn physical_prefix<K, G>(rows: Seq<Observation<K, G>>, end: nat) -> Seq<G>
        recommends end <= rows.len()
        decreases end,
    {
        if end == 0 {
            Seq::empty()
        } else {
            let row = rows[end as int - 1];
            let prior = physical_prefix(rows, (end - 1) as nat);
            if row.1 { prior.push(row.0) } else { prior }
        }
    }

    spec fn member_prefix<K, G>(rows: Seq<Observation<K, G>>, backfill: bool, end: nat) -> Map<K, G>
        recommends end <= rows.len()
        decreases end,
    {
        if end == 0 {
            Map::empty()
        } else {
            let row = rows[end as int - 1];
            let prior = member_prefix(rows, backfill, (end - 1) as nat);
            if (if backfill { row.1 } else { row.2 }) {
                overlay(prior, row.3@, row.0, row.3@.len())
            } else { prior }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires obeys_cmp::<K>(),
    ensures result.0@ == physical_prefix(rows@, rows@.len()),
        result.1@ == member_prefix(rows@, backfill, rows@.len()),
))]
fn project_inherited<K: Ord + Copy, G: Copy>(
    rows: &[Observation<K, G>],
    backfill: bool,
) -> (Vec<G>, BTreeMap<K, G>) {
    let mut physical = Vec::new();
    let mut members = BTreeMap::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant obeys_cmp::<K>(), i <= rows.len(),
            physical@ == physical_prefix(rows@, i as nat),
            members@ == member_prefix(rows@, backfill, i as nat),
        decreases rows.len() - i,
    ))]
    while i < rows.len() {
        let row = &rows[i];
        if row.1 {
            physical.push(row.0);
        }
        let warm = if backfill { row.1 } else { row.2 };
        if warm {
            record_inherited(&mut members, row.0, &row.3);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(physical@ == physical_prefix(rows@, (i + 1) as nat)) by {
                reveal_with_fuel(physical_prefix, 2);
            }
            assert(members@ == member_prefix(rows@, backfill, (i + 1) as nat)) by {
                reveal_with_fuel(member_prefix, 2);
            }
        }
        i += 1;
    }
    (physical, members)
}

#[cfg_attr(verus_keep_ghost, verus_spec(expand => ensures expand == (coherent && !backfill)))]
fn expand_seeds(coherent: bool, backfill: bool) -> bool {
    coherent && !backfill
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires obeys_cmp::<K>(),
    ensures cold@ == cold_prefix(old(cold)@, names@, names@.len()),
        cold@ == old(cold)@.union(names@.to_set()),
))]
fn mark_cold<K: Ord + Copy>(cold: &mut BTreeSet<K>, names: &[K]) {
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(names@.take(0) =~= Seq::empty());
        assert(cold@ =~= old(cold)@.union(names@.take(0).to_set()));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant obeys_cmp::<K>(), i <= names.len(),
            cold@ == cold_prefix(old(cold)@, names@, i as nat),
            cold@ == old(cold)@.union(names@.take(i as int).to_set()),
        decreases names.len() - i,
    ))]
    while i < names.len() {
        cold.insert(names[i]);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(cold@ == cold_prefix(old(cold)@, names@, (i + 1) as nat)) by {
                reveal_with_fuel(cold_prefix, 2);
            }
            names@.lemma_take_succ_push(i as int);
            names@.take(i as int).lemma_push_to_set_commute(names@[i as int]);
            assert(cold@ =~= old(cold)@.union(names@.take(i as int + 1).to_set()));
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(names@.take(i as int) =~= names@); }
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn all_cold_prefix<K>(units: Seq<Vec<K>>, end: nat) -> Set<K>
        recommends end <= units.len()
        decreases end,
    {
        if end == 0 {
            Set::empty()
        } else {
            all_cold_prefix(units, (end - 1) as nat).union(units[end as int - 1]@.to_set())
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(cold =>
    requires obeys_cmp::<K>(),
    ensures cold@ == all_cold_prefix(units@, units@.len()),
))]
fn mark_all_cold<K: Ord + Copy>(units: &[Vec<K>]) -> BTreeSet<K> {
    let mut cold = BTreeSet::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant obeys_cmp::<K>(), i <= units.len(),
            cold@ == all_cold_prefix(units@, i as nat),
        decreases units.len() - i,
    ))]
    while i < units.len() {
        mark_cold(&mut cold, units[i].as_slice());
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(cold@ == all_cold_prefix(units@, (i + 1) as nat)) by {
                reveal_with_fuel(all_cold_prefix, 2);
            }
        }
        i += 1;
    }
    cold
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn eligible_prefix<K, G>(
        cold: Set<K>, inherited: Set<K>, owners: Seq<(K, G)>, end: nat,
    ) -> Seq<(K, G)>
        recommends end <= owners.len()
        decreases end,
    {
        if end == 0 {
            Seq::empty()
        } else {
            let before = eligible_prefix(cold, inherited, owners, (end - 1) as nat);
            let pair = owners[end as int - 1];
            if cold.contains(pair.0) || inherited.contains(pair.0) {
                before
            } else {
                before.push(pair)
            }
        }
    }

    spec fn owner_prefix<K, G>(owners: Seq<(K, G)>, end: nat) -> Seq<G>
        recommends end <= owners.len()
        decreases end,
    {
        if end == 0 {
            Seq::empty()
        } else {
            let before = owner_prefix(owners, (end - 1) as nat);
            let address = owners[end as int - 1].1;
            if before.to_set().contains(address) { before } else { before.push(address) }
        }
    }

    spec fn confirmed_prefix<K, G>(
        confirmed: Set<G>, owners: Seq<(K, G)>, end: nat,
    ) -> Map<K, G>
        recommends end <= owners.len()
        decreases end,
    {
        if end == 0 {
            Map::empty()
        } else {
            let before = confirmed_prefix(confirmed, owners, (end - 1) as nat);
            let (name, owner) = owners[end as int - 1];
            if confirmed.contains(owner) { before.insert(name, owner) } else { before }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(selected =>
    requires obeys_cmp::<K>(),
    ensures selected@ == eligible_prefix(cold@, inherited@.dom(), owners@, owners@.len()),
))]
fn eligible_seeds<K: Ord + Copy, G: Copy, H>(
    cold: &BTreeSet<K>,
    inherited: &BTreeMap<K, H>,
    owners: &[(K, G)],
) -> Vec<(K, G)> {
    let mut selected = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant obeys_cmp::<K>(), i <= owners.len(),
            selected@ == eligible_prefix(cold@, inherited@.dom(), owners@, i as nat),
        decreases owners.len() - i,
    ))]
    while i < owners.len() {
        let pair = owners[i];
        if !cold.contains(&pair.0) && !inherited.contains_key(&pair.0) {
            selected.push(pair);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(selected@ == eligible_prefix(cold@, inherited@.dom(), owners@, (i + 1) as nat)) by {
                reveal_with_fuel(eligible_prefix, 2);
            }
        }
        i += 1;
    }
    selected
}

#[cfg_attr(verus_keep_ghost, verus_spec(order =>
    requires obeys_cmp::<G>(),
    ensures order@ == owner_prefix(owners@, owners@.len()), order@.no_duplicates(),
))]
fn distinct_owners<K: Copy, G: Ord + Copy>(owners: &[(K, G)]) -> Vec<G> {
    let mut seen = BTreeSet::new();
    let mut order = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant obeys_cmp::<G>(), i <= owners.len(),
            seen@ == order@.to_set(), order@.no_duplicates(),
            order@ == owner_prefix(owners@, i as nat),
        decreases owners.len() - i,
    ))]
    while i < owners.len() {
        let address = owners[i].1;
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost before = order@; }
        if !seen.contains(&address) {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(!before.contains(address));
                before.lemma_push_to_set_commute(address);
            }
            seen.insert(address);
            order.push(address);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(order@ == owner_prefix(owners@, (i + 1) as nat)) by {
                reveal_with_fuel(owner_prefix, 2);
            }
        }
        i += 1;
    }
    order
}

#[cfg_attr(verus_keep_ghost, verus_spec(seeds =>
    requires obeys_cmp::<K>(), obeys_cmp::<G>(),
    ensures seeds@ == confirmed_prefix(confirmed@, owners@, owners@.len()),
))]
fn expand_confirmed<K: Ord + Copy, G: Ord + Copy>(
    owners: &[(K, G)],
    confirmed: &BTreeSet<G>,
) -> BTreeMap<K, G> {
    let mut seeds = BTreeMap::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant obeys_cmp::<K>(), obeys_cmp::<G>(), i <= owners.len(),
            seeds@ == confirmed_prefix(confirmed@, owners@, i as nat),
        decreases owners.len() - i,
    ))]
    while i < owners.len() {
        let (name, owner) = owners[i];
        if confirmed.contains(&owner) {
            seeds.insert(name, owner);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(seeds@ == confirmed_prefix(confirmed@, owners@, (i + 1) as nat)) by {
                reveal_with_fuel(confirmed_prefix, 2);
            }
        }
        i += 1;
    }
    seeds
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use wire::{select, truthy};

#[cfg(not(verus_keep_ghost))]
mod wire {
    use super::{
        distinct_owners, eligible_seeds, expand_confirmed, expand_seeds, mark_all_cold,
        project_inherited, BTreeMap, BTreeSet,
    };
    use crate::{publication_policy::matches_plan, report_cache::evidence::Result};
    use serde_json::{json, Value};

    fn matching(row: &Value, planned: &Value) -> Result<bool> {
        // The host indexes both mandatory fields, with fingerprint checked first.
        let fingerprint = row
            .get("fingerprint")
            .ok_or("missing inherited fingerprint")?;
        let expected = planned
            .get("fingerprint")
            .ok_or("missing planned fingerprint")?;
        if fingerprint != expected {
            return Ok(false);
        }
        row.get("members").ok_or("missing inherited members")?;
        planned.get("members").ok_or("missing planned members")?;
        Ok(matches_plan(row, planned, false))
    }

    fn names(value: &Value) -> Result<Vec<&str>> {
        // Python iterates the keys when members is an object.
        match value {
            Value::Array(items) => items
                .iter()
                .map(|item| {
                    item.as_str()
                        .ok_or_else(|| "invalid compiler member".into())
                })
                .collect(),
            Value::Object(fields) => Ok(fields.keys().map(String::as_str).collect()),
            _ => Err("invalid compiler members".into()),
        }
    }

    pub(crate) fn truthy(value: &Value) -> bool {
        match value {
            Value::Null | Value::Bool(false) => false,
            Value::Bool(true) => true,
            Value::Number(number) => number.as_f64() != Some(0.0),
            Value::String(text) => !text.is_empty(),
            Value::Array(items) => !items.is_empty(),
            Value::Object(fields) => !fields.is_empty(),
        }
    }

    /// Preserve inherited group order and return seed owners only for uncovered
    /// warm names. The confirmation callback reads the original addressed row.
    pub(crate) fn select(
        shards: &Value,
        inherited: &[(String, Value)],
        dag: &Value,
        backfill: bool,
        mut confirm: impl FnMut(&str, &Value) -> Result<bool>,
    ) -> Result<Value> {
        let shards = shards
            .as_object()
            .ok_or("invalid planned compiler shards")?;
        let mut matched = Vec::new();
        for (group, row) in inherited {
            if let Some(planned) = shards.get(group) {
                if matching(row, planned)? {
                    matched.push((group.as_str(), row));
                }
            }
        }

        // A mutable prerelease can change between physical and member reads.
        // Backfill only consumes the physical observation.
        let mut rows = Vec::with_capacity(matched.len());
        for &(group, row) in &matched {
            rows.push((group, confirm(group, row)?, false, Vec::new()));
        }
        if !backfill {
            for (observation, &(group, row)) in rows.iter_mut().zip(&matched) {
                observation.2 = confirm(group, row)?;
            }
        }
        // Only a member expansion consumes the member list. An absent
        // archive must not turn an unused descriptor into a decoding error.
        for ((_, first, second, members), (_, row)) in rows.iter_mut().zip(matched) {
            let expand = if backfill { *first } else { *second };
            if expand {
                *members = names(&row["members"])?;
            }
        }
        let (physical, members) = project_inherited(&rows, backfill);
        let seeds = if expand_seeds(truthy(&dag["coherent"]), backfill) {
            let units = dag["units"].as_object().ok_or("invalid compiler units")?;
            let units: Vec<Vec<&str>> = units
                .values()
                .map(|unit| names(&unit["members"]))
                .collect::<Result<_>>()?;
            let cold = mark_all_cold(&units);
            let planned = &dag["seeds"];
            let owners: Vec<_> = planned["owners"]
                .as_object()
                .ok_or("invalid compiler seed owners")?
                .iter()
                .map(|(name, owner)| (name.as_str(), owner))
                .collect();
            let owners = eligible_seeds(&cold, &members, &owners)
                .into_iter()
                .map(|(name, owner)| {
                    Ok((name, owner.as_str().ok_or("invalid compiler seed owner")?))
                })
                .collect::<Result<Vec<_>>>()?;
            // Resolve every selected row before confirming any seed address.
            let rows = distinct_owners(&owners)
                .into_iter()
                .map(|owner| {
                    let row = planned["rows"]
                        .get(owner)
                        .ok_or("missing compiler seed row")?;
                    Ok((owner, row))
                })
                .collect::<Result<Vec<_>>>()?;
            let mut confirmed = BTreeSet::new();
            for (owner, row) in rows {
                if confirm(owner, row)? {
                    confirmed.insert(owner);
                }
            }
            expand_confirmed(&owners, &confirmed)
        } else {
            BTreeMap::new()
        };
        Ok(json!({"physical": physical, "members": members, "seeds": seeds}))
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn matches_all_rows_before_confirmation_and_preserves_observation_order() -> Result<()> {
            let first = json!({"fingerprint":"x","members":["A","B"],"assembly":"old",
                               "version":"lean-modules-old-part-3","asset":"archive"});
            let later = json!({"fingerprint":"x","members":["A"],"assembly":"new"});
            let miss = json!({"fingerprint":"x","members":["C"]});
            let inherited = [
                ("absent".into(), Value::Null),
                ("z-first".into(), first.clone()),
                ("fingerprint".into(), json!({"fingerprint":"other"})),
                ("assembly".into(), later.clone()),
                ("miss".into(), miss.clone()),
                ("a-later".into(), later.clone()),
            ];
            let shards = json!({
                "z-first":{"fingerprint":"x","members":["A","B"]},
                "fingerprint":{"fingerprint":"x"},
                "assembly":{"fingerprint":"x","members":["A"],"assembly":"old"},
                "miss":miss, "a-later":later,
            });
            let mut read = Vec::new();
            let reply = select(&shards, &inherited, &json!({}), false, |key, row| {
                read.push(key.to_owned());
                if key == "z-first" {
                    assert_eq!(row, &first);
                }
                Ok(key != "miss")
            })?;
            assert_eq!(
                read,
                ["z-first", "miss", "a-later", "z-first", "miss", "a-later"]
            );
            assert_eq!(
                reply,
                json!({"physical":["z-first","a-later"],"members":{"A":"a-later","B":"z-first"},
                       "seeds":{}})
            );
            Ok(())
        }

        #[test]
        fn decode_members_only_after_their_own_confirmation() -> Result<()> {
            let row = json!({"fingerprint":"x","members":null});
            let shards = json!({"old":row});
            let inherited = [("old".into(), row)];
            for backfill in [true, false] {
                let result = select(&shards, &inherited, &json!({}), backfill, |_, _| Ok(false))?;
                assert_eq!(result, json!({"physical":[], "members":{}, "seeds":{}}));
                let error =
                    select(&shards, &inherited, &json!({}), backfill, |_, _| Ok(true)).unwrap_err();
                assert_eq!(error.to_string(), "invalid compiler members");
            }
            let mut replies = [true, false].into_iter();
            let result = select(&shards, &inherited, &json!({}), false, |_, _| {
                Ok(replies.next().unwrap())
            })?;
            assert_eq!(
                result,
                json!({"physical":["old"], "members":{}, "seeds":{}})
            );
            Ok(())
        }

        #[test]
        fn mutable_catalogs_do_not_rewrite_the_first_physical_observation() -> Result<()> {
            let first = json!({"fingerprint":"x","members":["A"]});
            let next = json!({"fingerprint":"y","members":["B"]});
            let inherited = [("old".into(), first.clone()), ("new".into(), next.clone())];
            let shards = json!({"old":first,"new":next});
            let mut reads = Vec::new();
            let result = select(&shards, &inherited, &json!({}), false, |key, _| {
                reads.push(key.to_owned());
                Ok(matches!(reads.len(), 1 | 4))
            })?;
            assert_eq!(reads, ["old", "new", "old", "new"]);
            assert_eq!(
                result,
                json!({"physical":["old"],"members":{"B":"new"},"seeds":{}})
            );
            let mut left = 2;
            let error = select(&shards, &inherited, &json!({}), false, |_, _| {
                if left == 0 {
                    return Err("second observation interrupted".into());
                }
                left -= 1;
                Ok(true)
            })
            .unwrap_err();
            assert_eq!(error.to_string(), "second observation interrupted");
            Ok(())
        }

        #[test]
        fn warm_seeds_keep_owner_names_and_cache_hits_and_misses_once() -> Result<()> {
            let whole = json!({"fingerprint":"x","members":["Inherited"]});
            let gone = json!({"fingerprint":"y","members":["WarmSibling"]});
            let dag = json!({
                "coherent":true,
                "units":{"parent":{"members":["ColdParent"]},
                         "child":{"members":["ColdChild"],"deps":["parent"]}},
                "seeds":{
                    "owners":{"ColdChild":null,"ColdParent":"unused","Inherited":{},
                              "MissA":"missing","MissB":"missing","WarmParent":"warm",
                              "WarmSibling":"warm"},
                    "rows":{"missing":{"members":["MissA","MissB"]},
                            "warm":{"members":["WarmParent","WarmSibling","ColdParent","Unowned"]}},
                    "fallbacks":{"MissA":"unused"}
                }
            });
            let inherited = [
                ("whole".into(), whole.clone()),
                ("gone".into(), gone.clone()),
            ];
            let mut read = Vec::new();
            let reply = select(
                &json!({"whole":whole,"gone":gone}),
                &inherited,
                &dag,
                false,
                |key, _| {
                    read.push(key.to_owned());
                    Ok(!matches!(key, "missing" | "gone"))
                },
            )?;
            assert_eq!(read, ["whole", "gone", "whole", "gone", "missing", "warm"]);
            assert_eq!(
                reply,
                json!({"physical":["whole"],"members":{"Inherited":"whole"},
                       "seeds":{"WarmParent":"warm","WarmSibling":"warm"}})
            );
            Ok(())
        }

        #[test]
        fn backfill_and_noncoherent_plans_skip_seed_fields() -> Result<()> {
            let empty = json!({"physical":[],"members":{},"seeds":{}});
            for (dag, backfill) in [
                (json!({"coherent":true}), true),
                (json!({"coherent":false,"units":null,"seeds":null}), false),
                (json!({}), false),
            ] {
                assert_eq!(
                    select(&json!({}), &[], &dag, backfill, |_, _| panic!(
                        "unexpected read"
                    ))?,
                    empty
                );
            }
            Ok(())
        }

        #[test]
        fn backfill_confirms_only_whole_rows_even_with_coherent_seeds() -> Result<()> {
            let row = json!({"fingerprint":"x","members":["A"]});
            let inherited = [("group".into(), row.clone())];
            let dag = json!({"coherent":true,"units":{},"seeds":{
                "owners":{"B":"seed"}, "rows":{"seed":{"members":["B"]}}
            }});
            let mut read = Vec::new();
            let reply = select(&json!({"group":row}), &inherited, &dag, true, |key, _| {
                read.push(key.to_owned());
                Ok(true)
            })?;
            assert_eq!(read, ["group"]);
            assert_eq!(
                reply,
                json!({"physical":["group"],"members":{"A":"group"},"seeds":{}})
            );
            Ok(())
        }

        #[test]
        fn missing_mandatory_matching_fields_fail_before_any_reads() {
            let valid = json!({"fingerprint":"x","members":["A"]});
            for (bad, plan, error) in [
                (
                    json!({"members":["A"]}),
                    valid.clone(),
                    "missing inherited fingerprint",
                ),
                (
                    json!({"fingerprint":"x"}),
                    valid.clone(),
                    "missing inherited members",
                ),
                (
                    valid.clone(),
                    json!({"members":["A"]}),
                    "missing planned fingerprint",
                ),
                (
                    valid.clone(),
                    json!({"fingerprint":"x"}),
                    "missing planned members",
                ),
            ] {
                let inherited = [("first".into(), valid.clone()), ("bad".into(), bad)];
                let result = select(
                    &json!({"first":valid,"bad":plan}),
                    &inherited,
                    &json!({}),
                    false,
                    |_, _| panic!("matching must finish before confirmation"),
                );
                assert_eq!(result.unwrap_err().to_string(), error);
            }
        }

        #[test]
        fn confirmation_errors_stop_inherited_and_seed_reads() {
            let row = json!({"fingerprint":"x","members":["A"]});
            let shards = json!({"first":row,"second":row});
            let inherited = [("first".into(), row.clone()), ("second".into(), row)];
            let dag = json!({"coherent":true,"units":{},"seeds":{
                "owners":{"B":"b","C":"c"}, "rows":{"b":{},"c":{}}
            }});
            for (fail, expected) in [
                ("first", vec!["first"]),
                ("b", vec!["first", "second", "first", "second", "b"]),
            ] {
                let mut read = Vec::new();
                let result = select(&shards, &inherited, &dag, false, |key, _| {
                    read.push(key.to_owned());
                    if key == fail {
                        return Err("Release confirmation failed".into());
                    }
                    Ok(true)
                });
                assert_eq!(read, expected);
                assert_eq!(
                    result.unwrap_err().to_string(),
                    "Release confirmation failed"
                );
            }
        }

        #[test]
        fn eligible_seed_requires_an_address_and_a_row() {
            for (owner, error) in [
                (Value::Null, "invalid compiler seed owner"),
                (json!("missing"), "missing compiler seed row"),
            ] {
                let dag = json!({"coherent":true,"units":{},"seeds":{
                    "owners":{"Warm":owner}, "rows":{}
                }});
                let result = select(&json!({}), &[], &dag, false, |_, _| {
                    panic!("an invalid owner must not be confirmed")
                });
                assert_eq!(result.unwrap_err().to_string(), error);
            }
        }

        #[test]
        fn later_invalid_seed_blocks_all_seed_confirmations() {
            let row = json!({"fingerprint":"x","members":["Inherited"]});
            let shards = json!({"group":row});
            let inherited = [("group".into(), row)];
            for (owner, error) in [
                (Value::Null, "invalid compiler seed owner"),
                (json!("missing"), "missing compiler seed row"),
            ] {
                let dag = json!({"coherent":true,"units":{},"seeds":{
                    "owners":{"A":"ready","B":owner},
                    "rows":{"ready":{"members":["A"]}}
                }});
                let mut reads = Vec::new();
                let result = select(&shards, &inherited, &dag, false, |key, _| {
                    reads.push(key.to_owned());
                    Ok(true)
                });
                assert_eq!(reads, ["group", "group"]);
                assert_eq!(result.unwrap_err().to_string(), error);
            }
        }
    }
}
