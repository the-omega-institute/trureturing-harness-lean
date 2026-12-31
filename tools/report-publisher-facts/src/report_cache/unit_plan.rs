//! Plan Report unit writes and map upload receipts back to the original slots.
use crate::inspector_rows::equal_bytes;
use std::collections::BTreeSet;
#[cfg(verus_keep_ghost)]
use vstd::{laws_cmp::obeys_cmp, prelude::*};

#[cfg(verus_keep_ghost)]
verus! {
    pub(super) open spec fn confirmed_prefix<K>(ids: Set<K>, slots: Seq<(usize, K)>, end: nat) -> Seq<usize>
        recommends end <= slots.len()
        decreases end,
    {
        if end == 0 {
            Seq::empty()
        } else {
            let i = end - 1;
            let prior = confirmed_prefix(ids, slots, i as nat);
            if ids.contains(slots[i].1) { prior.push(slots[i].0) } else { prior }
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    pub(super) open spec fn last_match(
        rows: Seq<(Vec<u8>, bool)>, names: Seq<u8>, i: int,
    ) -> bool {
        0 <= i < rows.len() && rows[i].0@ == names
            && (forall|j: int| i < j < rows.len() ==> (#[trigger] rows[j]).0@ != names)
    }
}

/// A facts key, even null, disqualifies the winning row and all earlier copies.
#[cfg_attr(verus_keep_ghost, verus_spec(slot => ensures
    match slot {
        Some(i) => last_match(rows@, names@, i as int) && !rows@[i as int].1,
        None => (forall|j: int| 0 <= j < rows.len() ==> (#[trigger] rows@[j]).0@ != names@)
            || (exists|j: int| #[trigger] last_match(rows@, names@, j) && rows@[j].1),
    },
))]
pub(super) fn mirror_slot(rows: &[(Vec<u8>, bool)], names: &[u8]) -> Option<usize> {
    let mut end = rows.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            end <= rows.len(),
            forall|j: int| end <= j < rows.len() ==> (#[trigger] rows@[j]).0@ != names@,
        decreases end,
    ))]
    while end > 0 {
        let i = end - 1;
        let row = &rows[i];
        if equal_bytes(row.0.as_slice(), names) {
            #[cfg(verus_keep_ghost)]
            proof! { assert(last_match(rows@, names@, i as int)); }
            return if row.1 { None } else { Some(i) };
        }
        end = i;
    }
    None
}

// One confirmed archive can satisfy multiple slots in the same batch.
#[cfg_attr(verus_keep_ghost, verus_spec(indices =>
    requires obeys_cmp::<K>(),
    ensures indices@ == confirmed_prefix(ids@, slots@, slots@.len()),
))]
pub(super) fn acknowledged<K: Ord>(ids: &BTreeSet<K>, slots: &[(usize, K)]) -> Vec<usize> {
    let mut indices = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            obeys_cmp::<K>(), i <= slots.len(),
            indices@ == confirmed_prefix(ids@, slots@, i as nat),
        decreases slots.len() - i,
    ))]
    while i < slots.len() {
        if ids.contains(&slots[i].1) {
            indices.push(slots[i].0);
        }
        i += 1;
    }
    indices
}

#[cfg(not(verus_keep_ghost))]
pub(super) struct Plan {
    pub(super) batches: Vec<Vec<usize>>,
    pub(super) expected: Option<Vec<usize>>,
    pub(super) error_at: Option<usize>,
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn plan(
    units: &[(String, serde_json::Value)],
    available: &BTreeSet<String>,
    prepared: &BTreeSet<String>,
) -> Result<Plan, Box<dyn std::error::Error>> {
    use serde::Deserialize;
    use serde_json::Value;

    // Keep every row in place. The planner decodes the member list before
    // consulting facts, so an unavailable member can mask malformed facts.
    let rows = units
        .iter()
        .map(|(_, unit)| {
            let Some(members) = unit["members"].as_array() else {
                return Value::Null;
            };
            let facts = match unit.get("facts") {
                None => Value::Array(Vec::new()),
                Some(Value::Object(map)) => {
                    Value::Array(map.keys().cloned().map(Value::String).collect())
                }
                Some(_) => Value::Null,
            };
            Value::Array(vec![Value::Array(members.clone()), facts])
        })
        .collect();
    let result = crate::inputs::backfill_units(Value::Array(vec![
        Value::Array(rows),
        serde_json::to_value(available)?,
        serde_json::to_value(prepared)?,
    ]))?;
    let writes = &result["plan"];
    let (batches, error_at) = if writes.is_array() {
        (writes, None)
    } else {
        (
            &writes["batches"],
            Some(usize::deserialize(&writes["error_at"])?),
        )
    };
    Ok(Plan {
        batches: Vec::deserialize(batches)?,
        expected: Option::deserialize(&result["expected"])?,
        error_at,
    })
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn keep_original_positions_and_require_only_advertised_fact_names() {
        let units = [
            ("z".into(), json!({"members":["A"], "facts":{"A":"digest"}})),
            ("x".into(), json!({"members":["B"], "facts":null})),
            ("y".into(), json!({"members":["A"], "facts":{"B":"digest"}})),
            ("a".into(), json!({"members":["A"]})),
        ];
        let available = BTreeSet::from(["A".into()]);
        let result = plan(&units, &available, &available).unwrap();
        assert_eq!(result.batches, [vec![0, 3]]);
        assert_eq!(result.expected, Some(vec![0, 3]));
        assert_eq!(result.error_at, None);
    }

    #[test]
    fn malformed_tail_preserves_only_sealed_batches() {
        let available = BTreeSet::from(["A".into(), "1".into()]);
        for bad in [
            json!({"members":[1]}),
            json!({"members":["A"], "facts":null}),
            json!({}),
        ] {
            let mut units: Vec<_> = (0..17)
                .map(|i| (i.to_string(), json!({"members":["A"]})))
                .collect();
            units.push(("skip".into(), json!({"members":["B"], "facts":null})));
            units.push(("bad".into(), bad));
            units.push(("later".into(), json!({"members":["A"]})));
            let result = plan(&units, &available, &BTreeSet::new()).unwrap();
            assert_eq!(result.batches, [(0..16).collect::<Vec<_>>()]);
            assert_eq!(result.error_at, Some(18));
            assert_eq!(result.expected, None);
        }
    }

    #[test]
    fn shared_receipts_confirm_every_matching_slot_in_batch_order() {
        let slots = [(8, "shared"), (1, "missing"), (5, "other"), (3, "shared")];
        let ids = BTreeSet::from(["other", "shared"]);
        assert_eq!(acknowledged(&ids, &slots), [8, 5, 3]);
        assert!(acknowledged(&BTreeSet::new(), &slots).is_empty());
        assert!(acknowledged(&ids, &[]).is_empty());
    }
}
