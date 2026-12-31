//! Resolve compiler inputs and persisted Release owners in observation order.
use crate::inspector_rows::equal_bytes;
use std::collections::BTreeMap;
#[cfg(verus_keep_ghost)]
use vstd::{laws_cmp::obeys_cmp, prelude::*};

// Cache ID (or address version), digest and byte count.
type Stamp<'a> = (&'a [u8], &'a [u8], u64);

// Both sides are decoded in ascending distinct unit-key order.
type Required<'a> = (&'a [u8], Option<Stamp<'a>>);
type Origin<'a> = (&'a [u8], Stamp<'a>);

#[cfg(verus_keep_ghost)]
verus! {
    spec fn exact(left: Stamp, right: Stamp) -> bool {
        left.0@ == right.0@ && left.1@ == right.1@ && left.2 == right.2
    }

    spec fn bound(owner: Required, origin: Origin) -> bool {
        owner.0@ == origin.0@ && owner.1.is_some() && exact(owner.1.unwrap(), origin.1)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == exact(left, right)))]
fn same_stamp(left: Stamp, right: Stamp) -> bool {
    equal_bytes(left.0, right.0) && equal_bytes(left.1, right.1) && left.2 == right.2
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> required.len() == origins.len() &&
        (forall|j: int| 0 <= j < required.len() ==> bound(#[trigger] required@[j], origins@[j])),
))]
fn selected(required: &[Required], origins: &[Origin]) -> bool {
    if required.len() != origins.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= required.len(), required.len() == origins.len(),
            forall|j: int| 0 <= j < i ==> bound(#[trigger] required@[j], origins@[j]),
        decreases required.len() - i,
    ))]
    while i < required.len() {
        let (key, Some(receipt)) = required[i] else {
            return false;
        };
        if !equal_bytes(key, origins[i].0) || !same_stamp(receipt, origins[i].1) {
            return false;
        }
        i += 1;
    }
    true
}

// The ordered member list participates in the persisted split identity.
struct Shard<'a> {
    asset: &'a [u8],
    key: &'a [u8],
    members: &'a [&'a [u8]],
    fingerprint: &'a [u8],
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> row.asset@ == plan.asset@ && row.key@ == plan.key@
        && row.fingerprint@ == plan.fingerprint@ && row.members.len() == plan.members.len()
        && (forall|j: int| 0 <= j < row.members.len() ==>
            #[trigger] row.members@[j]@ == plan.members@[j]@),
))]
fn planned(row: &Shard, plan: &Shard) -> bool {
    if !equal_bytes(row.asset, plan.asset)
        || !equal_bytes(row.key, plan.key)
        || !equal_bytes(row.fingerprint, plan.fingerprint)
        || row.members.len() != plan.members.len()
    {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= row.members.len(), row.members.len() == plan.members.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] row.members@[j]@ == plan.members@[j]@,
        decreases row.members.len() - i,
    ))]
    while i < row.members.len() {
        if !equal_bytes(row.members[i], plan.members[i]) {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> reader && (!physical || (address.is_some() && exact(receipt, address.unwrap()))),
))]
fn readable(reader: bool, physical: bool, receipt: Stamp, address: Option<Stamp>) -> bool {
    reader
        && (!physical
            || match address {
                Some(entry) => same_stamp(receipt, entry),
                None => false,
            })
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires obeys_cmp::<K>(),
    ensures
        seen@ == if old(seen)@.dom().contains(name) { old(seen)@ }
            else { old(seen)@.insert(name, index) },
        rows@ == if old(seen)@.dom().contains(name) { old(rows)@ }
            else { old(rows)@.push((name, index)) },
))]
fn claim<K: Ord + Copy>(
    seen: &mut BTreeMap<K, usize>,
    rows: &mut Vec<(K, usize)>,
    name: K,
    index: usize,
) {
    if !seen.contains_key(&name) {
        seen.insert(name, index);
        rows.push((name, index));
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use wire::current;

#[cfg(not(verus_keep_ghost))]
mod wire {
    use super::*;
    use serde::Deserialize;
    use serde_json::{json, Map, Value};
    use std::collections::BTreeSet;

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    type Object = Map<String, Value>;

    fn object(value: &Value) -> Result<&Object> {
        value.as_object().ok_or_else(|| "expected object".into())
    }

    fn text<'a>(value: &'a Value, field: &str) -> Result<&'a str> {
        value[field]
            .as_str()
            .ok_or_else(|| format!("invalid {field}").into())
    }

    fn members(row: &Value) -> Result<Vec<&str>> {
        Ok(Vec::<&str>::deserialize(&row["members"])?)
    }

    fn stamp<'a>(row: &'a Value, field: &str) -> Result<Stamp<'a>> {
        Ok((
            text(row, field)?.as_bytes(),
            text(row, "sha256")?.as_bytes(),
            row["bytes"].as_u64().ok_or("invalid bytes")?,
        ))
    }

    fn shard<'a>(row: &'a Value, names: &'a [&'a [u8]]) -> Result<Shard<'a>> {
        Ok(Shard {
            asset: text(row, "asset")?.as_bytes(),
            key: text(row, "key")?.as_bytes(),
            members: names,
            fingerprint: text(row, "fingerprint")?.as_bytes(),
        })
    }

    fn origins(row: &Value) -> Result<Vec<Origin<'_>>> {
        let mut rows = Vec::new();
        for (key, value) in object(&row["origins"])? {
            let (id, digest, size) = <(&str, &str, u64)>::deserialize(value)?;
            rows.push((key.as_bytes(), (id.as_bytes(), digest.as_bytes(), size)));
        }
        rows.sort_unstable_by_key(|&(key, _)| key);
        Ok(rows)
    }

    pub(crate) fn current(
        units: Value,
        physical: Value,
        receipts: Value,
        entries: Value,
        expected: Value,
    ) -> Result<Value> {
        let mut owners = BTreeMap::new();
        for (key, unit) in object(&units)? {
            for name in members(unit)? {
                owners.insert(name, key.as_str());
            }
        }
        let entries = if entries.is_null() {
            None
        } else {
            Some(object(&entries)?)
        };
        let expected = if expected.is_null() {
            None
        } else {
            Some(object(&expected)?)
        };
        let receipts = serde_json::from_value::<Vec<(String, Value)>>(receipts)?;
        let mut stamps = BTreeMap::new();
        for (key, row) in &receipts {
            if stamps
                .insert(key.as_str(), stamp(row, "cache_id")?)
                .is_some()
            {
                return Err("duplicate receipt key".into());
            }
        }

        let physical = physical.as_array().ok_or("invalid physical rows")?;
        let mut ordered = Vec::with_capacity(physical.len());
        for (index, row) in physical.iter().enumerate() {
            ordered.push((text(row, "asset")?, text(row, "version")?, index, row));
        }
        ordered.sort_by_key(|&(asset, version, _, _)| (asset, version));
        let mut available = Vec::new();
        let mut groups = Vec::new();
        let mut seen = BTreeMap::new();
        let mut claimed = BTreeMap::new();
        for (_, _, index, row) in ordered {
            let names = members(row)?;
            let group = text(row, "group")?;
            let keys: BTreeSet<_> = names
                .iter()
                .filter_map(|name| owners.get(name).copied())
                .collect();
            let required: Vec<_> = keys
                .into_iter()
                .map(|key| (key.as_bytes(), stamps.get(key).copied()))
                .collect();
            if !selected(&required, &origins(row)?) {
                continue;
            }
            if let Some(plan) = expected.and_then(|plans| plans.get(group)) {
                let actual: Vec<_> = names.iter().map(|name| name.as_bytes()).collect();
                let wanted: Vec<_> = members(plan)?.into_iter().map(str::as_bytes).collect();
                if planned(&shard(row, &actual)?, &shard(plan, &wanted)?) {
                    claim(&mut claimed, &mut groups, group, index);
                }
            }
            for name in names {
                claim(&mut seen, &mut available, name, index);
            }
        }
        let previous = available.len();
        for (offset, (key, row)) in receipts.iter().enumerate() {
            let names = members(row)?;
            let physical_receipt = match row.get("physical") {
                None => false,
                Some(Value::Array(parts)) => !parts.is_empty(),
                _ => return Err("invalid physical receipt".into()),
            };
            // Direct cache receipts need no second lookup or version field.
            let (receipt, address) = if physical_receipt && entries.is_some() {
                let address = entries
                    .and_then(|map| map.get(row["cache_id"].as_str()?))
                    .map(|entry| stamp(entry, "version"))
                    .transpose()?;
                (stamp(row, "version")?, address)
            } else {
                (stamps[key.as_str()], None)
            };
            if readable(entries.is_some(), physical_receipt, receipt, address) {
                for name in names {
                    claim(&mut seen, &mut available, name, physical.len() + offset);
                }
            }
        }
        Ok(
            json!({"available": available, "owners": groups, "unit_count": available.len() - previous}),
        )
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn equal_sort_keys_preserve_input_order_without_a_split_plan() {
        let row = json!({"asset":"a","version":"v","group":"g","members":["B","A","Seed"],
            "origins":{"y":["b","d",2],"x":["a","c",1]}});
        let result = current(
            json!({"x":{"members":["A"]},"y":{"members":["B"]}}),
            json!([row, row]),
            json!([["x",{"members":["A"],"cache_id":"a","sha256":"c","bytes":1}],
                   ["y",{"members":["B"],"cache_id":"b","sha256":"d","bytes":2}]]),
            json!(null),
            json!(null),
        )
        .expect("readable without a persisted owner");
        assert_eq!(
            result,
            json!({"available":[["B",0],["A",0],["Seed",0]],"owners":[],"unit_count":0})
        );
    }

    #[test]
    fn same_cardinality_does_not_authorize_a_different_origin_key() {
        let stamp: Stamp = (b"cache", b"digest", 1);
        let required: [Required; 1] = [(b"u", Some(stamp))];
        assert!(!selected(&required, &[(b"v", stamp)]));
        assert!(!selected(&[(b"u", None)], &[(b"u", stamp)]));
        assert!(selected(&[], &[]));
    }

    #[test]
    fn mixed_receipts_keep_original_offsets_and_count_only_new_names() {
        let direct = json!({"members":["A"],"cache_id":"x","sha256":"h","bytes":1});
        let mixed = json!({"members":["A","B"],"cache_id":"y","sha256":"h","bytes":1,
            "version":"cache","physical":[{}]});
        let address = json!({"version":"cache","sha256":"h","bytes":1});
        let result = current(
            json!({}),
            json!([]),
            json!([["one", direct], ["two", mixed]]),
            json!({"y":address}),
            json!(null),
        )
        .expect("exact address");
        assert_eq!(
            result,
            json!({"available":[["A",0],["B",1]],"owners":[],"unit_count":2})
        );
    }

    #[test]
    fn invalid_shapes_and_duplicate_receipts_fail() {
        let receipt = json!(["x",{"members":[],"cache_id":"a","sha256":"c","bytes":1}]);
        assert!(current(
            json!({}),
            json!([]),
            json!([receipt, receipt]),
            json!(null),
            json!(null)
        )
        .is_err());
        for origin in [
            json!(["a", "c"]),
            json!(["a", "c", 1, 2]),
            json!(["a", "c", true]),
        ] {
            let row =
                json!({"asset":"a","version":"v","group":"g","members":[],"origins":{"x":origin}});
            assert!(current(json!({}), json!([row]), json!([]), json!(null), json!(null)).is_err());
        }
        assert!(current(json!({}), json!([]), json!([]), json!([]), json!(null)).is_err());
    }
}
