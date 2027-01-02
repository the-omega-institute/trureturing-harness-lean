//! Assign overlapping Report members to eligible units in catalog order.
use crate::inspector_rows::equal_bytes;
use std::collections::{BTreeMap, BTreeSet};
#[cfg(verus_keep_ghost)]
use vstd::{laws_cmp::obeys_cmp, prelude::*};

type Names = BTreeSet<String>;

/// Select a session directory using the installer's path and metadata checks.
#[cfg_attr(verus_keep_ghost, verus_spec(use_parent => ensures
    use_parent <==> (direct && named && private && linkable),
))]
pub(super) fn use_session(direct: bool, named: bool, private: bool, linkable: bool) -> bool {
    direct && named && private && linkable
}

// A raw read has no fact filter. A fact read needs both keys, even when
// the caller supplied an empty map.
#[cfg_attr(verus_keep_ghost, verus_spec(hit =>
    requires obeys_cmp::<K>(),
    ensures hit <==> wanted@.contains(*name) && match facts {
        None => true,
        Some(keys) => keys@.dom().contains(*name) && advertised.is_some()
            && advertised.unwrap()@ == vstd::utf8::encode_utf8(keys@[*name]@),
    },
))]
fn eligible<K: Ord>(
    name: &K,
    wanted: &BTreeSet<K>,
    facts: Option<&BTreeMap<K, String>>,
    advertised: Option<&[u8]>,
) -> bool {
    if !wanted.contains(name) {
        return false;
    }
    let Some(keys) = facts else {
        return true;
    };
    match (keys.get(name), advertised) {
        (Some(key), Some(value)) => equal_bytes(key.as_str().as_bytes(), value),
        _ => false,
    }
}

// Only the ID matters for assigned reads. The transport checks the address.
#[cfg_attr(verus_keep_ghost, verus_spec(keep =>
    requires obeys_cmp::<K>(), names@.finite(),
    ensures keep <==> !names@.is_empty() && match addresses {
        None => true,
        Some(map) => map@.dom().contains(*id),
    },
))]
fn selected<K: Ord, V>(id: &K, names: &Names, addresses: Option<&BTreeMap<K, V>>) -> bool {
    !names.is_empty()
        && match addresses {
            None => true,
            Some(map) => map.contains_key(id),
        }
}

// The first eligible occurrence fixes priority. The last eligible occurrence
// supplies the archive row and its complete set of requested members.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires obeys_cmp::<K>(),
        old(positions)@.dom().contains(id) ==> old(positions)@[id] < old(rows).len(),
    ensures
        positions@ == if old(positions)@.dom().contains(id) { old(positions)@ }
            else { old(positions)@.insert(id, old(rows)@.len() as usize) },
        rows@ == if old(positions)@.dom().contains(id) {
            old(rows)@.update(old(positions)@[id] as int, row)
        } else { old(rows)@.push(row) },
))]
pub(super) fn record<K: Ord, V>(
    positions: &mut BTreeMap<K, usize>,
    rows: &mut Vec<V>,
    id: K,
    row: V,
) {
    if let Some(position) = positions.get(&id) {
        rows[*position] = row;
    } else {
        positions.insert(id, rows.len());
        rows.push(row);
    }
}

// Each candidate pair is consumed once. Only a reservation by an earlier
// owner defers this pair. A miss clears the reservation at the next round,
// whereas an installed member remains excluded by restored.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires obeys_cmp::<String>(),
    ensures
        reserved@ == if restored@.contains(name) || old(reserved)@.contains(name) {
            old(reserved)@
        } else { old(reserved)@.insert(name) },
        assigned@ == if !restored@.contains(name) && !old(reserved)@.contains(name) {
            old(assigned)@.insert(name)
        } else { old(assigned)@ },
        deferred@ == if !restored@.contains(name) && old(reserved)@.contains(name) {
            old(deferred)@.insert(name)
        } else { old(deferred)@ },
))]
fn assign(
    name: String,
    restored: &Names,
    reserved: &mut Names,
    assigned: &mut Names,
    deferred: &mut Names,
) {
    if restored.contains(&name) {
        return;
    }
    if reserved.contains(&name) {
        deferred.insert(name);
    } else {
        reserved.insert(name.clone());
        assigned.insert(name);
    }
}

pub(super) struct Owners {
    rows: Vec<(usize, Names)>,
}

#[cfg(not(verus_keep_ghost))]
impl Owners {
    pub(super) fn new(
        units: &[(String, serde_json::Value)],
        wanted: &Names,
        addresses: Option<&BTreeMap<String, serde_json::Value>>,
        facts: Option<&BTreeMap<String, String>>,
    ) -> Result<Self, Box<dyn std::error::Error>> {
        use crate::policy::report_digest;
        use serde_json::Value;

        let mut positions = BTreeMap::new();
        let mut rows = Vec::new();
        for (index, (_, unit)) in units.iter().enumerate() {
            let Value::String(id) = &unit["id"] else {
                return Err("Missing Report unit ID".into());
            };
            if !report_digest(id.as_bytes()) {
                return Err("Invalid Report unit ID".into());
            }
            let members = unit["members"]
                .as_array()
                .ok_or("Missing Report unit members")?;
            let mut names = Names::new();
            for member in members {
                let Value::String(name) = member else {
                    return Err("Invalid Report unit member".into());
                };
                let advertised = facts
                    .and_then(|_| unit["facts"].get(name.as_str()))
                    .and_then(Value::as_str)
                    .map(str::as_bytes);
                if eligible(name, wanted, facts, advertised) {
                    names.insert(name.clone());
                }
            }
            if selected(id, &names, addresses) {
                record(&mut positions, &mut rows, id.as_str(), (index, names));
            }
        }
        Ok(Self { rows })
    }

    pub(super) fn next(&mut self, restored: &Names) -> Vec<(usize, Names)> {
        let mut reserved = Names::new();
        let mut batch = Vec::new();
        for (index, pending) in &mut self.rows {
            let mut assigned = Names::new();
            for name in std::mem::take(pending) {
                assign(name, restored, &mut reserved, &mut assigned, pending);
            }
            if !assigned.is_empty() {
                batch.push((*index, assigned));
            }
        }
        batch
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;
    use serde_json::{json, Value};

    fn names(values: &[&str]) -> Names {
        values.iter().map(|s| String::from(*s)).collect()
    }

    fn unit(slot: &str, id: &str, members: &[&str]) -> (String, Value) {
        (slot.into(), json!({"id":id, "members":members}))
    }

    #[test]
    fn overlaps_fall_through_only_for_unrestored_members() {
        let units = [
            unit("primary", &"a".repeat(64), &["A", "B", "B"]),
            unit("older", &"b".repeat(64), &["A", "B", "C"]),
            unit("last", &"c".repeat(64), &["A", "B", "C"]),
        ];
        let mut owners = Owners::new(&units, &names(&["A", "B", "C"]), None, None).unwrap();
        assert_eq!(
            owners.next(&Names::new()),
            [(0, names(&["A", "B"])), (1, names(&["C"]))]
        );
        let restored = names(&["B", "C"]);
        assert_eq!(owners.next(&restored), [(1, names(&["A"]))]);
        assert_eq!(owners.next(&restored), [(2, names(&["A"]))]);
        assert!(owners.next(&restored).is_empty());
    }

    #[test]
    fn current_facts_and_assigned_ids_filter_independently() {
        let first = "a".repeat(64);
        let other = "b".repeat(64);
        let mut units = [
            unit("first", &first, &["A", "B"]),
            unit("second", &other, &["A", "B", "C"]),
        ];
        units[0].1["facts"] = json!({"A":"old"});
        units[1].1["facts"] = json!({"A":"current", "B":"other", "C":"current"});
        let wanted = names(&["A", "B"]);
        let facts = BTreeMap::from([
            ("A".into(), "current".into()),
            ("C".into(), "current".into()),
        ]);
        let assigned = BTreeMap::from([(other, Value::Null)]);
        let batch = |addresses: Option<&BTreeMap<String, Value>>,
                     keys: Option<&BTreeMap<String, String>>| {
            Owners::new(&units, &wanted, addresses, keys)
                .unwrap()
                .next(&Names::new())
        };
        assert_eq!(batch(None, Some(&facts)), [(1, names(&["A"]))]);
        assert_eq!(batch(Some(&assigned), None), [(1, wanted.clone())]);
        assert!(batch(Some(&BTreeMap::from([(first, Value::Null)])), Some(&facts)).is_empty());
        assert!(batch(None, Some(&BTreeMap::new())).is_empty());
    }

    #[test]
    fn replacement_keeps_first_position_and_uses_last_eligible_row() {
        let id = "f".repeat(64);
        let units = [
            unit("first", &id, &["A"]),
            unit("other", &"a".repeat(64), &["A", "B"]),
            unit("replacement", &id, &["B"]),
            unit("irrelevant", &id, &["C"]),
        ];
        let mut owners = Owners::new(&units, &names(&["A", "B"]), None, None).unwrap();
        assert_eq!(
            owners.next(&Names::new()),
            [(2, names(&["B"])), (1, names(&["A"]))]
        );
        assert_eq!(owners.next(&Names::new()), [(1, names(&["B"]))]);
        assert!(owners.next(&Names::new()).is_empty());
    }

    #[test]
    fn reject_unsafe_archive_ids_even_with_a_valid_slot() {
        for id in [
            "../archive".into(),
            "A".repeat(64),
            "a".repeat(63),
            "g".repeat(64),
        ] {
            let units = [unit(&"a".repeat(64), &id, &["A"])];
            assert!(Owners::new(&units, &names(&["A"]), None, None).is_err());
        }
    }
}
