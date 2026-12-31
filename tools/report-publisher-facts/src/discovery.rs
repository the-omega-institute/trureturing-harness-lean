//! Decide which catalog entries a Report reader must validate and may restore.
use crate::inspector_rows::equal_bytes;
#[cfg(not(verus_keep_ghost))]
use std::collections::BTreeMap;
use std::collections::BTreeSet;
#[cfg(verus_keep_ghost)]
use vstd::{laws_cmp::obeys_cmp, prelude::*};

#[cfg_attr(verus_keep_ghost, verus_spec(include =>
    ensures include <==> !pinned || group == 0,
))]
pub(crate) fn in_scope(pinned: bool, group: usize) -> bool {
    !pinned || group == 0
}

#[cfg_attr(verus_keep_ghost, verus_spec(missing =>
    ensures missing <==> match key { None => true, Some(k) => k.len() == 0 },
))]
fn needs_checkout(key: Option<&[u8]>) -> bool {
    match key {
        None => true,
        Some(k) => k.is_empty(),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    ensures ok <==> match local { None => false, Some(key) => key@ == recorded@ },
))]
fn same_key(recorded: &[u8], local: Option<&[u8]>) -> bool {
    match local {
        None => false,
        Some(key) => equal_bytes(recorded, key),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(hit =>
    requires obeys_cmp::<K>(),
    ensures hit <==> (exists|i: int| 0 <= i < members.len() &&
        requested@.contains(#[trigger] members@[i])),
))]
fn touches<K: Ord>(requested: &BTreeSet<K>, members: &[K]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant obeys_cmp::<K>(), i <= members.len(),
            forall|j: int| 0 <= j < i ==> !requested@.contains(#[trigger] members@[j]),
        decreases members.len() - i,
    ))]
    while i < members.len() {
        if requested.contains(&members[i]) {
            return true;
        }
        i += 1;
    }
    false
}

enum Slot {
    Skip,
    CompilerKey,
    UnitId,
}

// The first complete row gets the compiler key. A later archive for the
// same compiler key must remain independently addressable by its unit ID.
#[cfg_attr(verus_keep_ghost, verus_spec(slot =>
    requires obeys_cmp::<K>(),
    ensures
        (slot == Slot::Skip) <==> (exists|i: int| 0 <= i < keys.len() &&
           match #[trigger] keys@[i].1 { None => true, Some(k) => k@ != keys@[i].0@ }),
        (slot == Slot::CompilerKey) <==> slot != Slot::Skip && !used@.contains(*key),
        (slot == Slot::UnitId) <==> slot != Slot::Skip && used@.contains(*key),
))]
fn placement<K: Ord>(keys: &[(&[u8], Option<&[u8]>)], used: &BTreeSet<K>, key: &K) -> Slot {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant obeys_cmp::<K>(), i <= keys.len(),
            forall|j: int| 0 <= j < i ==> match #[trigger] keys@[j].1 {
                None => false, Some(k) => k@ == keys@[j].0@,
            },
        decreases keys.len() - i,
    ))]
    while i < keys.len() {
        let (recorded, local) = keys[i];
        if !same_key(recorded, local) {
            return Slot::Skip;
        }
        i += 1;
    }
    if used.contains(key) {
        Slot::UnitId
    } else {
        Slot::CompilerKey
    }
}

#[cfg(not(verus_keep_ghost))]
type Keys = BTreeMap<String, Option<String>>;
#[cfg(not(verus_keep_ghost))]
type Row = (String, serde_json::Value, Vec<String>);

#[cfg(not(verus_keep_ghost))]
#[cfg_attr(test, derive(Debug, Eq, PartialEq))]
pub(crate) enum Selection {
    Missing(Vec<String>),
    Found {
        matches: BTreeSet<String>,
        rows: Vec<(usize, usize, Option<String>)>,
    },
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn select(
    pinned: bool,
    wanted: &BTreeSet<String>,
    recorded: &BTreeMap<String, String>,
    local: &Keys,
    groups: &[Vec<Row>],
    supplement: Option<&Keys>,
) -> Result<Selection, Box<dyn std::error::Error>> {
    if groups.is_empty() {
        return Err("missing native Report catalog group".into());
    }

    // Match the original request before fetching any missing siblings. A
    // checkout may return extra rows. It must never expand request scope.
    let mut requested = BTreeSet::new();
    for name in wanted {
        if let Some(key) = recorded.get(name) {
            let current = local.get(name).ok_or("missing requested Report target")?;
            if same_key(key.as_bytes(), current.as_deref().map(str::as_bytes)) {
                requested.insert(name.clone());
            }
        }
    }

    let mut touched = Vec::new();
    let mut members = BTreeSet::new();
    for (g, group) in groups.iter().enumerate() {
        if !in_scope(pinned, g) {
            continue;
        }
        for (i, row) in group.iter().enumerate() {
            if touches(&requested, &row.2) {
                touched.push((g, i, row));
                members.extend(row.2.iter().map(String::as_str));
            }
        }
    }
    if supplement.is_none() {
        let missing: Vec<_> = members
            .iter()
            .copied()
            .filter(|name| {
                needs_checkout(
                    local
                        .get(*name)
                        .and_then(Option::as_deref)
                        .map(str::as_bytes),
                )
            })
            .map(str::to_owned)
            .collect();
        if !missing.is_empty() {
            return Ok(Selection::Missing(missing));
        }
    }

    let mut used = BTreeSet::new();
    let mut rows = Vec::new();
    for (g, i, (key, id, names)) in touched {
        let mut keys = Vec::with_capacity(names.len());
        for name in names {
            let bound = recorded.get(name).ok_or("missing catalog member key")?;
            // A supplemental null overrides an existing local key.
            let current = supplement
                .and_then(|extra| extra.get(name))
                .or_else(|| local.get(name))
                .and_then(Option::as_deref);
            keys.push((bound.as_bytes(), current.map(str::as_bytes)));
        }
        let slot = match placement(&keys, &used, &key.as_str()) {
            Slot::Skip => None,
            Slot::CompilerKey => Some(key.as_str()),
            Slot::UnitId => Some(id.as_str().ok_or("missing alternate Report unit id")?),
        };
        if let Some(name) = slot {
            used.insert(name);
        }
        // A skipped but touched row must still cross the receipt check.
        rows.push((g, i, slot.map(str::to_owned)));
    }
    requested.retain(|name| members.contains(name.as_str()));
    Ok(Selection::Found {
        matches: requested,
        rows,
    })
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn run() -> Result<(), Box<dyn std::error::Error>> {
    use serde_json::json;
    use std::io::{self, Read, Write};

    type Request = (
        bool,
        BTreeSet<String>,
        BTreeMap<String, String>,
        Keys,
        Vec<Vec<Row>>,
        Option<Keys>,
    );
    let mut input = Vec::new();
    io::stdin().lock().read_to_end(&mut input)?;
    let (pinned, wanted, recorded, local, groups, supplement): Request =
        serde_json::from_slice(&input)?;
    drop(input);
    let response = match select(
        pinned,
        &wanted,
        &recorded,
        &local,
        &groups,
        supplement.as_ref(),
    )? {
        Selection::Missing(missing) => json!({"missing":missing}),
        Selection::Found { matches, rows } => json!({"matches":matches,"rows":rows}),
    };
    let mut output = io::BufWriter::new(io::stdout().lock());
    serde_json::to_writer(&mut output, &response)?;
    Ok(output.flush()?)
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;
    use serde_json::Value;

    #[test]
    fn checkout_resolves_siblings_without_changing_the_original_matches() {
        let wanted = BTreeSet::from(["A".into(), "C".into()]);
        let recorded = BTreeMap::from([
            ("A".into(), "a".into()),
            ("B".into(), "b".into()),
            ("C".into(), "c".into()),
        ]);
        let local = Keys::from([
            ("A".into(), Some("a".into())),
            ("C".into(), Some("old".into())),
        ]);
        let groups = [vec![
            ("first".into(), Value::Null, vec!["A".into(), "B".into()]),
            ("other".into(), Value::Null, vec!["C".into()]),
        ]];
        let discover = |extra: Option<&Keys>| {
            select(false, &wanted, &recorded, &local, &groups, extra).unwrap()
        };
        assert_eq!(discover(None), Selection::Missing(vec!["B".into()]));
        let skipped = Selection::Found {
            matches: BTreeSet::from(["A".into()]),
            rows: vec![(0, 0, None)],
        };
        assert_eq!(discover(Some(&Keys::new())), skipped);
        let mut extra = Keys::from([
            ("B".into(), Some("b".into())),
            ("C".into(), Some("c".into())),
        ]);
        assert_eq!(
            discover(Some(&extra)),
            Selection::Found {
                matches: BTreeSet::from(["A".into()]),
                rows: vec![(0, 0, Some("first".into()))],
            }
        );
        extra.insert("A".into(), None);
        assert_eq!(discover(Some(&extra)), skipped);
    }

    #[test]
    fn stale_rows_stay_visible_without_reserving_the_compiler_key() {
        let wanted = BTreeSet::from(["A".into()]);
        let recorded = BTreeMap::from([("A".into(), "a".into()), ("B".into(), "b".into())]);
        let local = Keys::from([
            ("A".into(), Some("a".into())),
            ("B".into(), Some("old".into())),
        ]);
        let mut groups = [
            vec![("key".into(), Value::Null, vec!["A".into(), "B".into()])],
            vec![("key".into(), Value::Null, vec!["A".into()])],
            vec![("key".into(), Value::from("alternate"), vec!["A".into()])],
        ];
        assert_eq!(
            select(true, &wanted, &recorded, &local, &groups, None).unwrap(),
            Selection::Found {
                matches: wanted.clone(),
                rows: vec![(0, 0, None)],
            }
        );
        assert_eq!(
            select(false, &wanted, &recorded, &local, &groups, None).unwrap(),
            Selection::Found {
                matches: wanted.clone(),
                rows: vec![
                    (0, 0, None),
                    (1, 0, Some("key".into())),
                    (2, 0, Some("alternate".into())),
                ],
            }
        );
        // A stale sibling cannot hide a later member without a recorded key.
        groups[0][0].2.push("unbound".into());
        assert!(select(
            true,
            &wanted,
            &recorded,
            &local,
            &groups,
            Some(&Keys::new())
        )
        .is_err());
    }
}
