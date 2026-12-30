//! Merge one compiler SDK inventory page in service order.
use std::{cmp::Ordering, collections::BTreeMap};
#[cfg(verus_keep_ghost)]
use vstd::{laws_cmp::obeys_cmp, prelude::*};

#[cfg(not(verus_keep_ghost))]
use super::{
    sdk,
    transport::{Failure, Result},
};
#[cfg(not(verus_keep_ghost))]
use serde_json::Value;

#[cfg(not(verus_keep_ghost))]
#[derive(Clone, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub(super) struct Address {
    pub sha256: String,
    pub bytes: u64,
    pub version: String,
}

// The cursor applies to every row, even if its key will be discarded.
#[cfg_attr(verus_keep_ghost, verus_spec(ensures
    *all == (*old(all) && order != Ordering::Less),
    changed@ == (if order == Ordering::Less { old(changed)@ } else { old(changed)@.push(row) }),
))]
fn select<T>(changed: &mut Vec<T>, row: T, order: Ordering, all: &mut bool) {
    match order {
        Ordering::Less => *all = false,
        Ordering::Equal | Ordering::Greater => changed.push(row),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires obeys_cmp::<K>(),
    ensures entries@ == (if overwrite || !old(entries)@.dom().contains(id) {
        old(entries)@.insert(id, address)
    } else { old(entries)@ }),
))]
fn record<K: Ord, V>(entries: &mut BTreeMap<K, V>, id: K, address: V, overwrite: bool) {
    if overwrite || !entries.contains_key(&id) {
        entries.insert(id, address);
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn backfill<K, V>(entries: Map<K, V>, page: Seq<(K, V)>) -> Map<K, V>
        decreases page.len(),
    {
        if page.len() == 0 {
            entries
        } else {
            let (id, address) = page.last();
            let next = if entries.dom().contains(id) { entries } else { entries.insert(id, address) };
            backfill(next, page.drop_last())
        }
    }
}

// Reverse only this page. Earlier pages and previously pinned entries win.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires obeys_cmp::<K>(),
    ensures entries@ == backfill(old(entries)@, page@),
))]
fn fill<K: Ord, V>(entries: &mut BTreeMap<K, V>, page: Vec<(K, V)>) {
    let mut pending = page;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            obeys_cmp::<K>(),
            backfill(entries@, pending@) == backfill(old(entries)@, page@),
        decreases pending.len(),
    ))]
    while !pending.is_empty() {
        let Some((id, address)) = pending.pop() else {
            return;
        };
        record(entries, id, address, false);
    }
}

#[cfg(not(verus_keep_ghost))]
fn address(row: &Value) -> Result<Option<(String, Address)>> {
    use lean_build_cache::{admission::PublisherRefs, transport::compiler_entry};
    const REFS: PublisherRefs<'static> = PublisherRefs {
        branch: "refs/heads/dev",
        publisher: "cache-release-publish.yml",
        child: "ci-lean-generation-compile.yml",
    };

    let invalid = || Failure::invalid("Invalid compiler inventory row");
    let reference = row.get("ref").ok_or_else(invalid)?;
    let expected = sdk::version();
    // Only a matching ref requires a version, and only that version requires a key.
    let (version, key) = match (row.get("version"), row.get("key").and_then(Value::as_str)) {
        (Some(version), Some(key)) => (version, key),
        _ if reference != REFS.branch => return Ok(None),
        (Some(version), None) if version != expected => return Ok(None),
        _ => return Err(invalid()),
    };
    let Some((id, sha, bytes)) = compiler_entry(
        &REFS,
        "unit",
        expected,
        reference.as_str().unwrap_or_default(),
        version.as_str().unwrap_or_default(),
        key.as_bytes(),
    ) else {
        return Ok(None);
    };
    let text = |hex: &[u8]| {
        std::str::from_utf8(hex)
            .map(str::to_owned)
            .map_err(|_| invalid())
    };
    Ok(Some((
        text(id)?,
        Address {
            sha256: text(sha)?,
            bytes,
            version: "actions-cache".into(),
        },
    )))
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn merge(
    entries: &mut BTreeMap<String, Address>,
    rows: &[Value],
    after: Option<&str>,
) -> Result<bool> {
    let Some(cursor) = after else {
        for row in rows {
            if let Some((id, value)) = address(row)? {
                record(entries, id, value, true);
            }
        }
        return Ok(true);
    };

    let mut changed = Vec::new();
    let mut all = true;
    for row in rows {
        let created = row["created_at"]
            .as_str()
            .ok_or_else(|| Failure::invalid("Invalid compiler inventory timestamp"))?;
        select(&mut changed, row, created.cmp(cursor), &mut all);
    }
    // Validate the entire incremental page before pinning any of its addresses.
    let mut page = Vec::new();
    for row in changed {
        if let Some(pair) = address(row)? {
            page.push(pair);
        }
    }
    fill(entries, page);
    Ok(all)
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;
    use serde_json::json;

    fn row(id: &str, size: u64, stamp: &str) -> Value {
        json!({
            "ref": "refs/heads/dev", "version": sdk::version(), "created_at": stamp,
            "key": format!("lean-compiler-unit-v1-{id}-{}-{size}", "f".repeat(64)),
        })
    }

    #[test]
    fn snapshot_and_gap_replace_in_page_order() {
        let mut entries = BTreeMap::new();
        let id = "a".repeat(64);
        let mut retry = row(&id, 7, "02");
        retry["key"] = json!(format!(
            "{}-retry-0123456789abcdef",
            retry["key"].as_str().unwrap()
        ));
        retry["size_in_bytes"] = json!(83);
        assert!(merge(&mut entries, &[row(&id, 9, "03"), retry], None).unwrap());
        assert_eq!(
            entries[&id],
            Address {
                sha256: "f".repeat(64),
                bytes: 7,
                version: "actions-cache".into()
            }
        );
        let mut gap = row(&id, 5, "01");
        gap.as_object_mut().unwrap().remove("created_at");
        assert!(merge(&mut entries, &[gap], None).unwrap());
        assert_eq!(entries[&id].bytes, 5);
    }

    #[test]
    fn poll_reverses_each_page_and_keeps_pins_across_pages() {
        let mut entries = BTreeMap::new();
        let a = "a".repeat(64);
        let b = "b".repeat(64);
        let c = "c".repeat(64);
        merge(&mut entries, &[row(&a, 1, "01")], None).unwrap();
        let first = [row(&a, 2, "04"), row(&b, 3, "03"), row(&b, 4, "03")];
        assert!(merge(&mut entries, &first, Some("02")).unwrap());
        let second = [
            row(&b, 5, "02"),
            json!({"created_at":"01"}),
            row(&c, 6, "02"),
            row(&c, 7, "01"),
        ];
        assert!(!merge(&mut entries, &second, Some("02")).unwrap());
        assert_eq!(
            (entries[&a].bytes, entries[&b].bytes, entries[&c].bytes),
            (1, 4, 6)
        );
    }

    #[test]
    fn only_matching_sdk_rows_require_keys_and_only_safe_addresses_survive() {
        let mut entries = BTreeMap::new();
        let id = "c".repeat(64);
        let mut foreign = row(&id, 8, "02");
        foreign["ref"] = json!("refs/pull/2/merge");
        let mut incompatible = row(&id, 9, "01");
        incompatible["version"] = json!("other");
        let rows = [
            json!({"ref":"refs/heads/other"}),
            json!({"ref":"refs/heads/dev","version":"other"}),
            json!({"ref":"refs/heads/dev","version":sdk::version(),"key":"bad"}),
            row(&id, 9_007_199_254_740_991, "04"),
            row(&id, 9_007_199_254_740_992, "03"),
            row(&id, 0, "02"),
            foreign,
            incompatible,
        ];
        assert!(merge(&mut entries, &rows, None).unwrap());
        assert_eq!(entries[&id].bytes, 9_007_199_254_740_991);
        for invalid in [
            json!({}),
            json!({"ref":"refs/heads/dev"}),
            json!({"ref":"refs/heads/dev","version":sdk::version()}),
            json!({"ref":"refs/heads/dev","version":sdk::version(),"key":null}),
        ] {
            assert!(merge(&mut entries, &[invalid], None).is_err());
        }
    }

    #[test]
    fn malformed_poll_does_not_pin_a_partial_page() {
        let mut entries = BTreeMap::new();
        let id = "a".repeat(64);
        let rows = [row(&id, 1, "03"), json!({"created_at":"02"})];
        assert!(merge(&mut entries, &rows, Some("02")).is_err());
        assert!(entries.is_empty());
        assert!(merge(&mut entries, &[json!({"ref":"other"})], Some("02")).is_err());
        assert!(merge(&mut entries, &rows, None).is_err());
        assert_eq!(entries[&id].bytes, 1);
    }
}
