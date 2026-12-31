//! Select the exact old archive for a whole promoted Report shard.
use crate::policy::report_digest;
use crate::publication_policy::{equal_bytes, joined};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg_attr(verus_keep_ghost, verus_spec(same => ensures
    same == (match actual { Some(bytes) => bytes@ == expected@, None => false }),
))]
fn same_text(actual: Option<&[u8]>, expected: &[u8]) -> bool {
    match actual {
        Some(bytes) => equal_bytes(bytes, expected),
        None => false,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(report => ensures
    report == {
        let suffix = "-report".spec_bytes();
        key@.len() >= suffix.len()
            && key@.subrange(key@.len() - suffix.len(), key@.len() as int) == suffix
    },
))]
fn report_key(key: &[u8]) -> bool {
    let suffix = "-report".as_bytes();
    let end = key.len();
    end >= suffix.len() && equal_bytes(&key[end - suffix.len()..end], suffix)
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid == {
        let prefix = "lean-modules-".spec_bytes();
        schema@ == "lean-module-shards-v1".spec_bytes()
            && (match tag_source { Some(tag) => tag@ == source@, None => false })
            && compiler@.len() == prefix.len() + source@.len()
            && compiler@.subrange(0, prefix.len() as int) == prefix
            && compiler@.subrange(prefix.len() as int, compiler@.len() as int) == source@
    },
))]
fn index_identity(
    schema: &[u8],
    tag_source: Option<&[u8]>,
    source: &[u8],
    compiler: &[u8],
) -> bool {
    equal_bytes(schema, "lean-module-shards-v1".as_bytes())
        && same_text(tag_source, source)
        && joined(compiler, "lean-modules-".as_bytes(), source)
}

// A mismatch short-circuits before later records are decoded. An error at
// the first nonmatching position also stops the scan.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires forall|i: usize| i < len ==> #[trigger] check.requires((i,)),
    ensures match result {
        Ok(true) => forall|i: usize| i < len ==> #[trigger] check.ensures((i,), Ok(true)),
        stop => exists|i: usize| i < len && #[trigger] check.ensures((i,), stop)
            && (forall|j: usize| j < i ==> #[trigger] check.ensures((j,), Ok(true))),
    },
))]
fn every<E>(len: usize, check: impl Fn(usize) -> Result<bool, E>) -> Result<bool, E> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= len,
            forall|j: usize| j < len ==> #[trigger] check.requires((j,)),
            forall|j: usize| j < i ==> #[trigger] check.ensures((j,), Ok(true)),
        decreases len - i,
    ))]
    while i < len {
        match check(i) {
            Ok(true) => i += 1,
            stop => return stop,
        }
    }
    Ok(true)
}

struct Physical<'a> {
    report_tag: bool,
    kind: Option<&'a [u8]>,
    asset: Option<&'a [u8]>,
    key: Option<&'a [u8]>,
    fingerprint: Option<&'a [u8]>,
    sha256: &'a [u8],
    bytes: u64,
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid == (row.report_tag
        && (match row.kind { Some(kind) => kind@ == "report".spec_bytes(), None => false })
        && (match (row.asset, row.key) {
            (Some(asset), Some(key)) => asset@ == key@,
            _ => false,
        })
        && (match row.fingerprint { Some(saved) => saved@ == fingerprint@, None => false })
        && (match planned { Some(current) => current@ == fingerprint@, None => false })
        && row.sha256@.len() == 64 && (forall|i: int| 0 <= i < row.sha256@.len() ==>
            (48 <= #[trigger] row.sha256@[i] <= 57 || 97 <= row.sha256@[i] <= 102))
        && row.bytes >= 75),
))]
fn shard_identity(row: &Physical<'_>, fingerprint: &[u8], planned: Option<&[u8]>) -> bool {
    row.report_tag
        && same_text(row.kind, "report".as_bytes())
        && match row.key {
            Some(key) => same_text(row.asset, key),
            None => false,
        }
        && same_text(row.fingerprint, fingerprint)
        && same_text(planned, fingerprint)
        && report_digest(row.sha256)
        && row.bytes >= 75
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::previous;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::super::{base::version_source, evidence::Result};
    use super::{every, index_identity, report_key, same_text, shard_identity, Physical};
    use crate::final_report::agree;
    use crate::inputs::shard_fingerprint;
    use serde_json::{json, Value};
    use std::collections::BTreeMap;

    fn bytes(value: &Value) -> Option<&[u8]> {
        value.as_str().map(str::as_bytes)
    }

    fn required<'a>(row: &'a Value, field: &str) -> Result<&'a Value> {
        row.get(field)
            .ok_or_else(|| format!("missing {field}").into())
    }

    fn text(value: &Value) -> Result<&str> {
        value
            .as_str()
            .ok_or_else(|| "expected a string in the Report index or plan".into())
    }

    fn current_key<'a>(keys: &'a BTreeMap<String, String>, name: &str) -> Result<&'a str> {
        keys.get(name)
            .map(String::as_str)
            .ok_or_else(|| format!("missing current Report key for {name}").into())
    }

    /// Borrow the historical descriptor, keeping its physical tag, asset and cache key.
    pub(crate) fn previous<'a>(
        mathlib: &str,
        base: &'a Value,
        keys: &BTreeMap<String, String>,
        shard: &Value,
    ) -> Result<Option<&'a Value>> {
        if !same_text(bytes(&base["kind"]), b"report")
            || !same_text(bytes(required(base, "mathlib")?), mathlib.as_bytes())
            || !report_key(text(required(shard, "key")?)?.as_bytes())
        {
            return Ok(None);
        }

        let tag_source = base["version"]
            .as_str()
            .and_then(|tag| version_source(tag, true, false).ok());
        if !index_identity(
            bytes(&base["schema"]).unwrap_or_default(),
            tag_source.map(str::as_bytes),
            bytes(&base["source"]).unwrap_or_default(),
            bytes(&base["compiler_version"]).unwrap_or_default(),
        ) {
            return Err("invalid promoted report index identity".into());
        }

        let members = required(shard, "members")?
            .as_array()
            .ok_or("invalid planned Report members")?;
        let targets = required(base, "targets")?
            .as_object()
            .ok_or("invalid promoted Report targets")?;
        if !every(members.len(), |i| -> Result<bool> {
            let name = text(&members[i])?;
            let Some(target) = targets.get(name) else {
                return Ok(false);
            };
            let published = bytes(required(target, "key")?);
            Ok(same_text(published, current_key(keys, name)?.as_bytes()))
        })? {
            return Ok(None);
        }

        // Preserve plan order here. Only shard_fingerprint sorts the pairs.
        let pairs = members
            .iter()
            .map(|value| {
                let name = text(value)?;
                Ok((name, current_key(keys, name)?))
            })
            .collect::<Result<Vec<_>>>()?;
        let &(first, _) = pairs.first().ok_or("empty planned Report shard")?;
        let owner = text(required(&base["targets"][first], "shard")?)?;
        let row = required(required(base, "shards")?, owner)?;
        let Some(saved) = required(row, "members")?.as_array() else {
            return Ok(None);
        };
        if !agree(pairs.len(), saved.len(), |i| {
            same_text(bytes(&saved[i]), pairs[i].0.as_bytes())
        }) || !every(pairs.len(), |i| -> Result<bool> {
            let target = &base["targets"][pairs[i].0];
            Ok(same_text(
                bytes(required(target, "shard")?),
                owner.as_bytes(),
            ))
        })? {
            return Ok(None);
        }

        let fingerprint = shard_fingerprint(json!([mathlib, pairs]))?;
        let physical = Physical {
            report_tag: row["version"]
                .as_str()
                .is_some_and(|tag| version_source(tag, true, true).is_ok()),
            kind: bytes(&row["artifact_kind"]),
            asset: bytes(&row["asset"]),
            key: bytes(&row["key"]),
            fingerprint: bytes(&row["fingerprint"]),
            sha256: bytes(&row["sha256"]).unwrap_or_default(),
            bytes: row["bytes"].as_u64().unwrap_or_default(),
        };
        if !shard_identity(
            &physical,
            text(&fingerprint)?.as_bytes(),
            bytes(&shard["fingerprint"]),
        ) {
            return Err(format!("invalid promoted report shard identity: {owner}").into());
        }
        Ok(Some(row))
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        fn fixture() -> (Value, BTreeMap<String, String>, Value) {
            let source = "a".repeat(40);
            let physical = format!("lean-modules-{}-report-part-3", "b".repeat(40));
            let keys = BTreeMap::from([
                ("A".to_owned(), "1".repeat(64)),
                ("B".to_owned(), "2".repeat(64)),
            ]);
            let fingerprint =
                shard_fingerprint(json!(["math", [["A", keys["A"]], ["B", keys["B"]]]])).unwrap();
            let current =
                json!({"members":["A","B"],"key":"After.tar.gz-report","fingerprint":fingerprint});
            let base = json!({
                "schema":"lean-module-shards-v1", "kind":"report", "mathlib":"math",
                "version":format!("lean-modules-{source}-report"), "source":source,
                "compiler_version":format!("lean-modules-{source}"),
                "targets":{
                    "A":{"key":keys["A"],"shard":"Before"},
                    "B":{"key":keys["B"],"shard":"Before"}
                },
                "shards":{"Before":{
                    "members":["A","B"], "key":"Before.tar.gz-report", "asset":"Before.tar.gz-report",
                    "fingerprint":fingerprint, "version":physical, "artifact_kind":"report",
                    "bytes":75, "sha256":"3".repeat(64)
                }}
            });
            (base, keys, current)
        }

        #[test]
        fn returns_original_address_for_renamed_group_on_an_older_part() -> Result<()> {
            let (base, keys, current) = fixture();
            let found = previous("math", &base, &keys, &current)?.expect("matching whole shard");
            assert!(std::ptr::eq(found, &base["shards"]["Before"]));
            Ok(())
        }

        #[test]
        fn first_key_miss_hides_later_target_and_shard_errors() -> Result<()> {
            let (mut base, mut keys, current) = fixture();
            base["targets"]["B"] = Value::Null;
            base["shards"] = Value::Null;
            keys.insert("A".into(), "9".repeat(64));
            assert!(previous("math", &base, &keys, &current)?.is_none());
            base["schema"] = json!("wrong");
            assert!(previous("math", &base, &keys, &current)
                .unwrap_err()
                .to_string()
                .contains("index identity"));
            assert!(previous("other", &base, &keys, &current)?.is_none());
            assert!(previous("math", &Value::Null, &keys, &Value::Null)?.is_none());
            Ok(())
        }

        #[test]
        fn all_keys_precede_the_first_owner_lookup() -> Result<()> {
            let (mut base, keys, current) = fixture();
            base["targets"]["A"]
                .as_object_mut()
                .unwrap()
                .remove("shard");
            let second = base["targets"]
                .as_object_mut()
                .unwrap()
                .remove("B")
                .unwrap();
            assert!(previous("math", &base, &keys, &current)?.is_none());
            base["targets"]["B"] = second;
            assert!(previous("math", &base, &keys, &current).is_err());
            Ok(())
        }

        #[test]
        fn index_requires_the_primary_tag_and_its_own_compiler() -> Result<()> {
            let (mut base, keys, mut current) = fixture();
            let primary = base["version"].clone();
            base["version"] = json!(format!("{}-part-2", text(&primary)?));
            assert!(previous("math", &base, &keys, &current).is_err());
            current["key"] = json!("compiler");
            assert!(previous("math", &base, &keys, &current)?.is_none());
            current["key"] = json!("other-report");
            base["version"] = primary;
            base["compiler_version"] = json!(format!("lean-modules-{}", "f".repeat(40)));
            assert!(previous("math", &base, &keys, &current).is_err());
            Ok(())
        }

        #[test]
        fn changed_order_or_owner_hides_later_archive_errors() -> Result<()> {
            let (mut base, keys, current) = fixture();
            base["shards"]["Before"]["version"] = Value::Null;
            base["shards"]["Before"]["members"] = json!(["A", "B", "C"]);
            assert!(previous("math", &base, &keys, &current)?.is_none());
            base["shards"]["Before"]["members"] = json!(["B", "A"]);
            assert!(previous("math", &base, &keys, &current)?.is_none());
            base["shards"]["Before"]["members"] = json!(["A", "B"]);
            base["targets"]["B"]["shard"] = json!("Elsewhere");
            assert!(previous("math", &base, &keys, &current)?.is_none());
            Ok(())
        }

        #[test]
        fn rejects_bad_physical_identity_after_all_input_matches() {
            let (base, keys, mut current) = fixture();
            for (field, value) in [
                ("version", json!(base["compiler_version"])),
                ("asset", json!("another.tar.gz-report")),
                ("artifact_kind", json!("compiler")),
                ("fingerprint", json!("4".repeat(64))),
                ("sha256", json!("F".repeat(64))),
                ("bytes", json!(74)),
                ("bytes", json!(75.0)),
            ] {
                let mut invalid = base.clone();
                invalid["shards"]["Before"][field] = value;
                let error = previous("math", &invalid, &keys, &current).unwrap_err();
                assert!(
                    error.to_string().contains("shard identity"),
                    "{field}: {error}"
                );
            }
            current["fingerprint"] = json!("4".repeat(64));
            assert!(previous("math", &base, &keys, &current).is_err());
        }

        #[test]
        fn canonical_digest_binds_the_actual_inputs_even_when_both_rows_agree() -> Result<()> {
            let (mut base, keys, mut current) = fixture();
            current["members"] = json!(["B", "A"]);
            base["shards"]["Before"]["members"] = current["members"].clone();
            assert!(previous("math", &base, &keys, &current)?.is_some());
            current["fingerprint"] = json!("7".repeat(64));
            base["shards"]["Before"]["fingerprint"] = current["fingerprint"].clone();
            assert!(previous("math", &base, &keys, &current).is_err());
            Ok(())
        }
    }
}
