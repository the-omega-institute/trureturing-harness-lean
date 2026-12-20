//! Resume checkpoint index admission. The caller checks predecessor authorization.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
const MAX_BYTES: usize = 32 * 1024 * 1024;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (bytes <= 33554432)))]
fn within_limit(bytes: usize) -> bool {
    bytes <= 33_554_432
}

// Run and attempt are decimal strings with no machine-integer upper bound.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (
    value@.len() > 0 && value@[0] != ('0' as u8)
    && forall|j: int| 0 <= j < value@.len() ==>
        ('0' as u8) <= (#[trigger] value@[j]) <= ('9' as u8)
)))]
fn positive_id(value: &[u8]) -> bool {
    if value.is_empty() || value[0] == ('0' as u8) {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= value.len(), value.len() > 0, value@[0] != ('0' as u8),
            forall|j: int| 0 <= j < i ==> ('0' as u8) <= (#[trigger] value@[j]) <= ('9' as u8),
        decreases value.len() - i,
    ))]
    while i < value.len() {
        let byte = value[i];
        if !(('0' as u8) <= byte && byte <= ('9' as u8)) {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (
    1 <= shards <= 8 && 1 <= smallest && largest <= 4 && smallest <= largest
)))]
fn valid_group(shards: usize, smallest: usize, largest: usize) -> bool {
    shards > 0 && shards <= 8 && smallest > 0 && largest <= 4 && smallest <= largest
}

// Unique JSON object keys make inclusion plus equal cardinality sufficient.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (
    expected == actual && all_known && valid_digests
)))]
fn exact_inventory(expected: usize, actual: usize, all_known: bool, valid_digests: bool) -> bool {
    expected == actual && all_known && valid_digests
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::{MAX_BYTES, exact_inventory, positive_id, valid_group, within_limit};
    use crate::publication_policy::{commit_id, lowercase_hex};
    use crate::sparse_manifest::runtime::decode;
    use crate::staged_compiler::runtime::fingerprint;
    use rustix::fs::OFlags;
    use serde_json::Value;
    use std::collections::BTreeSet;
    use std::fs::File;
    use std::io::{ErrorKind, Read};
    use std::os::unix::fs::OpenOptionsExt;
    use std::path::Path;

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    const FIELDS: [&str; 8] = [
        "binding",
        "state",
        "owner",
        "layout",
        "entries",
        "sources",
        "fingerprints",
        "required",
    ];

    pub(crate) fn read(path: &Path, binding: &Value) -> Result<Value> {
        // Check the same descriptor we read. Opening a FIFO must not wait for a writer.
        let file = match File::options()
            .read(true)
            .custom_flags((OFlags::NOFOLLOW | OFlags::NONBLOCK).bits() as i32)
            .open(path)
        {
            Ok(file) => file,
            Err(error) if error.kind() == ErrorKind::NotFound => return Ok(Value::Null),
            Err(error) => return Err(error.into()),
        };
        if !file.metadata()?.is_file() {
            return Err("Actions shard index must be a regular file".into());
        }
        let mut bytes = Vec::new();
        file.take(MAX_BYTES as u64 + 1).read_to_end(&mut bytes)?;
        if !within_limit(bytes.len()) {
            return Err("Actions shard index too large".into());
        }
        let record = decode(&bytes)?;
        validate(&record, binding)?;
        Ok(record)
    }

    fn owner_valid(owner: &Value) -> bool {
        owner.as_object().is_some_and(|fields| fields.len() == 4)
            && owner["commit"]
                .as_str()
                .is_some_and(|s| commit_id(s.as_bytes()))
            && owner["ref"].as_str().is_some_and(|s| {
                s == "refs/heads/dev"
                    || s.strip_prefix("refs/heads/integration-")
                        .is_some_and(|suffix| {
                            !suffix.is_empty()
                                && suffix
                                    .bytes()
                                    .all(|b| b.is_ascii_alphanumeric() || b"._/-".contains(&b))
                        })
            })
            && ["run", "attempt"].iter().all(|&key| {
                owner[key]
                    .as_str()
                    .is_some_and(|s| positive_id(s.as_bytes()))
            })
    }

    fn digest(value: &Value) -> bool {
        value
            .as_str()
            .is_some_and(|s| lowercase_hex(s.as_bytes(), 64))
    }

    fn inventory(value: &Value, expected: usize, known: impl Fn(&str) -> bool) -> bool {
        value.as_object().is_some_and(|rows| {
            exact_inventory(
                expected,
                rows.len(),
                rows.keys().all(|key| known(key)),
                rows.values().all(digest),
            )
        })
    }

    fn check_required(required: &Value, entries: &serde_json::Map<String, Value>) -> Result<()> {
        const INVALID: &str = "invalid required Actions shard inventory";
        let required = required.as_object().ok_or(INVALID)?;
        for (key, paths) in required {
            let paths = paths.as_array().ok_or(INVALID)?;
            if !entries.contains_key(key) || paths.is_empty() {
                return Err(INVALID.into());
            }
            let mut seen = BTreeSet::new();
            for path in paths {
                let name = path.as_str().ok_or(INVALID)?;
                if name.split('/').any(|part| matches!(part, "" | "." | "..")) {
                    return Err(format!("invalid member path: {name}").into());
                }
                seen.insert(name);
            }
            if seen.len() != paths.len() {
                return Err(INVALID.into());
            }
        }
        if !required.is_empty() {
            return Err("incomplete Actions shard index claims required output coverage".into());
        }
        Ok(())
    }

    pub(crate) fn validate(record: &Value, binding: &Value) -> Result<()> {
        if record["state"] != "resume"
            || !record.as_object().is_some_and(|fields| {
                fields.len() == FIELDS.len() && FIELDS.iter().all(|&key| fields.contains_key(key))
            })
        {
            return Err("incompatible Actions shard index".into());
        }
        if &record["binding"] != binding {
            return Err("incompatible Actions shard index binding".into());
        }
        if !owner_valid(&record["owner"]) {
            return Err("invalid Actions shard owner".into());
        }
        let (Some(layout), Some(entries), Some(_)) = (
            record["layout"].as_object(),
            record["entries"].as_object(),
            record["sources"].as_object(),
        ) else {
            return Err("invalid Actions shard layout".into());
        };
        let mut used = BTreeSet::new();
        for (key, group) in layout {
            let shards = group.as_array().ok_or("invalid Actions shard ID")?;
            let mut smallest = usize::MAX;
            let mut largest = 0;
            for shard in shards {
                let width = shard.as_array().ok_or("invalid Actions shard ID")?.len();
                smallest = smallest.min(width);
                largest = largest.max(width);
            }
            if !valid_group(shards.len(), smallest, largest) || fingerprint(group)? != *key {
                return Err("invalid Actions shard ID".into());
            }
            for module in shards.iter().filter_map(Value::as_array).flatten() {
                let name = module.as_str().unwrap_or_default();
                if name.is_empty() || !used.insert(name) {
                    return Err("invalid or duplicate Actions shard module".into());
                }
            }
        }
        if entries.iter().any(|(key, value)| {
            !(layout.contains_key(key) || matches!(key.as_str(), "extras" | "report"))
                || !digest(value)
        }) {
            return Err("invalid Actions shard entry".into());
        }
        if !inventory(&record["fingerprints"], entries.len(), |key| {
            entries.contains_key(key)
        }) {
            return Err("invalid Actions shard fingerprint".into());
        }
        check_required(&record["required"], entries)?;
        if !inventory(&record["sources"], used.len(), |name| used.contains(name)) {
            return Err("invalid Actions source membership".into());
        }
        Ok(())
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use serde_json::json;
        use std::fs;

        fn record() -> Value {
            json!({
                "state": "resume", "binding": {"source_commit": "a".repeat(40)},
                "owner": {"commit": "a".repeat(40), "ref": "refs/heads/dev",
                          "run": "21", "attempt": "1"},
                "layout": {}, "entries": {}, "fingerprints": {}, "sources": {}, "required": {}
            })
        }

        fn group(index: &mut Value, group: Value) -> String {
            let key = fingerprint(&group).unwrap();
            for shard in group.as_array().unwrap() {
                for name in shard.as_array().unwrap() {
                    if let Some(name) = name.as_str() {
                        index["sources"][name] = json!("a".repeat(64));
                    }
                }
            }
            index["layout"][&key] = group;
            key
        }

        fn rejected(index: &Value, expected: &str) {
            let error = validate(index, &index["binding"]).unwrap_err();
            assert_eq!(error.to_string(), expected);
        }

        #[test]
        fn refuses_linked_and_non_regular_indexes() -> Result<()> {
            use crate::module_promotion::runtime::Scratch;
            use std::ffi::CString;
            use std::os::unix::fs::symlink;

            let tmp = Scratch::named(&std::env::temp_dir(), "checkpoint-index-type")?;
            let path = tmp.0.join("index.json");
            let target = tmp.0.join("target");
            let index = record();
            let binding = &index["binding"];
            fs::write(&target, serde_json::to_vec(&index)?)?;
            symlink(&target, &path)?;
            assert!(read(&path, binding).is_err());
            fs::remove_file(target)?;
            assert!(read(&path, binding).is_err());
            fs::remove_file(&path)?;
            assert_eq!(read(&path, binding)?, Value::Null);
            assert!(read(&tmp.0, binding).is_err());

            let fifo = CString::new(path.as_os_str().as_encoded_bytes())?;
            // SAFETY: the NUL-terminated path remains valid throughout mkfifo.
            assert_eq!(unsafe { libc::mkfifo(fifo.as_ptr(), 0o600) }, 0);
            assert!(read(&path, binding).is_err());
            Ok(())
        }

        #[test]
        fn bounded_read_and_unique_keys() -> Result<()> {
            let path = std::env::temp_dir().join(format!("resume-{}.json", uuid::Uuid::new_v4()));
            let index = record();
            let binding = &index["binding"];
            assert_eq!(read(&path, binding)?, Value::Null);
            let mut data = serde_json::to_vec(&index)?;
            data.resize(32 * 1024 * 1024, b' ');
            fs::write(&path, &data)?;
            assert_eq!(read(&path, binding)?, index);
            data.push(b' ');
            fs::write(&path, &data)?;
            assert_eq!(
                read(&path, binding).unwrap_err().to_string(),
                "Actions shard index too large"
            );
            let original = index.to_string();
            for duplicate in [
                original.replace(
                    r#""state":"resume""#,
                    r#""state":"resume","state":"resume""#,
                ),
                original.replace(r#""run":"21""#, r#""run":"21","r\u0075n":"21""#),
            ] {
                fs::write(&path, duplicate)?;
                assert!(
                    read(&path, binding)
                        .unwrap_err()
                        .to_string()
                        .contains("duplicate")
                );
            }
            fs::write(&path, b"{")?;
            assert!(read(&path, binding).is_err());
            fs::remove_file(path)?;
            Ok(())
        }

        #[test]
        fn resume_header_and_owner() -> Result<()> {
            let mut index = record();
            let binding = index["binding"].clone();
            validate(&index, &binding)?;
            assert!(validate(&index, &json!({})).is_err());
            for field in FIELDS {
                let mut bad = index.clone();
                bad.as_object_mut().unwrap().remove(field);
                rejected(&bad, "incompatible Actions shard index");
            }
            for (field, value) in [("state", json!("complete")), ("extra", Value::Null)] {
                let mut bad = index.clone();
                bad[field] = value;
                rejected(&bad, "incompatible Actions shard index");
            }
            for field in ["layout", "entries", "sources"] {
                let mut bad = index.clone();
                bad[field] = json!([]);
                rejected(&bad, "invalid Actions shard layout");
            }
            index["owner"]["ref"] = json!("refs/heads/integration-ci-a.b_1/x-tests");
            index["owner"]["run"] = json!("9".repeat(40));
            validate(&index, &binding)?;
            for (field, value) in [
                ("commit", json!("A".repeat(40))),
                ("commit", json!("a".repeat(39))),
                ("ref", json!("refs/heads/integration-")),
                ("ref", json!("refs/heads/integration-a b")),
                ("ref", json!("refs/tags/dev")),
                ("run", json!(1)),
                ("run", json!("01")),
                ("attempt", json!("0")),
                ("attempt", json!("1x")),
                ("extra", Value::Null),
            ] {
                let mut bad = index.clone();
                bad["owner"][field] = value;
                rejected(&bad, "invalid Actions shard owner");
            }
            Ok(())
        }

        #[test]
        fn group_limits_and_global_membership() -> Result<()> {
            let mut index = record();
            let full: Vec<_> = (0..8)
                .map(|i| (0..4).map(|j| format!("M{i}.{j}")).collect::<Vec<_>>())
                .collect();
            group(&mut index, json!(full));
            let key = group(&mut index, json!([["A", "\u{3a9}", "\u{1f600}", "\u{7f}"]]));
            assert_eq!(
                key,
                "1fcb7f03477ca178dac408d2e4de1405aa8125e1917b793f62d9c0dd29454c61"
            );
            validate(&index, &index["binding"])?;
            for invalid in [Value::Null, json!(["A"])] {
                let mut bad = index.clone();
                bad["layout"][&key] = invalid;
                rejected(&bad, "invalid Actions shard ID");
            }
            for invalid in [
                json!([]),
                json!([[]]),
                json!([["a", "b", "c", "d", "e"]]),
                json!(vec![vec!["a"]; 9]),
            ] {
                let mut bad = record();
                group(&mut bad, invalid);
                rejected(&bad, "invalid Actions shard ID");
            }
            for invalid in [
                json!([[""]]),
                json!([[1]]),
                json!([["X"], ["X"]]),
                json!([["A"]]),
            ] {
                let mut bad = index.clone();
                group(&mut bad, invalid);
                rejected(&bad, "invalid or duplicate Actions shard module");
            }
            index["layout"][&key] = json!([["B"]]);
            rejected(&index, "invalid Actions shard ID");
            Ok(())
        }

        #[test]
        fn partial_entries_require_exact_inventories() -> Result<()> {
            let mut index = record();
            let key = group(&mut index, json!([["A"]]));
            group(&mut index, json!([["B"]]));
            for entry in [key.as_str(), "extras", "report"] {
                index["entries"][entry] = json!("a".repeat(64));
                index["fingerprints"][entry] = json!("b".repeat(64));
            }
            validate(&index, &index["binding"])?;
            for (field, name, message) in [
                ("entries", "extras", "invalid Actions shard entry"),
                (
                    "fingerprints",
                    "report",
                    "invalid Actions shard fingerprint",
                ),
                ("sources", "B", "invalid Actions source membership"),
            ] {
                let mut bad = index.clone();
                bad[field][name] = json!("A".repeat(64));
                rejected(&bad, message);
                let mut bad = index.clone();
                bad[field].as_object_mut().unwrap().remove(name);
                if field != "entries" {
                    rejected(&bad, message);
                }
                bad[field]["other"] = json!("a".repeat(64));
                rejected(&bad, message);
            }
            Ok(())
        }

        #[test]
        fn required_inventory_is_checked_before_resume_coverage() {
            let mut index = record();
            index["entries"]["extras"] = json!("a".repeat(64));
            index["fingerprints"]["extras"] = json!("b".repeat(64));
            for invalid in [
                Value::Null,
                json!({"unknown": ["lib/A"]}),
                json!({"extras": "lib/A"}),
                json!({"extras": []}),
                json!({"extras": [1]}),
                json!({"extras": ["lib/A", "lib/A"]}),
            ] {
                index["required"] = invalid;
                rejected(&index, "invalid required Actions shard inventory");
            }
            for path in ["", "/A", "lib/../A", "lib/./A", "lib//A", "lib/"] {
                index["required"] = json!({"extras": [path]});
                rejected(&index, &format!("invalid member path: {path}"));
            }
            index["required"] = json!({"extras": ["lib/A.olean"]});
            rejected(
                &index,
                "incomplete Actions shard index claims required output coverage",
            );
        }
    }
}
