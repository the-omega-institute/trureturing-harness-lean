//! Actions restore indexes, including complete snapshots predating the runtime field.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (exact || (complete && has_runtime && legacy)),
))]
fn compatible(exact: bool, complete: bool, has_runtime: bool, legacy: bool) -> bool {
    exact || (complete && has_runtime && legacy)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == ((!resume || !has_paths) && (!complete || has_group)),
))]
fn coverage(resume: bool, complete: bool, has_paths: bool, has_group: bool) -> bool {
    !(resume && has_paths) && !(complete && !has_group)
}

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

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::{compatible, coverage, positive_id};
    use crate::legacy_seed::{seed_group, seed_shard};
    use crate::observer_io::wire_json;
    use serde::de::{self, DeserializeSeed, Deserializer, MapAccess, SeqAccess, Visitor};
    use serde_json::{Map, Value};
    use sha2::{Digest, Sha256};
    use std::borrow::Cow;
    use std::collections::BTreeSet;
    use std::fmt;
    use std::fs::File;
    use std::io::Read;
    use std::path::Path;

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    const LIMIT: usize = 32 * 1024 * 1024;
    const DUPLICATE: &str = "duplicate Actions shard index field";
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

    // Only these two objects can report different errors depending on key order.
    #[derive(Default)]
    struct Order {
        layout: Vec<String>,
        required: Vec<String>,
    }

    enum Reader<'a> {
        Root(&'a mut Order),
        Ordered(&'a mut Vec<String>),
        Other,
    }

    impl<'de> DeserializeSeed<'de> for Reader<'_> {
        type Value = Value;

        fn deserialize<D: Deserializer<'de>>(self, d: D) -> std::result::Result<Value, D::Error> {
            d.deserialize_any(self)
        }
    }

    impl<'de> Visitor<'de> for Reader<'_> {
        type Value = Value;

        fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str("an Actions shard index value")
        }

        fn visit_map<M: MapAccess<'de>>(
            mut self,
            mut map: M,
        ) -> std::result::Result<Value, M::Error> {
            let mut fields = Map::new();
            let mut duplicate = false;
            while let Some(key) = map.next_key::<String>()? {
                let child = match &mut self {
                    Reader::Root(order) if key == "layout" => Reader::Ordered(&mut order.layout),
                    Reader::Root(order) if key == "required" => {
                        Reader::Ordered(&mut order.required)
                    }
                    Reader::Ordered(keys) => {
                        keys.push(key.clone());
                        Reader::Other
                    }
                    _ => Reader::Other,
                };
                let value = map.next_value_seed(child)?;
                duplicate |= fields.insert(key, value).is_some();
            }
            if duplicate {
                return Err(de::Error::custom(DUPLICATE));
            }
            Ok(Value::Object(fields))
        }

        fn visit_seq<S: SeqAccess<'de>>(self, mut seq: S) -> std::result::Result<Value, S::Error> {
            let mut items = Vec::new();
            while let Some(item) = seq.next_element_seed(Reader::Other)? {
                items.push(item);
            }
            Ok(Value::Array(items))
        }

        fn visit_str<E>(self, s: &str) -> std::result::Result<Value, E> {
            Ok(s.into())
        }
        fn visit_u64<E>(self, n: u64) -> std::result::Result<Value, E> {
            Ok(n.into())
        }
        fn visit_i64<E>(self, n: i64) -> std::result::Result<Value, E> {
            Ok(n.into())
        }
        fn visit_f64<E>(self, n: f64) -> std::result::Result<Value, E> {
            Ok(n.into())
        }
        fn visit_bool<E>(self, b: bool) -> std::result::Result<Value, E> {
            Ok(b.into())
        }
        fn visit_unit<E>(self) -> std::result::Result<Value, E> {
            Ok(Value::Null)
        }
    }

    // json.loads(bytes) recognizes a BOM and the zero bytes of a UTF-16/32 prefix.
    fn text(bytes: &[u8]) -> Result<Cow<'_, str>> {
        let (width, little, data) = match bytes {
            [0, 0, 0xfe, 0xff, rest @ ..] => (4, false, rest),
            [0xff, 0xfe, 0, 0, rest @ ..] => (4, true, rest),
            [0xfe, 0xff, rest @ ..] => (2, false, rest),
            [0xff, 0xfe, rest @ ..] => (2, true, rest),
            [0, 0, _, _, ..] => (4, false, bytes),
            [_, 0, 0, 0, ..] => (4, true, bytes),
            [0, _, _, _, ..] | [0, _] => (2, false, bytes),
            [_, 0, _, _, ..] | [_, 0] => (2, true, bytes),
            _ => {
                let utf8 = bytes.strip_prefix(&[0xef, 0xbb, 0xbf]).unwrap_or(bytes);
                return Ok(Cow::Borrowed(std::str::from_utf8(utf8)?));
            }
        };
        if !data.len().is_multiple_of(width) {
            return Err("truncated data".into());
        }
        let mut decoded = String::new();
        if width == 2 {
            let words = data.chunks_exact(2).map(|pair| {
                let word = [pair[0], pair[1]];
                if little {
                    u16::from_le_bytes(word)
                } else {
                    u16::from_be_bytes(word)
                }
            });
            for ch in char::decode_utf16(words) {
                decoded.push(ch?);
            }
        } else {
            for chunk in data.chunks_exact(4) {
                let word = chunk.try_into()?;
                let scalar = if little {
                    u32::from_le_bytes(word)
                } else {
                    u32::from_be_bytes(word)
                };
                decoded.push(char::try_from(scalar)?);
            }
        }
        Ok(Cow::Owned(decoded))
    }

    fn diagnostic(input: &str, error: serde_json::Error) -> String {
        let message = error.to_string();
        if message.starts_with(DUPLICATE) {
            return DUPLICATE.to_owned();
        }
        // JSONDecodeError positions count characters, serde_json columns count bytes.
        let mut offset = if error.is_eof() {
            input.len()
        } else {
            let start = input
                .split_inclusive('\n')
                .take(error.line().saturating_sub(1))
                .map(str::len)
                .sum::<usize>();
            input.floor_char_boundary(start + error.column().saturating_sub(1))
        };
        // Python points at the opening quote for a truncated string. At object EOF
        // the last completed string can be either a key or a value.
        let unterminated = message.starts_with("EOF while parsing a string");
        let mut key_without_colon = false;
        if unterminated
            || (message.starts_with("EOF while parsing an object")
                && input.trim_end().ends_with('"'))
        {
            let mut quoted = false;
            let mut escaped = false;
            let mut start = 0;
            for (i, b) in input.bytes().enumerate() {
                if escaped {
                    escaped = false;
                } else if b == b'\\' {
                    escaped = true;
                } else if b == b'"' {
                    if !quoted {
                        start = i;
                    }
                    quoted = !quoted;
                }
            }
            if unterminated {
                offset = start;
            } else {
                key_without_colon = input[..start].trim_end().ends_with(['{', ',']);
            }
        }
        let before = &input[..offset];
        let problem = if unterminated {
            "Unterminated string starting at"
        } else if message.starts_with("key must be a string")
            || (error.is_eof() && before.trim_end().ends_with('{'))
        {
            "Expecting property name enclosed in double quotes"
        } else if message.starts_with("expected value")
            || message.starts_with("EOF while parsing a value")
        {
            "Expecting value"
        } else if message.starts_with("trailing characters") {
            "Extra data"
        } else if message.starts_with("expected `:`") || key_without_colon {
            "Expecting ':' delimiter"
        } else if message.starts_with("expected `,`") || error.is_eof() {
            "Expecting ',' delimiter"
        } else {
            return message;
        };
        let line = before.bytes().filter(|&b| b == b'\n').count() + 1;
        let column = before
            .rsplit('\n')
            .next()
            .unwrap_or_default()
            .chars()
            .count()
            + 1;
        format!(
            "{problem}: line {line} column {column} (char {})",
            before.chars().count()
        )
    }

    fn owner_valid(owner: &Value) -> bool {
        owner.as_object().is_some_and(|fields| fields.len() == 4)
            && owner["commit"].as_str().is_some_and(|id| {
                id.len() == 40
                    && id
                        .bytes()
                        .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
            })
            && owner["ref"].as_str().is_some_and(|name| {
                name == "refs/heads/dev"
                    || name
                        .strip_prefix("refs/heads/integration-")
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
                    .is_some_and(|id| positive_id(id.as_bytes()))
            })
    }

    fn matches_binding(prior: &Value, binding: &Value, state: &str) -> bool {
        let exact = prior == binding;
        let runtime = binding.get("runtime").is_some();
        let legacy = !exact
            && state == "complete"
            && runtime
            && prior.as_object().is_some_and(|old| {
                binding.as_object().is_some_and(|current| {
                    old.len() + 1 == current.len()
                        && current
                            .iter()
                            .all(|(k, v)| k == "runtime" || old.get(k) == Some(v))
                })
            });
        compatible(exact, state == "complete", runtime, legacy)
    }

    fn check_required(
        value: &Value,
        keys: &[String],
        entries: &Map<String, Value>,
        state: &str,
    ) -> Result<()> {
        const INVALID: &str = "invalid required Actions shard inventory";
        let required = value.as_object().ok_or(INVALID)?;
        let mut has_group = false;
        for key in keys {
            if !entries.contains_key(key) {
                return Err(INVALID.into());
            }
            let paths = required[key.as_str()].as_array().ok_or(INVALID)?;
            if paths.is_empty() {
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
            // A later invalid path takes precedence over duplicates in this list.
            if seen.len() != paths.len() {
                return Err(INVALID.into());
            }
            has_group |= !matches!(key.as_str(), "extras" | "report");
        }
        if !coverage(
            state == "resume",
            state == "complete",
            !required.is_empty(),
            has_group,
        ) {
            return Err(if state == "resume" {
                "incomplete Actions shard index claims required output coverage"
            } else {
                "complete Actions shard index lacks required outputs"
            }
            .into());
        }
        Ok(())
    }

    fn valid_digest(value: &Value) -> bool {
        value.as_str().is_some_and(crate::digest)
    }

    fn validate(record: &Value, order: &Order, binding: &Value, state: &str) -> Result<()> {
        if record["state"] != state
            || !record.as_object().is_some_and(|fields| {
                fields.len() == FIELDS.len() && FIELDS.iter().all(|&key| fields.contains_key(key))
            })
        {
            return Err("incompatible Actions shard index".into());
        }
        if !matches_binding(&record["binding"], binding, state) {
            return Err("incompatible Actions shard index binding".into());
        }
        if !owner_valid(&record["owner"]) {
            return Err("invalid Actions shard owner".into());
        }
        let (Some(layout), Some(entries), Some(sources)) = (
            record["layout"].as_object(),
            record["entries"].as_object(),
            record["sources"].as_object(),
        ) else {
            return Err("invalid Actions shard layout".into());
        };
        let mut used = BTreeSet::new();
        for key in &order.layout {
            let group = &layout[key.as_str()];
            let shards = group.as_array().ok_or("invalid Actions shard ID")?;
            // Reject malformed dimensions before serializing or hashing the group.
            let matches = (1..=8).contains(&shards.len())
                && shards
                    .iter()
                    .all(|s| s.as_array().is_some_and(|a| seed_shard(a.len())))
                && format!("{:x}", Sha256::digest(wire_json(group)?)) == *key;
            if !seed_group(matches, shards.len()) {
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
                || !valid_digest(value)
        }) {
            return Err("invalid Actions shard entry".into());
        }
        if !record["fingerprints"].as_object().is_some_and(|rows| {
            rows.len() == entries.len()
                && rows
                    .iter()
                    .all(|(k, v)| entries.contains_key(k) && valid_digest(v))
        }) {
            return Err("invalid Actions shard fingerprint".into());
        }
        check_required(&record["required"], &order.required, entries, state)?;
        if sources.len() != used.len()
            || sources
                .iter()
                .any(|(k, v)| !used.contains(k.as_str()) || !valid_digest(v))
        {
            return Err("invalid Actions source membership".into());
        }
        Ok(())
    }

    fn decode(bytes: &[u8], binding: &Value, state: &str) -> Result<Value> {
        if bytes.len() > LIMIT {
            return Err("Actions shard index too large".into());
        }
        let input = text(bytes)?;
        let mut decoder = serde_json::Deserializer::from_str(&input);
        let mut order = Order::default();
        let record = Reader::Root(&mut order)
            .deserialize(&mut decoder)
            .and_then(|value| decoder.end().map(|_| value))
            .map_err(|error| diagnostic(&input, error))?;
        validate(&record, &order, binding, state)?;
        Ok(record)
    }

    pub(crate) fn read(path: &Path, binding: &Value, state: &str) -> Result<Value> {
        // Path.is_file() follows a link to a regular file and treats other kinds as missing.
        if !path.is_file() {
            return Err("Actions shard index missing".into());
        }
        let mut data = Vec::new();
        File::open(path)?
            .take(LIMIT as u64 + 1)
            .read_to_end(&mut data)?;
        decode(&data, binding, state)
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use serde_json::json;
        use std::fs;

        fn index(state: &str) -> Value {
            // Python compact ASCII JSON, including a surrogate pair and DEL.
            let key = "1fcb7f03477ca178dac408d2e4de1405aa8125e1917b793f62d9c0dd29454c61";
            let names = ["A", "\u{3a9}", "\u{1f600}", "\u{7f}"];
            let mut record = json!({
                "state": state,
                "binding": {"config": "c", "execution": "e"},
                "owner": {"commit": "a".repeat(40), "ref": "refs/heads/dev", "run": "21", "attempt": "1"},
                "layout": {(key): [names]},
                "entries": {},
                "fingerprints": {},
                "sources": {},
                "required": {}
            });
            for name in names {
                record["sources"][name] = json!("1".repeat(64));
            }
            for name in [key, "report", "extras"] {
                record["entries"][name] = json!("2".repeat(64));
                record["fingerprints"][name] = json!("3".repeat(64));
            }
            if state == "complete" {
                record["binding"]["runtime"] = json!("r");
                record["required"][key] = json!(["lib/A.olean"]);
            }
            record
        }

        fn check(record: &Value, binding: &Value, state: &str) -> Result<Value> {
            decode(&serde_json::to_vec(record)?, binding, state)
        }

        fn reject(record: &Value, message: &str) {
            let result = check(
                record,
                &record["binding"],
                record["state"].as_str().unwrap(),
            );
            assert_eq!(result.unwrap_err().to_string(), message);
        }

        #[test]
        fn binding_is_exact_except_for_complete_without_runtime() -> Result<()> {
            let mut record = index("complete");
            let binding = record["binding"].clone();
            assert_eq!(check(&record, &binding, "complete")?, record);
            record["binding"].as_object_mut().unwrap().remove("runtime");
            assert_eq!(check(&record, &binding, "complete")?, record);
            for state in ["complete", "resume"] {
                let mut bad = record.clone();
                bad["state"] = json!(state);
                bad["owner"] = Value::Null;
                if state == "complete" {
                    bad["binding"]["config"] = json!("other");
                }
                assert_eq!(
                    check(&bad, &binding, state).unwrap_err().to_string(),
                    "incompatible Actions shard index binding"
                );
                bad["extra"] = Value::Null;
                assert_eq!(
                    check(&bad, &binding, state).unwrap_err().to_string(),
                    "incompatible Actions shard index"
                );
            }
            Ok(())
        }

        #[test]
        fn owner_precedes_layout_and_has_unbounded_decimal_ids() -> Result<()> {
            let mut record = index("resume");
            record["owner"]["run"] = json!("9".repeat(50));
            record["owner"]["ref"] = json!("refs/heads/integration-ci-a.b_1/x-tests");
            check(&record, &record["binding"], "resume")?;
            record["layout"] = Value::Null;
            reject(&record, "invalid Actions shard layout");
            for (field, value) in [
                ("run", json!("01")),
                ("attempt", json!("0")),
                ("run", json!(1)),
                ("attempt", json!("3a")),
                ("commit", json!("A".repeat(40))),
                ("ref", json!("refs/heads/integration-")),
                ("ref", json!("refs/heads/integration-x y")),
                ("extra", Value::Null),
            ] {
                let mut bad = record.clone();
                bad["owner"][field] = value;
                reject(&bad, "invalid Actions shard owner");
            }
            Ok(())
        }

        #[test]
        fn layout_checks_digest_before_names_and_keeps_input_order() {
            let mut record = index("resume");
            for group in [
                json!([]),
                json!([[]]),
                json!([["a", "b", "c", "d", "e"]]),
                json!(vec![vec!["x"]; 9]),
            ] {
                let key = format!("{:x}", Sha256::digest(group.to_string()));
                record["layout"] = json!({(key): group});
                reject(&record, "invalid Actions shard ID");
            }
            record["layout"] = json!({"wrong": [["x", "x"]]});
            reject(&record, "invalid Actions shard ID");
            record["layout"] = json!({});
            let key = format!("{:x}", Sha256::digest(br#"[["x"],["x"]]"#));
            let raw = record.to_string().replace(
                r#""layout":{}"#,
                &format!(r#""layout":{{"{key}":[["x"],["x"]],"!":[]}}"#),
            );
            assert_eq!(
                decode(raw.as_bytes(), &record["binding"], "resume")
                    .unwrap_err()
                    .to_string(),
                "invalid or duplicate Actions shard module"
            );
        }

        #[test]
        fn partial_entries_and_error_priority() -> Result<()> {
            let mut record = index("resume");
            record["entries"] = json!({});
            record["fingerprints"] = json!({});
            check(&record, &record["binding"], "resume")?;
            record["sources"]["A"] = json!("A".repeat(64));
            reject(&record, "invalid Actions source membership");
            record["required"] = json!({"report": ["lib/A"]});
            reject(&record, "invalid required Actions shard inventory");
            record["fingerprints"]["unknown"] = json!("a".repeat(64));
            reject(&record, "invalid Actions shard fingerprint");
            record["entries"]["unknown"] = json!("a".repeat(64));
            reject(&record, "invalid Actions shard entry");
            Ok(())
        }

        #[test]
        fn required_paths_precede_coverage_and_sources() {
            let mut record = index("complete");
            record["sources"] = json!({});
            for inventory in [json!({}), json!({"report":["r"],"extras":["e"]})] {
                record["required"] = inventory;
                reject(
                    &record,
                    "complete Actions shard index lacks required outputs",
                );
            }
            record["state"] = json!("resume");
            reject(
                &record,
                "incomplete Actions shard index claims required output coverage",
            );
            for paths in [
                json!([]),
                json!(["x", "x"]),
                json!([1, "../bad"]),
                Value::Null,
            ] {
                record["required"] = json!({"report": paths});
                reject(&record, "invalid required Actions shard inventory");
            }
            for path in ["", "/A", "a/../A", "a/./A", "a//A", "a/"] {
                record["required"] = json!({"report": ["x", "x", path]});
                reject(&record, &format!("invalid member path: {path}"));
            }
            record["required"] = json!({});
            let raw = record.to_string().replace(
                r#""required":{}"#,
                r#""required":{"report":["../bad"],"extras":[]}"#,
            );
            assert_eq!(
                decode(raw.as_bytes(), &record["binding"], "resume")
                    .unwrap_err()
                    .to_string(),
                "invalid member path: ../bad"
            );
        }

        #[test]
        fn json_encoding_and_duplicate_keys_before_schema() -> Result<()> {
            let record = index("resume");
            let binding = &record["binding"];
            let bytes: Vec<_> = record
                .to_string()
                .encode_utf16()
                .flat_map(u16::to_le_bytes)
                .collect();
            assert_eq!(decode(&bytes, binding, "resume")?, record);
            for input in [r#"{"k":1,"k":2}"#, r#"{"x":[{"a":1,"\u0061":2}]}"#] {
                assert_eq!(
                    decode(input.as_bytes(), binding, "resume")
                        .unwrap_err()
                        .to_string(),
                    DUPLICATE
                );
            }
            assert_eq!(
                decode(b"{", binding, "resume").unwrap_err().to_string(),
                "Expecting property name enclosed in double quotes: line 1 column 2 (char 1)"
            );
            assert_eq!(
                decode(br#"{"x":1,"k""#, binding, "resume")
                    .unwrap_err()
                    .to_string(),
                "Expecting ':' delimiter: line 1 column 11 (char 10)"
            );
            assert_eq!(
                decode(br#"{"x":"bad"#, binding, "resume")
                    .unwrap_err()
                    .to_string(),
                "Unterminated string starting at: line 1 column 6 (char 5)"
            );
            Ok(())
        }

        #[cfg(unix)]
        #[test]
        fn read_follows_regular_file_links_and_bounds_the_input() -> Result<()> {
            let dir = std::env::temp_dir().join(format!("actions-index-{}", uuid::Uuid::new_v4()));
            fs::create_dir(&dir)?;
            let file = dir.join("index");
            let link = dir.join("link");
            std::os::unix::fs::symlink("index", &link)?;
            let record = index("complete");
            let binding = &record["binding"];
            for path in [&dir, &file, &link] {
                assert_eq!(
                    read(path, binding, "complete").unwrap_err().to_string(),
                    "Actions shard index missing"
                );
            }
            let mut bytes = serde_json::to_vec(&record)?;
            bytes.resize(LIMIT, b' ');
            fs::write(&file, bytes)?;
            assert_eq!(read(&link, binding, "complete")?, record);
            File::options()
                .write(true)
                .open(&file)?
                .set_len(LIMIT as u64 + 1)?;
            assert_eq!(
                read(&link, binding, "complete").unwrap_err().to_string(),
                "Actions shard index too large"
            );
            fs::remove_dir_all(dir)?;
            Ok(())
        }
    }
}
