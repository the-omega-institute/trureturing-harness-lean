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
    use crate::actions_identity::runtime::{diagnostic, file_error, syntax_error};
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
    const INCOMPATIBLE: &str = "ValueError: incompatible Actions shard index";
    const DUPLICATE: &str = "ValueError: duplicate Actions shard index field";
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

    fn unicode_error(codec: &str, bytes: &[u8], start: usize, len: usize, reason: &str) -> String {
        let detail = if len == 1 {
            format!("byte 0x{:02x} in position {start}", bytes[start])
        } else {
            format!("bytes in position {start}-{}", start + len - 1)
        };
        format!("UnicodeDecodeError: '{codec}' codec can't decode {detail}: {reason}")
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
                let text = std::str::from_utf8(utf8).map_err(|error| {
                    let start = error.valid_up_to();
                    if matches!(utf8[start..], [0xed, 0xa0..=0xbf, 0x80..=0xbf, ..]) {
                        if let Ok(before) = std::str::from_utf8(&utf8[..start]) {
                            return syntax_error(before, before.len(), true, INCOMPATIBLE);
                        }
                    }
                    let reason = match error.error_len() {
                        None => "unexpected end of data",
                        Some(_) if matches!(utf8[start], 0xc2..=0xf4) => {
                            "invalid continuation byte"
                        }
                        Some(_) => "invalid start byte",
                    };
                    let len = error.error_len().unwrap_or(utf8.len() - start);
                    let mut message = unicode_error("utf-8", utf8, start, len, reason);
                    if utf8.len() != bytes.len() {
                        message.push_str("\ndecoding with 'utf-8-sig' codec failed");
                    }
                    message
                })?;
                return Ok(Cow::Borrowed(text));
            }
        };
        let failure = |start, len, reason: &str| {
            let codec = match (width, little) {
                (2, true) => "utf-16-le",
                (2, false) => "utf-16-be",
                (_, true) => "utf-32-le",
                (_, false) => "utf-32-be",
            };
            let mut message = unicode_error(codec, bytes, start, len, reason);
            if data.len() == bytes.len() {
                message.push_str(&format!("\ndecoding with '{codec}' codec failed"));
            }
            message
        };
        if !data.len().is_multiple_of(width) {
            let rest = data.len() % width;
            return Err(failure(bytes.len() - rest, rest, "truncated data").into());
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
                match ch {
                    Ok(ch) => decoded.push(ch),
                    Err(_) => {
                        return Err(
                            syntax_error(&decoded, decoded.len(), true, INCOMPATIBLE).into()
                        );
                    }
                }
            }
        } else {
            for (i, chunk) in data.chunks_exact(4).enumerate() {
                let word = chunk.try_into()?;
                let scalar = if little {
                    u32::from_le_bytes(word)
                } else {
                    u32::from_be_bytes(word)
                };
                match char::try_from(scalar) {
                    Ok(ch) => decoded.push(ch),
                    Err(_) if scalar <= 0x10ffff => {
                        return Err(
                            syntax_error(&decoded, decoded.len(), true, INCOMPATIBLE).into()
                        );
                    }
                    Err(_) => {
                        let start = bytes.len() - data.len() + i * 4;
                        return Err(failure(start, 4, "code point not in range(0x110000)").into());
                    }
                }
            }
        }
        Ok(Cow::Owned(decoded))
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

    // Python accepts lone UTF-16 escapes as string data. On a failed
    // decode only, quote those words into the scalar range. Quote the marker
    // itself in both spellings so a real name cannot alias a surrogate.
    const MARKER: char = '\u{e000}';

    fn escaped_word(input: &str) -> Option<u16> {
        let digits = input.strip_prefix(r"\u")?.get(..4)?;
        digits
            .bytes()
            .all(|b| b.is_ascii_hexdigit())
            .then(|| u16::from_str_radix(digits, 16).ok())
            .flatten()
    }

    fn quote_words(mut input: &str) -> Option<String> {
        use std::fmt::Write;
        let mut found = false;
        let mut out = String::with_capacity(input.len());
        while let Some(i) = input.find(['\\', MARKER]) {
            out.push_str(&input[..i]);
            input = &input[i..];
            if let Some(rest) = input.strip_prefix(MARKER) {
                out.push_str("\u{e000}e000");
                input = rest;
                continue;
            }
            if input.starts_with(r"\\") {
                out.push_str(r"\\");
                input = &input[2..];
                continue;
            }
            let Some(word) = escaped_word(input) else {
                out.push('\\');
                input = &input[1..];
                continue;
            };
            let high = matches!(word, 0xd800..=0xdbff);
            if high && matches!(escaped_word(&input[6..]), Some(0xdc00..=0xdfff)) {
                out.push_str(&input[..12]);
                input = &input[12..];
                continue;
            }
            if matches!(word, 0xd800..=0xe000) {
                found |= word != 0xe000;
                write!(out, "{MARKER}{word:04x}").expect("writing to a String");
            } else {
                out.push_str(&input[..6]);
            }
            input = &input[6..];
        }
        if !found {
            return None;
        }
        out.push_str(input);
        Some(out)
    }

    fn group_wire(group: &Value, quoted: bool) -> Result<String> {
        if !quoted {
            return wire_json(group);
        }
        // Restore escapes before expanding non-ASCII characters. A literal
        // backslash followed by 'u' in a module name stays double escaped.
        let encoded = serde_json::to_string(group)?.replace(MARKER, r"\u");
        Ok(crate::observer_io::ascii_json(&encoded))
    }

    fn display_path(name: &str, quoted: bool) -> String {
        if !quoted {
            return name.to_owned();
        }
        let mut parts = name.split(MARKER);
        let mut shown = parts.next().unwrap_or_default().to_owned();
        for part in parts {
            if let Some(rest) = part.strip_prefix("e000") {
                shown.push(MARKER);
                shown.push_str(rest);
            } else {
                shown.push_str(r"\u");
                shown.push_str(part);
            }
        }
        shown
    }

    fn check_required(
        value: &Value,
        keys: &[String],
        entries: &Map<String, Value>,
        state: &str,
        quoted: bool,
    ) -> Result<()> {
        const INVALID: &str = "ValueError: invalid required Actions shard inventory";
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
                    return Err(format!(
                        "ValueError: invalid member path: {}",
                        display_path(name, quoted)
                    )
                    .into());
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
                "ValueError: incomplete Actions shard index claims required output coverage"
            } else {
                "ValueError: complete Actions shard index lacks required outputs"
            }
            .into());
        }
        Ok(())
    }

    fn valid_digest(value: &Value) -> bool {
        value.as_str().is_some_and(crate::digest)
    }

    fn validate(
        record: &Value,
        order: &Order,
        binding: &Value,
        state: &str,
        quoted: bool,
    ) -> Result<()> {
        if record["state"] != state
            || !record.as_object().is_some_and(|fields| {
                fields.len() == FIELDS.len() && FIELDS.iter().all(|&key| fields.contains_key(key))
            })
        {
            return Err(INCOMPATIBLE.into());
        }
        if !matches_binding(&record["binding"], binding, state) {
            return Err("lean_actions_shards.IncompatibleShardBinding: incompatible Actions shard index binding".into());
        }
        if !owner_valid(&record["owner"]) {
            return Err("ValueError: invalid Actions shard owner".into());
        }
        let (Some(layout), Some(entries), Some(sources)) = (
            record["layout"].as_object(),
            record["entries"].as_object(),
            record["sources"].as_object(),
        ) else {
            return Err("ValueError: invalid Actions shard layout".into());
        };
        let mut used = BTreeSet::new();
        for key in &order.layout {
            let group = &layout[key.as_str()];
            let shards = group
                .as_array()
                .ok_or("ValueError: invalid Actions shard ID")?;
            // Reject malformed dimensions before serializing or hashing the group.
            let matches = (1..=8).contains(&shards.len())
                && shards
                    .iter()
                    .all(|s| s.as_array().is_some_and(|a| seed_shard(a.len())))
                && format!("{:x}", Sha256::digest(group_wire(group, quoted)?)) == *key;
            if !seed_group(matches, shards.len()) {
                return Err("ValueError: invalid Actions shard ID".into());
            }
            for module in shards.iter().filter_map(Value::as_array).flatten() {
                let name = module.as_str().unwrap_or_default();
                if name.is_empty() || !used.insert(name) {
                    return Err("ValueError: invalid or duplicate Actions shard module".into());
                }
            }
        }
        if entries.iter().any(|(key, value)| {
            !(layout.contains_key(key) || matches!(key.as_str(), "extras" | "report"))
                || !valid_digest(value)
        }) {
            return Err("ValueError: invalid Actions shard entry".into());
        }
        if !record["fingerprints"].as_object().is_some_and(|rows| {
            rows.len() == entries.len()
                && rows
                    .iter()
                    .all(|(k, v)| entries.contains_key(k) && valid_digest(v))
        }) {
            return Err("ValueError: invalid Actions shard fingerprint".into());
        }
        check_required(&record["required"], &order.required, entries, state, quoted)?;
        if sources.len() != used.len()
            || sources
                .iter()
                .any(|(k, v)| !used.contains(k.as_str()) || !valid_digest(v))
        {
            return Err("ValueError: invalid Actions source membership".into());
        }
        Ok(())
    }

    fn parse(input: &str) -> serde_json::Result<(Value, Order)> {
        let mut decoder = serde_json::Deserializer::from_str(input);
        let mut order = Order::default();
        let record = Reader::Root(&mut order).deserialize(&mut decoder)?;
        decoder.end()?;
        Ok((record, order))
    }

    #[derive(Debug)]
    pub(crate) struct Index {
        record: Value,
        quoted_layout: Option<Vec<String>>,
    }

    pub(crate) enum Plan {
        Values(Value),
        Wire(String),
    }

    impl Index {
        pub(crate) fn plan(mut self, scope: Option<BTreeSet<String>>) -> Result<Plan> {
            let entries = self.record["entries"].take();
            let layout = self.record["layout"].take();
            let Some(keys) = self.quoted_layout else {
                return Ok(Plan::Values(
                    serde_json::json!({"entries":entries,"layout":layout,"scope":scope}),
                ));
            };
            // The original consumer decoded the plan after scope discovery.
            // Layout order affects the byte column of its first invalid name.
            // Valid entry keys and digests are ASCII, so their order cannot
            // affect that offset. Required paths never cross this boundary.
            let mut wire = format!(r#"{{"entries":{},"layout":{{"#, entries);
            for (i, key) in keys.iter().enumerate() {
                if i != 0 {
                    wire.push(',');
                }
                wire.push_str(&serde_json::to_string(key)?);
                wire.push(':');
                wire.push_str(&group_wire(&layout[key], true)?);
            }
            wire.push_str(r#"},"scope":"#);
            wire.push_str(&wire_json(&serde_json::to_value(scope)?)?);
            wire.push('}');
            Ok(Plan::Wire(wire))
        }
    }

    fn index_from_bytes(bytes: &[u8], binding: &Value, state: &str) -> Result<Index> {
        if bytes.len() > LIMIT {
            return Err("ValueError: Actions shard index too large".into());
        }
        let input = text(bytes)?;
        let mut quoted = false;
        let (record, order) = parse(&input)
            .or_else(|error| {
                if error.is_data() {
                    return Err(error);
                }
                if let Some(escaped) = quote_words(&input) {
                    quoted = true;
                    return parse(&escaped);
                }
                Err(error)
            })
            .map_err(|error| {
                if error.is_data() {
                    DUPLICATE.to_owned()
                } else {
                    diagnostic(&input, error, INCOMPATIBLE)
                }
            })?;
        validate(&record, &order, binding, state, quoted)?;
        Ok(Index {
            record,
            quoted_layout: quoted.then_some(order.layout),
        })
    }

    #[cfg(test)]
    fn decode(bytes: &[u8], binding: &Value, state: &str) -> Result<Value> {
        Ok(index_from_bytes(bytes, binding, state)?.record)
    }

    pub(crate) fn read(path: &Path, binding: &Value, state: &str) -> Result<Index> {
        // Path.is_file() follows a link to a regular file and treats other kinds as missing.
        if !path.is_file() {
            return Err("ValueError: Actions shard index missing".into());
        }
        let mut data = Vec::new();
        File::open(path)
            .map_err(|e| file_error(path.as_os_str(), e))?
            .take(LIMIT as u64 + 1)
            .read_to_end(&mut data)
            .map_err(|e| file_error(path.as_os_str(), e))?;
        index_from_bytes(&data, binding, state)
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
                    "lean_actions_shards.IncompatibleShardBinding: incompatible Actions shard index binding"
                );
                bad["extra"] = Value::Null;
                assert_eq!(
                    check(&bad, &binding, state).unwrap_err().to_string(),
                    "ValueError: incompatible Actions shard index"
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
            reject(&record, "ValueError: invalid Actions shard layout");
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
                reject(&bad, "ValueError: invalid Actions shard owner");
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
                reject(&record, "ValueError: invalid Actions shard ID");
            }
            record["layout"] = json!({"wrong": [["x", "x"]]});
            reject(&record, "ValueError: invalid Actions shard ID");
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
                "ValueError: invalid or duplicate Actions shard module"
            );
        }

        #[test]
        fn partial_entries_and_error_priority() -> Result<()> {
            let mut record = index("resume");
            record["entries"] = json!({});
            record["fingerprints"] = json!({});
            check(&record, &record["binding"], "resume")?;
            record["sources"]["A"] = json!("A".repeat(64));
            reject(&record, "ValueError: invalid Actions source membership");
            record["required"] = json!({"report": ["lib/A"]});
            reject(
                &record,
                "ValueError: invalid required Actions shard inventory",
            );
            record["fingerprints"]["unknown"] = json!("a".repeat(64));
            reject(&record, "ValueError: invalid Actions shard fingerprint");
            record["entries"]["unknown"] = json!("a".repeat(64));
            reject(&record, "ValueError: invalid Actions shard entry");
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
                    "ValueError: complete Actions shard index lacks required outputs",
                );
            }
            record["state"] = json!("resume");
            reject(
                &record,
                "ValueError: incomplete Actions shard index claims required output coverage",
            );
            for paths in [
                json!([]),
                json!(["x", "x"]),
                json!([1, "../bad"]),
                Value::Null,
            ] {
                record["required"] = json!({"report": paths});
                reject(
                    &record,
                    "ValueError: invalid required Actions shard inventory",
                );
            }
            for path in ["", "/A", "a/../A", "a/./A", "a//A", "a/"] {
                record["required"] = json!({"report": ["x", "x", path]});
                reject(&record, &format!("ValueError: invalid member path: {path}"));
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
                "ValueError: invalid member path: ../bad"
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
            for input in [
                r#"{"k":1,"k":2}"#,
                r#"{"x":[{"a":1,"\u0061":2}]}"#,
                r#"{"k":1,"k":2}x"#,
            ] {
                assert_eq!(
                    decode(input.as_bytes(), binding, "resume")
                        .unwrap_err()
                        .to_string(),
                    "ValueError: duplicate Actions shard index field"
                );
            }
            for (input, diagnostic) in [
                ("", "Expecting value: line 1 column 1 (char 0)"),
                (
                    "{",
                    "Expecting property name enclosed in double quotes: line 1 column 2 (char 1)",
                ),
                (
                    r#"{"x":1,"k""#,
                    "Expecting ':' delimiter: line 1 column 11 (char 10)",
                ),
                (
                    r#"{"x":"bad"#,
                    "Unterminated string starting at: line 1 column 6 (char 5)",
                ),
                (
                    r#"{"k":1,"k":2, "e":}"#,
                    "Expecting value: line 1 column 19 (char 18)",
                ),
                (
                    r#"{"k":1,"k":2,}"#,
                    "Illegal trailing comma before end of object: line 1 column 13 (char 12)",
                ),
                (r#"{"Ω":}"#, "Expecting value: line 1 column 6 (char 5)"),
                (
                    r#"{"a":"\q"}"#,
                    r"Invalid \escape: line 1 column 7 (char 6)",
                ),
                (
                    r#"{"a":"\uGG32"}"#,
                    r"Invalid \uXXXX escape: line 1 column 8 (char 7)",
                ),
                (r#"{"a":nul}"#, "Expecting value: line 1 column 6 (char 5)"),
                (
                    "{\n \"a\":1\n \n @}",
                    "Expecting ',' delimiter: line 4 column 2 (char 12)",
                ),
                ("[] xxx", "Extra data: line 1 column 4 (char 3)"),
            ] {
                assert_eq!(
                    decode(input.as_bytes(), binding, "resume")
                        .unwrap_err()
                        .to_string(),
                    format!("json.decoder.JSONDecodeError: {diagnostic}"),
                    "{input:?}"
                );
            }
            assert_eq!(check(&record, binding, "resume")?, record);
            Ok(())
        }

        #[test]
        fn lone_escapes_defer_to_the_consumer_after_index_checks() -> Result<()> {
            let mut record = index("complete");
            let binding = record["binding"].clone();
            let key = record["layout"]
                .as_object()
                .unwrap()
                .keys()
                .next()
                .unwrap()
                .clone();
            record["required"][&key] = json!(["lib/NAME.olean"]);
            let raw = record.to_string().replace("NAME", r"\ud800");
            decode(raw.as_bytes(), &binding, "complete")?;
            let bad_path = raw.replace("lib/", "lib/../");
            assert_eq!(
                decode(bad_path.as_bytes(), &binding, "complete")
                    .unwrap_err()
                    .to_string(),
                r"ValueError: invalid member path: lib/../\ud800.olean"
            );
            let malformed = raw.replace(r"\ud800", r"\ud800\uZ000");
            assert!(
                decode(malformed.as_bytes(), &binding, "complete")
                    .unwrap_err()
                    .to_string()
                    .contains(r"Invalid \uXXXX escape")
            );
            for escape in [r"\ud800", r"\uDCFE"] {
                let encoded = record
                    .to_string()
                    .replace(r#""A""#, &format!(r#""A{escape}""#));
                assert_eq!(
                    decode(encoded.as_bytes(), &binding, "complete")
                        .unwrap_err()
                        .to_string(),
                    "ValueError: invalid Actions shard ID"
                );
                let compact = format!(
                    r#"[["A{}","\u03a9","\ud83d\ude00","\u007f"]]"#,
                    escape.to_ascii_lowercase()
                );
                let digest = format!("{:x}", Sha256::digest(compact));
                let fixed = encoded.replace(&key, &digest);
                decode(fixed.as_bytes(), &binding, "complete")?;
                let wrong = fixed.replace(&format!(r#""A{escape}":"#), r#""A":"#);
                assert_eq!(
                    decode(wrong.as_bytes(), &binding, "complete")
                        .unwrap_err()
                        .to_string(),
                    "ValueError: invalid Actions source membership"
                );
            }
            Ok(())
        }

        #[test]
        fn plan_wire_keeps_literal_markers_backslashes_and_layout_order() -> Result<()> {
            // Compact ASCII groups and consumer columns from the issued restore plan.
            let plain = r#"[["A","\u03a9","\ud83d\ude00","\u007f"]]"#;
            let first = format!(r#""{:x}":{plain}"#, Sha256::digest(plain));
            for (escape, group, reason, columns) in [
                (
                    r"\ud800",
                    r#"[["\ue000d800","\\ud800","\ue000\\\ud800","\ud800"]]"#,
                    "unexpected end of hex escape",
                    [551, 659],
                ),
                (
                    r"\udcfe",
                    r#"[["\ue000d800","\\ud800","\ue000\\\udcfe","\udcfe"]]"#,
                    "lone leading surrogate in hex escape",
                    [550, 658],
                ),
            ] {
                let mut record = index("complete");
                let key = format!("{:x}", Sha256::digest(group));
                record["entries"][&key] = json!("2".repeat(64));
                record["fingerprints"][&key] = json!("3".repeat(64));
                for name in ["\u{e000}d800", r"\ud800", "\u{e000}\\LONE", "LONE"] {
                    record["sources"][name] = json!("1".repeat(64));
                }
                record["layout"] = json!({});
                let template = record
                    .to_string()
                    .replace("LONE", escape)
                    .replace('\u{e000}', r"\uE000");
                let mixed = format!(r#""{key}":{group}"#);
                for (pairs, column) in [
                    (format!("{mixed},{first}"), columns[0]),
                    (format!("{first},{mixed}"), columns[1]),
                ] {
                    let layout = format!(r#""layout":{{{pairs}}}"#);
                    // The layout contains real U+E000, the source keys use its escape.
                    let raw =
                        template.replace(r#""layout":{}"#, &layout.replace(r"\ue000", "\u{e000}"));
                    let parsed = index_from_bytes(raw.as_bytes(), &record["binding"], "complete")?;
                    let Plan::Wire(wire) = parsed.plan(None)? else {
                        panic!("a lone escape must reach the plan consumer");
                    };
                    assert_eq!(
                        wire,
                        format!(
                            r#"{{"entries":{},{layout},"scope":null}}"#,
                            record["entries"]
                        )
                    );
                    assert_eq!(
                        serde_json::from_slice::<Value>(wire.as_bytes())
                            .unwrap_err()
                            .to_string(),
                        format!("{reason} at line 1 column {column}")
                    );
                }
            }
            Ok(())
        }

        #[test]
        fn unpaired_code_units_keep_string_and_json_errors_separate() {
            for input in [
                b"\xff\xfe\"\x00\x00\xd8\"\x00".as_slice(),
                br#""\ud800""#,
                br#"{"owner":"\ud800"}"#,
            ] {
                assert_eq!(
                    decode(input, &Value::Null, "complete")
                        .unwrap_err()
                        .to_string(),
                    "ValueError: incompatible Actions shard index"
                );
            }
            for input in [
                b"\xff\xfe\x00\xd8".as_slice(),
                b"\xfe\xff\xd8\x00",
                b"\x00\x00\xfe\xff\x00\x00\xd8\x00",
                b"\xed\xa0\x80",
            ] {
                assert_eq!(
                    decode(input, &Value::Null, "complete")
                        .unwrap_err()
                        .to_string(),
                    "json.decoder.JSONDecodeError: Expecting value: line 1 column 1 (char 0)"
                );
            }
            assert_eq!(
                decode(b"\xff\xfe{\x00\x00\xd8}\x00", &Value::Null, "complete")
                    .unwrap_err()
                    .to_string(),
                "json.decoder.JSONDecodeError: Expecting property name enclosed in double quotes: line 1 column 2 (char 1)"
            );
        }

        #[test]
        fn index_encoding_errors_precede_json_syntax() {
            for (input, reason) in [
                (
                    b"\xff".as_slice(),
                    "'utf-8' codec can't decode byte 0xff in position 0: invalid start byte",
                ),
                (
                    b"\xf0\x90",
                    "'utf-8' codec can't decode bytes in position 0-1: unexpected end of data",
                ),
                (
                    b"\xc2\xa3\xe1\x80\xfe",
                    "'utf-8' codec can't decode bytes in position 2-3: invalid continuation byte",
                ),
                (
                    b"\xff\xfe{",
                    "'utf-16-le' codec can't decode byte 0x7b in position 2: truncated data",
                ),
                (
                    b"\x00\x00\x00{\x00",
                    "'utf-32-be' codec can't decode byte 0x00 in position 4: truncated data\ndecoding with 'utf-32-be' codec failed",
                ),
            ] {
                assert_eq!(
                    decode(input, &Value::Null, "complete")
                        .unwrap_err()
                        .to_string(),
                    format!("UnicodeDecodeError: {reason}")
                );
            }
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
                    "ValueError: Actions shard index missing"
                );
            }
            let mut bytes = serde_json::to_vec(&record)?;
            bytes.resize(LIMIT, b' ');
            fs::write(&file, bytes)?;
            assert_eq!(read(&link, binding, "complete")?.record, record);
            File::options()
                .write(true)
                .open(&file)?
                .set_len(LIMIT as u64 + 1)?;
            assert_eq!(
                read(&link, binding, "complete").unwrap_err().to_string(),
                "ValueError: Actions shard index too large"
            );
            fs::write(&file, serde_json::to_vec(&record)?)?;
            assert_eq!(read(&link, binding, "complete")?.record, record);
            fs::remove_dir_all(dir)?;
            Ok(())
        }
    }
}
