//! Single-module Inspector report and production origin. The archive reader
//! verifies the declaration materials separately before exposing the binding.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (key.len() == 64 && forall|i: int| 0 <= i < key.len() ==>
        (48 <= #[trigger] key@[i] <= 57 || 97 <= key@[i] <= 102)),
))]
pub fn report_digest(key: &[u8]) -> bool {
    if key.len() != 64 {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= key.len(),
            forall|j: int| 0 <= j < i ==> (48 <= #[trigger] key@[j] <= 57 || 97 <= key@[j] <= 102),
        decreases key.len() - i,
    ))]
    while i < key.len() {
        let c = key[i];
        if !(48 <= c && c <= 57 || 97 <= c && c <= 102) {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> modules == 1 && schema && canonical,
))]
fn single_report(modules: usize, schema: bool, canonical: bool) -> bool {
    modules == 1 && schema && canonical
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> module && report && producer.len() == 64 && inspector.len() == 64
        && (forall|i: int| 0 <= i < producer.len() ==>
            (48 <= #[trigger] producer@[i] <= 57 || 97 <= producer@[i] <= 102))
        && (forall|i: int| 0 <= i < inspector.len() ==>
            (48 <= #[trigger] inspector@[i] <= 57 || 97 <= inspector@[i] <= 102)),
))]
fn bound_origin(module: bool, report: bool, producer: &[u8], inspector: &[u8]) -> bool {
    module && report && report_digest(producer) && report_digest(inspector)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use runtime::{validate_origin, validated_row};

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::{bound_origin, single_report};
    use serde::de::{Error, MapAccess, SeqAccess, Visitor};
    use serde::{Deserialize, Deserializer, Serialize};
    use serde_json::Value;

    use serde_json::ser::Formatter;
    use sha2::{Digest, Sha256};
    use std::collections::BTreeSet;
    use std::io::{self, Write};

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    const SCHEMA: &str = "stratalint-raw-lean-report-v4";
    const PROJECTION: &str = "stratalint-judge-input-projection-v1";

    // Python's canonical_json escapes supplementary scalars as uppercase UTF-16 pairs.
    struct Canonical;

    impl Formatter for Canonical {
        fn write_string_fragment<W: ?Sized + Write>(
            &mut self,
            w: &mut W,
            s: &str,
        ) -> io::Result<()> {
            let mut start = 0;
            for (offset, ch) in s.char_indices() {
                if ch.len_utf16() == 2 {
                    w.write_all(&s.as_bytes()[start..offset])?;
                    for unit in ch.encode_utf16(&mut [0; 2]) {
                        write!(w, "\\u{unit:04X}")?;
                    }
                    start = offset + ch.len_utf8();
                }
            }
            w.write_all(&s.as_bytes()[start..])
        }

        // Only the opaque template lists can contain floating-point values.
        fn write_f64<W: ?Sized + Write>(&mut self, w: &mut W, number: f64) -> io::Result<()> {
            let text = format!("{number:?}");
            if let Some((mantissa, exp)) = text.split_once('e') {
                let power = exp.parse::<i32>().map_err(io::Error::other)?;
                write!(w, "{mantissa}e{power:+03}")
            } else {
                w.write_all(text.as_bytes())
            }
        }
    }

    // The original bytes are already valid JSON. For opaque template numbers,
    // recover the exact token at the canonical offset instead of rounding it
    // through serde_json's default float parser before comparing the report.
    fn encode(value: &mut Value, raw: &[u8], out: &mut Vec<u8>) -> Result<()> {
        match value {
            Value::Array(items) => {
                out.push(b'[');
                for (i, item) in items.iter_mut().enumerate() {
                    if i != 0 {
                        out.extend_from_slice(b", ");
                    }
                    encode(item, raw, out)?;
                }
                out.push(b']');
            }
            Value::Object(fields) => {
                out.push(b'{');
                for (i, (key, item)) in fields.iter_mut().enumerate() {
                    if i != 0 {
                        out.extend_from_slice(b", ");
                    }
                    key.serialize(&mut serde_json::Serializer::with_formatter(
                        &mut *out, Canonical,
                    ))?;
                    out.extend_from_slice(b": ");
                    encode(item, raw, out)?;
                }
                out.push(b'}');
            }
            Value::Number(n) if !raw.is_empty() => {
                let tail = raw.get(out.len()..).ok_or("noncanonical report number")?;
                let len = tail
                    .iter()
                    .take_while(|c| matches!(**c, b'0'..=b'9' | b'-' | b'+' | b'e' | b'E' | b'.'))
                    .count();
                let text = std::str::from_utf8(&tail[..len])?;
                if !text.contains(['e', 'E', '.']) {
                    if text == "-0" || text.is_empty() {
                        return Err("noncanonical report number".into());
                    }
                    out.extend_from_slice(text.as_bytes());
                } else {
                    let number = text.parse::<f64>()?;
                    *n = serde_json::Number::from_f64(number).ok_or("nonfinite report number")?;
                    Canonical.write_f64(out, number)?;
                }
            }
            Value::Number(n) if n.is_f64() => {
                Canonical.write_f64(out, n.as_f64().ok_or("nonfinite report number")?)?;
            }
            _ => value.serialize(&mut serde_json::Serializer::with_formatter(
                &mut *out, Canonical,
            ))?,
        }
        Ok(())
    }

    fn canonical_bytes(report: &mut Value, raw: &[u8]) -> Result<Vec<u8>> {
        let mut output = Vec::new();
        report.sort_all_objects();
        encode(report, raw, &mut output)?;
        output.push(b'\n');
        Ok(output)
    }

    // A report's byte comparison also rejects duplicate keys. The origin
    // allows other JSON spellings, so detect duplicates on decoded keys there.
    // Its complete grammar contains only objects, arrays and strings.
    struct Origin(Value);

    impl<'de> Deserialize<'de> for Origin {
        fn deserialize<D: Deserializer<'de>>(de: D) -> std::result::Result<Self, D::Error> {
            de.deserialize_any(OriginVisitor)
        }
    }

    struct OriginVisitor;
    impl<'de> Visitor<'de> for OriginVisitor {
        type Value = Origin;
        fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str("an origin object, array or string")
        }
        fn visit_str<E>(self, s: &str) -> std::result::Result<Origin, E> {
            Ok(Origin(s.into()))
        }
        fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> std::result::Result<Origin, A::Error> {
            let mut array = Vec::new();
            while let Some(Origin(v)) = seq.next_element()? {
                array.push(v);
            }
            Ok(Origin(Value::Array(array)))
        }
        fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> std::result::Result<Origin, A::Error> {
            let mut obj = serde_json::Map::new();
            while let Some((key, Origin(v))) = map.next_entry()? {
                if obj.insert(key, v).is_some() {
                    return Err(A::Error::custom("duplicate origin key"));
                }
            }
            Ok(Origin(Value::Object(obj)))
        }
    }

    // json.loads(bytes) detects UTF-16/32 before parsing the provenance.
    fn origin_json(bytes: &[u8]) -> Result<Value> {
        let (width, little, skip) = match bytes {
            [0, 0, 0xfe, 0xff, ..] => (4, false, 4),
            [0xff, 0xfe, 0, 0, ..] => (4, true, 4),
            [0xfe, 0xff, ..] => (2, false, 2),
            [0xff, 0xfe, ..] => (2, true, 2),
            [0, 0, 0, _, ..] => (4, false, 0),
            [_, 0, 0, 0, ..] => (4, true, 0),
            [0, _, ..] => (2, false, 0),
            [_, 0, ..] => (2, true, 0),
            _ => {
                return Ok(serde_json::from_slice::<Origin>(
                    bytes.strip_prefix(b"\xef\xbb\xbf").unwrap_or(bytes),
                )?
                .0);
            }
        };
        let bytes = &bytes[skip..];
        if !bytes.len().is_multiple_of(width) {
            return Err("truncated origin encoding".into());
        }
        let mut text = String::new();
        if width == 2 {
            let units = bytes.chunks_exact(2).map(|p| {
                let pair = [p[0], p[1]];
                if little {
                    u16::from_le_bytes(pair)
                } else {
                    u16::from_be_bytes(pair)
                }
            });
            for ch in char::decode_utf16(units) {
                text.push(ch?);
            }
        } else {
            for p in bytes.chunks_exact(4) {
                let word = p.try_into()?;
                let scalar = if little {
                    u32::from_le_bytes(word)
                } else {
                    u32::from_be_bytes(word)
                };
                text.push(char::from_u32(scalar).ok_or("invalid UTF-32 origin")?);
            }
        }
        Ok(serde_json::from_str::<Origin>(&text)?.0)
    }

    fn exact(value: &Value, keys: &[&str]) -> bool {
        value
            .as_object()
            .is_some_and(|obj| obj.len() == keys.len() && keys.iter().all(|k| obj.contains_key(*k)))
    }

    fn nonempty(v: &Value) -> bool {
        v.as_str().is_some_and(|s| !s.is_empty())
    }

    fn digest(v: &Value) -> bool {
        v.as_str()
            .and_then(|s| s.strip_prefix("sha256:"))
            .is_some_and(|s| super::report_digest(s.as_bytes()))
    }

    fn sorted_strings(v: &Value) -> bool {
        v.as_array().is_some_and(|items| {
            items.iter().all(Value::is_string)
                && items.windows(2).all(|p| p[0].as_str() < p[1].as_str())
        })
    }

    fn templates(v: &Value) -> bool {
        exact(v, &["schema_version", "inventory", "registered", "records"])
            && v["schema_version"].as_u64() == Some(1)
            && ["inventory", "registered", "records"]
                .iter()
                .all(|k| v[*k].is_array())
    }

    fn utility(v: &Value) -> bool {
        exact(
            v,
            &[
                "claim_gid",
                "claim_source_path",
                "claim_source_sha256",
                "result_gid",
                "is_closed_negation",
            ],
        ) && nonempty(&v["claim_gid"])
            && nonempty(&v["claim_source_path"])
            && digest(&v["claim_source_sha256"])
            && nonempty(&v["result_gid"])
            && v["is_closed_negation"].is_boolean()
    }

    fn declaration(v: &Value) -> bool {
        exact(
            v,
            &[
                "axioms",
                "include_in_statement",
                "kind",
                "name",
                "name_key",
                "statement_id",
                "type_sha256",
            ],
        ) && nonempty(&v["name"])
            && nonempty(&v["name_key"])
            && matches!(
                v["kind"].as_str(),
                Some(
                    "axiom"
                        | "def"
                        | "theorem"
                        | "opaque"
                        | "quotient"
                        | "constructor"
                        | "recursor"
                        | "inductive"
                )
            )
            && v["include_in_statement"].is_boolean()
            && sorted_strings(&v["axioms"])
            && digest(&v["statement_id"])
            && digest(&v["type_sha256"])
    }

    fn module(row: &Value) -> bool {
        let optional = [
            "information_registration_errors",
            "information_templates",
            "utility_refutation",
        ];
        let extras = optional.iter().filter(|k| row.get(**k).is_some()).count();
        row.as_object().is_some_and(|obj| obj.len() == 5 + extras)
            && nonempty(&row["module"])
            && nonempty(&row["source_path"])
            && digest(&row["source_sha256"])
            && sorted_strings(&row["imports"])
            && row
                .get("information_registration_errors")
                .is_none_or(sorted_strings)
            && row.get("information_templates").is_none_or(templates)
            && row.get("utility_refutation").is_none_or(utility)
            && row["declarations"].as_array().is_some_and(|items| {
                items.iter().all(declaration)
                    && items
                        .windows(2)
                        .all(|p| p[0]["name_key"].as_str() < p[1]["name_key"].as_str())
            })
    }

    pub(crate) fn projection(v: &Value, name: &Value) -> bool {
        let mut seen = BTreeSet::new();
        exact(v, &["schema", "module", "inputs"])
            && v["schema"] == PROJECTION
            && &v["module"] == name
            && v["inputs"].as_array().is_some_and(|inputs| {
                inputs.iter().all(|item| {
                    exact(item, &["type", "owner", "name"])
                        && &item["owner"] == name
                        && matches!(
                            item["type"]
                                .as_str()
                                .and_then(|t| t.strip_prefix("LeanInformationAudit.Contract.")),
                            Some("Registration" | "TemplateEnrollment" | "RootCatalog" | "Seal")
                        )
                        && item["name"]
                            .as_str()
                            .is_some_and(|s| !s.is_empty() && seen.insert(s))
                })
            })
    }

    fn check_origin(origin: &Value, name: &Value, raw: &[u8]) -> bool {
        exact(
            origin,
            &[
                "module",
                "report_sha256",
                "input_projection",
                "producer_sources_sha256",
                "inspector_executable_sha256",
            ],
        ) && projection(&origin["input_projection"], name)
            && bound_origin(
                &origin["module"] == name,
                origin["report_sha256"] == format!("{:x}", Sha256::digest(raw)),
                origin["producer_sources_sha256"]
                    .as_str()
                    .unwrap_or_default()
                    .as_bytes(),
                origin["inspector_executable_sha256"]
                    .as_str()
                    .unwrap_or_default()
                    .as_bytes(),
            )
    }

    pub(crate) fn validated_row(raw: &[u8]) -> Result<Value> {
        let mut report: Value = serde_json::from_slice(raw)?;
        if !exact(&report, &["modules", "schema"]) {
            return Err("invalid raw report schema".into());
        }
        let count = report["modules"]
            .as_array()
            .ok_or("invalid module list")?
            .len();
        if !single_report(
            count,
            report["schema"] == SCHEMA,
            canonical_bytes(&mut report, raw)? == raw,
        ) {
            return Err(if count != 1 {
                "native module binding mismatch"
            } else {
                "expected one canonical report module"
            }
            .into());
        }
        let row = report["modules"][0].take();
        if !module(&row) {
            if row["declarations"]
                .as_array()
                .is_some_and(|items| items.iter().any(|item| !declaration(item)))
            {
                return Err("invalid or duplicate declaration".into());
            }
            return Err("invalid report module".into());
        }
        Ok(row)
    }

    pub(crate) fn validate_origin(raw: &[u8], origin: &[u8], row: &Value) -> Result<()> {
        if !check_origin(&origin_json(origin)?, &row["module"], raw) {
            return Err("invalid or incompatible module production origin".into());
        }
        Ok(())
    }

    #[cfg(test)]
    fn validate(raw: &[u8], origin: &[u8]) -> Result<Value> {
        let row = validated_row(raw)?;
        validate_origin(raw, origin, &row)?;
        Ok(row)
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use serde_json::json;

        fn canonical(value: &Value) -> Result<Vec<u8>> {
            canonical_bytes(&mut value.clone(), &[])
        }

        fn row() -> Value {
            let sha = format!("sha256:{}", "a".repeat(64));
            json!({
                "module":"A", "source_path":"A.lean", "source_sha256":sha,
                "imports":["", "B"], "information_registration_errors":[],
                "declarations":[{
                    "name":"x", "name_key":"A.x", "kind":"theorem",
                    "include_in_statement":false, "axioms":["a", "b"],
                    "statement_id":sha, "type_sha256":sha
                }]
            })
        }

        fn raw(row: &Value) -> Vec<u8> {
            canonical(&json!({"modules":[row], "schema":SCHEMA})).unwrap()
        }

        fn origin(raw: &[u8]) -> Value {
            json!({
                "module":"A", "report_sha256":format!("{:x}", Sha256::digest(raw)),
                "producer_sources_sha256":"0".repeat(64), "inspector_executable_sha256":"f".repeat(64),
                "input_projection":{"schema":PROJECTION, "module":"A", "inputs":[
                    {"type":"LeanInformationAudit.Contract.Seal","owner":"A","name":"z"},
                    {"type":"LeanInformationAudit.Contract.Registration","owner":"A","name":"a"}
                ]}
            })
        }

        fn check(raw: &[u8]) -> Result<Value> {
            validate(raw, &serde_json::to_vec(&origin(raw))?)
        }

        #[test]
        fn report_has_one_row_and_exact_canonical_bytes() {
            let row = row();
            let bytes = raw(&row);
            assert_eq!(check(&bytes).unwrap(), row);
            assert!(check(&bytes[..bytes.len() - 1]).is_err());
            let text = String::from_utf8(bytes).unwrap();
            for edited in [
                text.replace(": ", ":"),
                text.replace("\"module\":", "\"module\": \"A\", \"module\":"),
                text.replace("\"kind\":", "\"k\\u0069nd\": \"theorem\", \"kind\":"),
                text.replace(SCHEMA, "other"),
                text.replace("\"modules\":", "\"extra\": [], \"modules\":"),
            ] {
                assert!(check(edited.as_bytes()).is_err());
            }
            for modules in [json!([]), json!([row, row])] {
                assert!(
                    check(&canonical(&json!({"modules":modules,"schema":SCHEMA})).unwrap())
                        .is_err()
                );
            }
        }

        #[test]
        fn canonical_encoding_follows_inspector_strings_and_numbers() {
            let value = json!({"z":"\u{a0}\u{e000}\u{1f}\u{1f600}", "a":[1e-5, 1e16, 0.0]});
            let expected =
                "{\"a\": [1e-05, 1e+16, 0.0], \"z\": \"\u{a0}\u{e000}\\u001f\\uD83D\\uDE00\"}\n";
            assert_eq!(canonical(&value).unwrap(), expected.as_bytes());
        }

        #[test]
        fn template_numbers_are_compared_before_lossy_conversion() {
            let mut sample = row();
            sample["information_templates"] =
                json!({"schema_version":1,"records":[42],"inventory":[],"registered":[]});
            let text = String::from_utf8(raw(&sample)).unwrap();
            for (token, valid) in [
                ("1.234567890123456e-17", true),
                ("1234567890123456789012345678", true),
                ("1e0", false),
                ("-0", false),
                ("1.00", false),
            ] {
                let bytes = text.replace("[42]", &format!("[{token}]"));
                assert_eq!(check(bytes.as_bytes()).is_ok(), valid, "{token}");
            }
        }

        #[test]
        fn optional_evidence_uses_shape_and_strict_types() {
            let mut r = row();
            r["declarations"] = json!([]);
            r["information_templates"] =
                json!({"schema_version":1,"records":[42],"inventory":[null],"registered":[]});
            r["utility_refutation"] = json!({
                "claim_gid":"c", "claim_source_path":"Claim.lean", "claim_source_sha256":r["source_sha256"],
                "result_gid":"r","is_closed_negation":false
            });
            assert_eq!(check(&raw(&r)).unwrap(), r);
            for (field, key, value) in [
                ("information_templates", "schema_version", json!(true)),
                ("information_templates", "schema_version", json!(1.0)),
                ("information_templates", "records", Value::Null),
                ("utility_refutation", "claim_gid", json!("")),
                (
                    "utility_refutation",
                    "claim_source_sha256",
                    json!("a".repeat(64)),
                ),
                ("utility_refutation", "is_closed_negation", json!(0)),
            ] {
                let mut bad = r.clone();
                bad[field][key] = value;
                assert!(check(&raw(&bad)).is_err());
            }
        }

        #[test]
        fn rejects_unknown_fields_and_invalid_order_or_types() {
            for (key, value) in [
                ("module", json!("")),
                ("source_path", Value::Null),
                ("source_sha256", json!(format!("sha256:{}", "A".repeat(64)))),
                ("imports", json!(["z", "a"])),
                ("information_registration_errors", json!(["x", "x"])),
                ("extra", json!(false)),
            ] {
                let mut r = row();
                r[key] = value;
                assert!(check(&raw(&r)).is_err());
            }
            for (key, value) in [
                ("name", json!("")),
                ("name_key", json!("")),
                ("kind", json!("other")),
                ("axioms", json!(["b", "a"])),
                ("include_in_statement", json!(1)),
                ("statement_id", json!("bad")),
                ("type_sha256", Value::Null),
                ("extra", json!(0)),
            ] {
                let mut r = row();
                r["declarations"][0][key] = value;
                assert!(check(&raw(&r)).is_err());
            }
            let mut r = row();
            let decl = &r["declarations"][0];
            r["declarations"] = json!([decl, decl]);
            for (key, valid) in [("A.x", false), ("A.a", false), ("A.y", true)] {
                r["declarations"][1]["name_key"] = json!(key);
                assert_eq!(check(&raw(&r)).is_ok(), valid);
            }
        }

        #[test]
        fn origin_allows_different_encodings_but_no_duplicate_decoded_keys() {
            let raw = raw(&row());
            let pretty = serde_json::to_string_pretty(&origin(&raw)).unwrap();
            for encoded in [
                [b"\xef\xbb\xbf".as_slice(), pretty.as_bytes()].concat(),
                pretty.encode_utf16().flat_map(u16::to_le_bytes).collect(),
                pretty.encode_utf16().flat_map(u16::to_be_bytes).collect(),
                pretty
                    .chars()
                    .flat_map(|c| (c as u32).to_le_bytes())
                    .collect(),
                pretty
                    .chars()
                    .flat_map(|c| (c as u32).to_be_bytes())
                    .collect(),
            ] {
                assert_eq!(validate(&raw, &encoded).unwrap(), row());
            }
            let duplicate = pretty.replacen("\"owner\":", "\"ow\\u006eer\": \"A\", \"owner\":", 1);
            assert!(validate(&raw, duplicate.as_bytes()).is_err());
        }

        #[test]
        fn origin_binds_report_and_projection_without_reordering_inputs() {
            let raw = raw(&row());
            for (pointer, value) in [
                ("/module", "B"),
                ("/report_sha256", &"0".repeat(64)),
                ("/producer_sources_sha256", &"A".repeat(64)),
                ("/inspector_executable_sha256", "short"),
                ("/input_projection/module", "B"),
                ("/input_projection/schema", "other"),
                ("/input_projection/inputs/0/name", "a"),
                ("/input_projection/inputs/0/owner", "B"),
                ("/input_projection/inputs/0/type", "Seal"),
            ] {
                let mut bad = origin(&raw);
                *bad.pointer_mut(pointer).unwrap() = json!(value);
                assert!(
                    validate(&raw, &serde_json::to_vec(&bad).unwrap()).is_err(),
                    "{pointer}"
                );
            }
        }
    }
}
