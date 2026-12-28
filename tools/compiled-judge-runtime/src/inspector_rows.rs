//! Single-module Inspector report and production origin. The archive reader
//! verifies the declaration materials separately before exposing the binding.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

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
    module
        && report
        && crate::policy::report_digest(producer)
        && crate::policy::report_digest(inspector)
}

pub(crate) enum OriginError {
    Fields,
    ProjectionFields,
    Projection,
    EntryFields,
    Entry,
    Binding,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == if !origin { Err(OriginError::Fields) }
        else if !fields { Err(OriginError::ProjectionFields) }
        else if schema && module && inputs is Some { Ok(inputs->Some_0) }
        else { Err(OriginError::Projection) },
))]
fn projection_header<T>(
    origin: bool,
    fields: bool,
    schema: bool,
    module: bool,
    inputs: Option<T>,
) -> Result<T, OriginError> {
    if !origin {
        Err(OriginError::Fields)
    } else if !fields {
        Err(OriginError::ProjectionFields)
    } else {
        match inputs {
            Some(rows) if schema && module => Ok(rows),
            _ => Err(OriginError::Projection),
        }
    }
}

struct Input {
    fields: bool,
    registration: bool,
    enrollment: bool,
    catalog: bool,
    seal: bool,
    owner: bool,
    name_len: usize,
    fresh: bool,
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn valid(item: Input) -> bool {
        item.fields && (item.registration || item.enrollment || item.catalog || item.seal)
            && item.owner && item.name_len > 0 && item.fresh
    }

    spec fn accepted<S, F: Fn(usize, S) -> (S, Input)>(
        start: S, read: F, end: usize, seen: S,
    ) -> bool
        decreases end,
    {
        if end == 0 {
            start == seen
        } else {
            let i = (end - 1) as usize;
            exists|prev: S, item: Input|
                accepted(start, read, i, prev)
                && #[trigger] read.ensures((i, prev), (seen, item))
                && valid(item)
        }
    }
}

// Decode one entry at a time. The reader carries the name set forward and
// supplies JSON field comparisons and the outcome of inserting the name.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires forall|i: usize, s: S| i < count ==> #[trigger] read.requires((i, s)),
    ensures match result {
        Ok(()) => exists|last: S| #[trigger] accepted(seen, read, count, last),
        Err(error) => exists|i: usize, prev: S, next: S, item: Input|
            i < count && accepted(seen, read, i, prev)
            && #[trigger] read.ensures((i, prev), (next, item))
            && !valid(item)
            && error == if item.fields { OriginError::Entry } else { OriginError::EntryFields },
    },
))]
fn projection_entries<S, F: Fn(usize, S) -> (S, Input)>(
    count: usize,
    seen: S,
    read: F,
) -> Result<(), OriginError> {
    let mut state = seen;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= count, accepted(seen, read, i, state),
            forall|j: usize, s: S| j < count ==> #[trigger] read.requires((j, s)),
        decreases count - i,
    ))]
    while i < count {
        let (next, item) = read(i, state);
        if !item.fields {
            return Err(OriginError::EntryFields);
        }
        if !(item.registration || item.enrollment || item.catalog || item.seal)
            || !item.owner
            || item.name_len == 0
            || !item.fresh
        {
            return Err(OriginError::Entry);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let end = (i + 1) as usize;
            assert((end - 1) as usize == i);
            assert(exists|prev: S, row: Input|
                accepted(seen, read, (end - 1) as usize, prev)
                && #[trigger] read.ensures(((end - 1) as usize, prev), (next, row))
                && valid(row));
        }
        state = next;
        i += 1;
    }
    Ok(())
}

struct Declaration {
    fields: bool,
    name: bool,
    key: bool,
    increasing: bool,
    kind: bool,
    include: bool,
    statement: bool,
    material: bool,
    axioms: bool,
}

enum DeclarationError {
    Fields,
    Invalid,
    Axioms,
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn fault(d: Declaration) -> Option<DeclarationError> {
        if !d.fields {
            Some(DeclarationError::Fields)
        } else if !(d.name && d.key && d.increasing && d.kind && d.include
                    && d.statement && d.material) {
            Some(DeclarationError::Invalid)
        } else if !d.axioms {
            Some(DeclarationError::Axioms)
        } else {
            None
        }
    }

    spec fn passed<F: Fn(usize) -> Declaration>(read: F, i: usize) -> bool {
        exists|d: Declaration| #[trigger] read.ensures((i,), d) && fault(d) is None
    }

    spec fn prefix<F: Fn(usize) -> Declaration>(read: F, end: usize) -> bool {
        forall|i: usize| i < end ==> #[trigger] passed(read, i)
    }
}

// The reader compares the current key with the preceding key in the same row.
// On failure the entire earlier prefix has passed, including its axiom lists.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires forall|i: usize| i < count ==> #[trigger] read.requires((i,)),
    ensures match result {
        Ok(()) => prefix(read, count),
        Err(error) => exists|i: usize, d: Declaration|
            i < count && prefix(read, i) && #[trigger] read.ensures((i,), d)
            && fault(d) == Some(error),
    },
))]
fn declarations<F: Fn(usize) -> Declaration>(
    count: usize,
    read: F,
) -> Result<(), DeclarationError> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= count, prefix(read, i),
            forall|j: usize| j < count ==> #[trigger] read.requires((j,)),
        decreases count - i,
    ))]
    while i < count {
        let d = read(i);
        if !d.fields {
            return Err(DeclarationError::Fields);
        }
        if !d.name
            || !d.key
            || !d.increasing
            || !d.kind
            || !d.include
            || !d.statement
            || !d.material
        {
            return Err(DeclarationError::Invalid);
        }
        if !d.axioms {
            return Err(DeclarationError::Axioms);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(passed(read, i));
        }
        i += 1;
    }
    Ok(())
}

// The obligation distinguishes an absent key from a present non-string.
// Keep the two byte slices until the first differing field has been found.
#[derive(Clone, Copy)]
enum UtilityField<'a> {
    Missing,
    Invalid,
    Text(&'a [u8], &'a [u8]),
}

struct UtilityError {
    index: usize,
    missing: bool,
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn agrees(field: UtilityField) -> bool {
        match field {
            UtilityField::Text(expected, actual) => expected@ == actual@,
            _ => false,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(equal => ensures equal == (expected@ == actual@)))]
pub(crate) fn equal_bytes(expected: &[u8], actual: &[u8]) -> bool {
    if expected.len() != actual.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= expected.len(), expected.len() == actual.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] expected@[j] == actual@[j],
        decreases expected.len() - i,
    ))]
    while i < expected.len() {
        if expected[i] != actual[i] {
            return false;
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(expected@ =~= actual@); }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    match result {
        Ok(()) => forall|j: int| 0 <= j < 4 ==> agrees(#[trigger] fields@[j]),
        Err(error) => error.index < 4
            && error.missing == (fields@[error.index as int] is Missing)
            && !agrees(fields@[error.index as int])
            && forall|j: int| 0 <= j < error.index ==> agrees(#[trigger] fields@[j]),
    },
))]
fn check_utility(fields: &[UtilityField<'_>; 4]) -> Result<(), UtilityError> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= 4, forall|j: int| 0 <= j < i ==> agrees(#[trigger] fields@[j]),
        decreases 4 - i,
    ))]
    while i < 4 {
        match fields[i] {
            UtilityField::Missing => {
                return Err(UtilityError {
                    index: i,
                    missing: true,
                });
            }
            UtilityField::Text(expected, actual) if equal_bytes(expected, actual) => {}
            _ => {
                return Err(UtilityError {
                    index: i,
                    missing: false,
                });
            }
        }
        i += 1;
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use runtime::*;

#[cfg(not(verus_keep_ghost))]
mod runtime {
    use super::{bound_origin, projection_entries, projection_header, single_report};
    use serde::de::{Error, MapAccess, SeqAccess, Visitor};
    use serde::{Deserialize, Deserializer, Serialize};
    use serde_json::Value;
    use sha2::{Digest, Sha256};
    use std::collections::BTreeSet;
    use std::io::{self, Write};

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    const SCHEMA: &str = "stratalint-raw-lean-report-v4";
    const PROJECTION: &str = "stratalint-judge-input-projection-v1";

    pub(crate) fn utility_matches(
        obligation: &Value,
        evidence: &Value,
    ) -> std::result::Result<bool, &'static str> {
        use super::{UtilityError, UtilityField};
        const KEYS: [(&str, &str); 4] = [
            ("claimGid", "claim_gid"),
            ("claimSourcePath", "claim_source_path"),
            ("claimSourceSha256", "claim_source_sha256"),
            ("resultGid", "result_gid"),
        ];
        let fields = KEYS.map(|(key, target)| match obligation.get(key) {
            None => UtilityField::Missing,
            Some(value) => match (value.as_str(), evidence[target].as_str()) {
                (Some(expected), Some(actual)) => {
                    UtilityField::Text(expected.as_bytes(), actual.as_bytes())
                }
                _ => UtilityField::Invalid,
            },
        });
        match super::check_utility(&fields) {
            Ok(()) => Ok(true),
            Err(UtilityError {
                index,
                missing: true,
            }) => Err(KEYS[index].0),
            Err(_) => Ok(false),
        }
    }

    // Python's canonical_json escapes supplementary scalars as uppercase UTF-16 pairs.
    struct Canonical;

    impl serde_json::ser::Formatter for Canonical {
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
    // The offset can be wrong for a rejected input. Never write the token
    // back into the decoded row used for module diagnostics.
    pub(crate) fn encode(value: &Value, raw: &[u8], out: &mut Vec<u8>) -> Result<()> {
        match value {
            Value::Array(items) => {
                out.push(b'[');
                for (i, item) in items.iter().enumerate() {
                    if i != 0 {
                        out.extend_from_slice(b", ");
                    }
                    encode(item, raw, out)?;
                }
                out.push(b']');
            }
            Value::Object(fields) => {
                out.push(b'{');
                for (i, (key, item)) in fields.iter().enumerate() {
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
            Value::Number(_) if !raw.is_empty() => {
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
                    if !number.is_finite() {
                        return Err("nonfinite report number".into());
                    }
                    serde_json::ser::Formatter::write_f64(&mut Canonical, out, number)?;
                }
            }
            Value::Number(n) if n.is_f64() => {
                serde_json::ser::Formatter::write_f64(
                    &mut Canonical,
                    out,
                    n.as_f64().ok_or("nonfinite report number")?,
                )?;
            }
            _ => value.serialize(&mut serde_json::Serializer::with_formatter(
                &mut *out, Canonical,
            ))?,
        }
        Ok(())
    }

    pub(crate) fn canonical_bytes(report: &mut Value, raw: &[u8]) -> Result<Vec<u8>> {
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
            .is_some_and(|s| crate::policy::report_digest(s.as_bytes()))
    }

    fn sorted_strings(v: &Value) -> bool {
        v.as_array().is_some_and(|items| {
            items.iter().all(Value::is_string)
                && items.windows(2).all(|p| p[0].as_str() < p[1].as_str())
        })
    }

    // Source readers expose the generic refusal. The Report packer can
    // recover the first failing field without reparsing the rejected row.
    #[derive(Debug)]
    pub(crate) struct InvalidModule {
        reader: Box<dyn std::error::Error>,
        pub(crate) publisher: &'static str,
    }

    impl std::fmt::Display for InvalidModule {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            std::fmt::Display::fmt(&self.reader, f)
        }
    }

    impl std::error::Error for InvalidModule {}

    pub(crate) fn check_module(row: &Value) -> std::result::Result<(), &'static str> {
        let required = [
            "module",
            "source_path",
            "source_sha256",
            "imports",
            "declarations",
        ];
        let optional = [
            "information_registration_errors",
            "information_templates",
            "utility_refutation",
        ];
        let extras = optional.iter().filter(|k| row.get(**k).is_some()).count();
        if !row.as_object().is_some_and(|obj| {
            obj.len() == required.len() + extras && required.iter().all(|k| obj.contains_key(*k))
        }) {
            return Err("module has unexpected fields");
        }
        if !nonempty(&row["module"])
            || !nonempty(&row["source_path"])
            || !digest(&row["source_sha256"])
        {
            return Err("invalid or duplicate module/source binding");
        }
        if !sorted_strings(&row["imports"]) {
            return Err("imports must be sorted and unique strings");
        }
        if row
            .get("information_registration_errors")
            .is_some_and(|v| !sorted_strings(v))
        {
            return Err("registration errors must be sorted and unique strings");
        }
        if let Some(t) = row.get("information_templates") {
            if !exact(t, &["schema_version", "inventory", "registered", "records"]) {
                return Err("Inspector declared-template evidence has unexpected fields");
            }
            if t["schema_version"].as_u64() != Some(1)
                || !["inventory", "registered", "records"]
                    .iter()
                    .all(|k| t[*k].is_array())
            {
                return Err("Inspector declared-template evidence is malformed");
            }
        }
        if let Some(v) = row.get("utility_refutation") {
            if !exact(
                v,
                &[
                    "claim_gid",
                    "claim_source_path",
                    "claim_source_sha256",
                    "result_gid",
                    "is_closed_negation",
                ],
            ) {
                return Err("utility refutation has unexpected fields");
            }
            if !nonempty(&v["claim_gid"])
                || !nonempty(&v["claim_source_path"])
                || !digest(&v["claim_source_sha256"])
                || !nonempty(&v["result_gid"])
                || !v["is_closed_negation"].is_boolean()
            {
                return Err("invalid typed refutation");
            }
        }

        let items = row["declarations"]
            .as_array()
            .ok_or("invalid declarations")?;
        super::declarations(items.len(), |i| {
            let v = &items[i];
            super::Declaration {
                fields: exact(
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
                ),
                name: nonempty(&v["name"]),
                key: nonempty(&v["name_key"]),
                increasing: i == 0 || items[i - 1]["name_key"].as_str() < v["name_key"].as_str(),
                kind: matches!(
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
                ),
                include: v["include_in_statement"].is_boolean(),
                statement: digest(&v["statement_id"]),
                material: digest(&v["type_sha256"]),
                axioms: sorted_strings(&v["axioms"]),
            }
        })
        .map_err(|e| match e {
            super::DeclarationError::Fields => "declaration has unexpected fields",
            super::DeclarationError::Invalid => "invalid or duplicate declaration",
            super::DeclarationError::Axioms => "axioms must be sorted and unique strings",
        })
    }

    pub(crate) fn check_projection(
        projection: &Value,
        name: &Value,
        origin_fields: bool,
    ) -> std::result::Result<(), super::OriginError> {
        let inputs = projection_header(
            origin_fields,
            exact(projection, &["schema", "module", "inputs"]),
            projection["schema"] == PROJECTION,
            &projection["module"] == name,
            projection["inputs"].as_array(),
        )?;
        projection_entries(inputs.len(), BTreeSet::new(), |i, mut seen| {
            let item = &inputs[i];
            let key = item["name"].as_str().unwrap_or_default();
            let kind = &item["type"];
            let facts = super::Input {
                fields: exact(item, &["type", "owner", "name"]),
                registration: kind == "LeanInformationAudit.Contract.Registration",
                enrollment: kind == "LeanInformationAudit.Contract.TemplateEnrollment",
                catalog: kind == "LeanInformationAudit.Contract.RootCatalog",
                seal: kind == "LeanInformationAudit.Contract.Seal",
                owner: &item["owner"] == name,
                name_len: key.len(),
                fresh: seen.insert(key),
            };
            (seen, facts)
        })
    }

    pub(crate) fn check_origin(
        origin: &Value,
        name: &Value,
        raw: &[u8],
    ) -> std::result::Result<(), super::OriginError> {
        check_projection(
            &origin["input_projection"],
            name,
            exact(
                origin,
                &[
                    "module",
                    "report_sha256",
                    "input_projection",
                    "producer_sources_sha256",
                    "inspector_executable_sha256",
                ],
            ),
        )?;
        if !bound_origin(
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
        ) {
            return Err(super::OriginError::Binding);
        }
        Ok(())
    }

    // Only source binding needs this projection. Keep template evidence in its
    // canonical wire form: Value cannot represent arbitrary Python integers.
    // The report digest always covers the original bytes.
    pub(crate) fn source_row<'a>(
        raw: &'a [u8],
        origin: &[u8],
    ) -> Result<(Value, Option<&'a [u8]>)> {
        read_row(raw, |row| validate_origin(raw, origin, row))
    }

    // The Report writer must bind each material and the live source before
    // checking provenance. Source readers still require both checks together.
    pub(crate) fn validated_row(raw: &[u8]) -> Result<(Value, Option<&[u8]>)> {
        read_row(raw, |_| Ok(()))
    }

    fn read_row(
        raw: &[u8],
        bind: impl FnOnce(&Value) -> Result<()>,
    ) -> Result<(Value, Option<&[u8]>)> {
        let Some(start) = template_start(raw) else {
            let row = checked(raw)?;
            bind(&row)?;
            return Ok((row, None));
        };
        let (evidence, input) = template(&raw[start..]).map_err(Noncanonical)?;
        let projected = [&raw[..start], input].concat();
        let row = checked(&projected)?;
        bind(&row)?;
        if row.get("information_templates").is_some() {
            return Err("duplicate template evidence".into());
        }
        Ok((row, Some(evidence)))
    }

    // Projection failed before a row was available. Only this path needs
    // the packer's fallback decode to recover a more specific row error.
    #[derive(Debug)]
    pub(crate) struct Noncanonical(Box<dyn std::error::Error>);

    impl std::fmt::Display for Noncanonical {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            std::fmt::Display::fmt(&self.0, f)
        }
    }

    impl std::error::Error for Noncanonical {}

    fn template(mut input: &[u8]) -> Result<(&[u8], &[u8])> {
        take(&mut input, br#", "information_templates": "#)?;
        let evidence = input;
        take(&mut input, br#"{"inventory": "#)?;
        template_list(&mut input)?;
        take(&mut input, br#", "records": "#)?;
        template_list(&mut input)?;
        take(&mut input, br#", "registered": "#)?;
        template_list(&mut input)?;
        take(&mut input, br#", "schema_version": 1}"#)?;
        let evidence = &evidence[..evidence.len() - input.len()];
        Ok((evidence, input))
    }

    // Walk the exact canonical path. A matching field inside a string,
    // declaration, or unrelated object must never be projected out.
    pub(crate) fn template_start(raw: &[u8]) -> Option<usize> {
        use serde::de::IgnoredAny;
        fn skip(input: &[u8]) -> Option<&[u8]> {
            let mut iter = serde_json::Deserializer::from_slice(input).into_iter::<IgnoredAny>();
            iter.next()?.ok()?;
            Some(&input[iter.byte_offset()..])
        }
        let decl = raw.strip_prefix(br#"{"modules": [{"declarations": "#)?;
        let imports = skip(decl)?.strip_prefix(br#", "imports": "#)?;
        let mut rest = skip(imports)?;
        if let Some(errors) = rest.strip_prefix(br#", "information_registration_errors": "#) {
            rest = skip(errors)?;
        }
        rest.starts_with(br#", "information_templates": "#)
            .then_some(raw.len() - rest.len())
    }

    fn take(input: &mut &[u8], prefix: &[u8]) -> Result<()> {
        *input = input
            .strip_prefix(prefix)
            .ok_or("invalid template evidence")?;
        Ok(())
    }

    fn template_string(input: &mut &[u8]) -> Result<String> {
        let mut iter = serde_json::Deserializer::from_slice(input).into_iter::<String>();
        let text = iter.next().ok_or("missing template string")??;
        let mut encoded = Vec::new();
        text.serialize(&mut serde_json::Serializer::with_formatter(
            &mut encoded,
            Canonical,
        ))?;
        take(input, &encoded)?;
        Ok(text)
    }

    fn template_number(input: &mut &[u8]) -> Result<()> {
        let end = input
            .iter()
            .position(|b| matches!(b, b',' | b']' | b'}'))
            .ok_or("unterminated template number")?;
        let token = &input[..end];
        let digits = token.strip_prefix(b"-").unwrap_or(token);
        if !digits.is_empty() && digits.iter().all(u8::is_ascii_digit) {
            // CPython's decimal conversion limit excludes the sign.
            if digits.len() > 4300 || (digits[0] == b'0' && token != b"0") {
                return Err("invalid template integer".into());
            }
        } else {
            let value: Value = serde_json::from_slice(token)?;
            let mut encoded = Vec::new();
            if !value.is_number() {
                return Err("invalid template number".into());
            }
            encode(&value, token, &mut encoded)?;
            if encoded != token {
                return Err("noncanonical template number".into());
            }
        }
        *input = &input[end..];
        Ok(())
    }

    // One frame per open container. A strict increase of decoded object
    // keys checks canonical order and uniqueness without a per-object set.
    fn template_list(input: &mut &[u8]) -> Result<()> {
        enum Frame {
            Array,
            Object(Option<String>),
        }
        take(input, b"[")?;
        let mut stack = vec![Frame::Array];
        let mut first = true;
        while let Some(frame) = stack.last_mut() {
            let close = match frame {
                Frame::Array => b']',
                Frame::Object(_) => b'}',
            };
            if input.first() == Some(&close) {
                *input = &input[1..];
                stack.pop();
                first = false;
                continue;
            }
            if !first {
                take(input, b", ")?;
            }
            if let Frame::Object(previous) = frame {
                let key = template_string(input)?;
                if previous.as_ref().is_some_and(|p| p >= &key) {
                    return Err("unordered or duplicate template field".into());
                }
                *previous = Some(key);
                take(input, b": ")?;
            }
            first = false;
            match input.first() {
                Some(b'[' | b'{') => {
                    stack.push(if input[0] == b'[' {
                        Frame::Array
                    } else {
                        Frame::Object(None)
                    });
                    *input = &input[1..];
                    first = true;
                }
                Some(b'"') => {
                    template_string(input)?;
                }
                Some(b't') => take(input, b"true")?,
                Some(b'f') => take(input, b"false")?,
                Some(b'n') => take(input, b"null")?,
                Some(b'-' | b'0'..=b'9') => template_number(input)?,
                _ => return Err("invalid template item".into()),
            }
        }
        Ok(())
    }

    #[cfg(test)]
    fn validate(raw: &[u8], origin: &[u8]) -> Result<Value> {
        let row = checked(raw)?;
        validate_origin(raw, origin, &row)?;
        Ok(row)
    }

    fn checked(raw: &[u8]) -> Result<Value> {
        let mut report: Value = serde_json::from_slice(raw)?;
        if !exact(&report, &["modules", "schema"]) {
            return Err("invalid raw report schema".into());
        }
        let count = report["modules"]
            .as_array()
            .ok_or("invalid module list")?
            .len();
        let schema = report["schema"] == SCHEMA;
        let encoded = canonical_bytes(&mut report, raw);
        let canonical = encoded.as_deref().is_ok_and(|bytes| bytes == raw);
        if !single_report(count, schema, canonical) {
            let reader = encoded
                .err()
                .unwrap_or_else(|| "expected one canonical report module".into());
            if count == 1 && schema {
                // The publisher checks the row before comparing the final
                // bytes. Keep the reader refusal even for a malformed row.
                let publisher = check_module(&report["modules"][0])
                    .err()
                    .unwrap_or("noncanonical raw report bytes");
                return Err(Box::new(InvalidModule { reader, publisher }));
            }
            return Err(reader);
        }
        let row = report["modules"][0].take();
        check_module(&row).map_err(|publisher| InvalidModule {
            reader: "invalid report module".into(),
            publisher,
        })?;
        Ok(row)
    }

    fn validate_origin(raw: &[u8], origin: &[u8], row: &Value) -> Result<()> {
        if check_origin(&origin_json(origin)?, &row["module"], raw).is_err() {
            return Err("invalid or incompatible module production origin".into());
        }
        Ok(())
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
                    {"type":"LeanInformationAudit.Contract.Registration","owner":"A","name":"a"},
                    {"type":"LeanInformationAudit.Contract.TemplateEnrollment","owner":"A","name":"t"},
                    {"type":"LeanInformationAudit.Contract.RootCatalog","owner":"A","name":"r"}
                ]}
            })
        }

        fn check(raw: &[u8]) -> Result<Value> {
            validate(raw, &serde_json::to_vec(&origin(raw))?)
        }

        fn template_report(field: &str, item: &str) -> Vec<u8> {
            let mut sample = row();
            sample["information_templates"] =
                json!({"schema_version":1,"records":[],"inventory":[],"registered":[]});
            sample["information_templates"][field] = json!([42]);
            String::from_utf8(raw(&sample))
                .unwrap()
                .replace("[42]", &format!("[{item}]"))
                .into_bytes()
        }

        #[test]
        fn source_keeps_exact_template_tokens_and_original_digest() -> Result<()> {
            for field in ["inventory", "registered", "records"] {
                for number in [
                    "1234567890123456789012345678".to_owned(),
                    "9".repeat(310),
                    "9".repeat(4300),
                ] {
                    let token = format!(
                        r#"{{"$serde_json::private::Number": "42", "records": [-{number}]}}"#
                    );
                    let bytes = template_report(field, &token);
                    let (binding, evidence) =
                        source_row(&bytes, &serde_json::to_vec(&origin(&bytes))?)?;
                    assert_eq!(binding, row());
                    let original = std::str::from_utf8(evidence.unwrap())?;
                    assert!(original.contains(&format!("\"{field}\": [{token}]")));
                    let stale = serde_json::to_vec(&origin(&raw(&binding)))?;
                    assert!(source_row(&bytes, &stale).is_err());
                }
            }
            Ok(())
        }

        #[test]
        fn source_walks_deep_templates_without_recursive_values() -> Result<()> {
            for depth in [130, 50_000] {
                let item = format!("{}1{}", "[".repeat(depth), "]".repeat(depth));
                let bytes = template_report("records", &item);
                let (_, evidence) = source_row(&bytes, &serde_json::to_vec(&origin(&bytes))?)?;
                assert!(std::str::from_utf8(evidence.unwrap())?.contains(&item));
            }
            Ok(())
        }

        #[test]
        fn source_rejects_bad_template_tokens_and_wrong_paths() -> Result<()> {
            let reject = |bytes: &[u8]| {
                assert!(source_row(bytes, &serde_json::to_vec(&origin(bytes)).unwrap()).is_err());
            };
            for token in [
                &"9".repeat(4301),
                "-0",
                "01",
                "1.00",
                "[1,]",
                "[ 2]",
                "1 2",
                r#"{"a": 1, "a": 2}"#,
                r#"{"z": 1, "a": 2}"#,
                r#"{"\u0061": 1}"#,
            ] {
                reject(&template_report("registered", token));
            }
            let raw = String::from_utf8(template_report("inventory", &"9".repeat(310)))?;
            reject(
                raw.replace("\"schema_version\": 1", "\"schema_version\": true")
                    .as_bytes(),
            );
            reject(
                raw.replace("\"information_templates\":", "\"other\":")
                    .as_bytes(),
            );
            reject(
                raw.replace(
                    "\"imports\": [\"\", \"B\"]",
                    &format!("\"imports\": [{}]", "9".repeat(310)),
                )
                .as_bytes(),
            );
            reject(raw.replace("\"information_templates\":", r#""information_templates": {"inventory": [], "records": [], "registered": [], "schema_version": 1}, "information_templates":"#).as_bytes());
            Ok(())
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
        fn source_reader_keeps_its_generic_error_for_combined_declaration_defects() {
            let mut report = row();
            report["declarations"][0]["kind"] = json!("other");
            report["declarations"]
                .as_array_mut()
                .unwrap()
                .push(json!({}));
            let bytes = raw(&report);
            assert_eq!(
                source_row(&bytes, &serde_json::to_vec(&origin(&bytes)).unwrap())
                    .unwrap_err()
                    .to_string(),
                "invalid report module"
            );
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
        fn source_reader_keeps_its_generic_error_for_combined_projection_defects() {
            let raw = raw(&row());
            let mut bad = origin(&raw);
            bad["input_projection"]["inputs"] = json!([
                {"type":"LeanInformationAudit.Contract.Seal","owner":"B","name":"k"},
                {"name":"x"}
            ]);
            assert_eq!(
                source_row(&raw, &serde_json::to_vec(&bad).unwrap())
                    .unwrap_err()
                    .to_string(),
                "invalid or incompatible module production origin"
            );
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
                ("/input_projection/inputs/0/name", ""),
                ("/input_projection/inputs/0/owner", "B"),
                ("/input_projection/inputs/0/type", "Seal"),
            ] {
                let mut bad = origin(&raw);
                *bad.pointer_mut(pointer).unwrap() = json!(value);
                assert_eq!(
                    validate(&raw, &serde_json::to_vec(&bad).unwrap())
                        .unwrap_err()
                        .to_string(),
                    "invalid or incompatible module production origin",
                    "{pointer}"
                );
            }
        }
    }
}
