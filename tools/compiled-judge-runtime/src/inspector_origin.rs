//! Bind an original report to its source sidecar. The writer reads these separately.
#![cfg(not(verus_keep_ghost))]
use crate::inspector_rows::{check_origin, read_row};
use serde::de::{Error, MapAccess, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer};
use serde_json::Value;
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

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

// Only source binding needs this projection. Keep template evidence in its
// canonical wire form: Value cannot represent arbitrary Python integers.
// The report digest always covers the original bytes.
pub(crate) fn source_row<'a>(raw: &'a [u8], origin: &[u8]) -> Result<(Value, Option<&'a [u8]>)> {
    read_row(raw, |row| validate_origin(raw, origin, row))
}

pub(crate) fn validate_origin(raw: &[u8], origin: &[u8], row: &Value) -> Result<()> {
    if check_origin(&origin_json(origin)?, &row["module"], raw).is_err() {
        return Err("invalid or incompatible module production origin".into());
    }
    Ok(())
}
