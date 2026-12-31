//! Decode a manifest or a Report shard with unique object names.
#![cfg(not(verus_keep_ghost))]
use serde::de::{self, Deserialize, Deserializer, MapAccess, SeqAccess, Visitor};
use serde_json::value::RawValue;
use serde_json::{Map, Value};
use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet},
    fmt,
};
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

// Require unique decoded names at every depth, including unconsumed extensions.
struct Unique(Value);

impl<'de> Deserialize<'de> for Unique {
    fn deserialize<D: Deserializer<'de>>(decoder: D) -> std::result::Result<Self, D::Error> {
        decoder.deserialize_any(Reader::default()).map(Self)
    }
}

#[derive(Default)]
struct Reader {
    ordered_field: Option<&'static str>,
}

impl<'de> Visitor<'de> for Reader {
    type Value = Value;

    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("a JSON value with unique object keys")
    }

    fn visit_map<M: MapAccess<'de>>(self, mut map: M) -> std::result::Result<Value, M::Error> {
        let mut object = Map::new();
        while let Some(key) = map.next_key::<String>()? {
            if object.contains_key(&key) {
                return Err(de::Error::custom(format!("{key}: duplicate JSON field")));
            }
            let value = if self.ordered_field.is_some_and(|field| field == key) {
                map.next_value::<Ordered>()?.0
            } else {
                map.next_value::<Unique>()?.0
            };
            object.insert(key, value);
        }
        if let Some(field) = self.ordered_field {
            if !object.contains_key(field) {
                return Err(de::Error::missing_field(field));
            }
        }
        Ok(Value::Object(object))
    }

    fn visit_seq<S: SeqAccess<'de>>(self, mut seq: S) -> std::result::Result<Value, S::Error> {
        let mut array = Vec::new();
        while let Some(item) = seq.next_element::<Unique>()? {
            array.push(item.0);
        }
        Ok(Value::Array(array))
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

struct Ordered(Value);

impl<'de> Deserialize<'de> for Ordered {
    fn deserialize<D: Deserializer<'de>>(decoder: D) -> std::result::Result<Self, D::Error> {
        struct Pairs;

        impl<'de> Visitor<'de> for Pairs {
            type Value = Ordered;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a JSON object with unique keys")
            }

            fn visit_map<M: MapAccess<'de>>(
                self,
                mut map: M,
            ) -> std::result::Result<Self::Value, M::Error> {
                let mut seen = BTreeSet::new();
                let mut pairs = Vec::new();
                while let Some(key) = map.next_key::<String>()? {
                    if !seen.insert(key.clone()) {
                        return Err(de::Error::custom(format!("{key}: duplicate JSON field")));
                    }
                    let value = map.next_value::<Unique>()?.0;
                    pairs.push(Value::Array(vec![Value::String(key), value]));
                }
                Ok(Ordered(Value::Array(pairs)))
            }
        }

        decoder.deserialize_map(Pairs)
    }
}

// json.loads(bytes) also recognizes UTF-16/32 from a BOM or the first JSON
// character. The caller hashes and measures the wire bytes before decoding.
// Both decoders retain serde_json's default recursion guard. Including the
// root, the 128th nested object or array is rejected even in unused fields.
pub(crate) fn decode(bytes: &[u8]) -> Result<Value> {
    decode_with_order(bytes, None)
}

/// Decode JSON with unique keys and optionally read a required top-level
/// object field as ordered key-value pairs.
pub(crate) fn decode_with_order(
    bytes: &[u8],
    ordered_field: Option<&'static str>,
) -> Result<Value> {
    let data = json_bytes(bytes)?;
    let Some(field) = ordered_field else {
        return Ok(serde_json::from_slice::<Unique>(&data)?.0);
    };
    let mut decoder = serde_json::Deserializer::from_slice(&data);
    let value = decoder.deserialize_map(Reader {
        ordered_field: Some(field),
    })?;
    decoder.end()?;
    Ok(value)
}

fn json_bytes(bytes: &[u8]) -> Result<Cow<'_, [u8]>> {
    let (width, little, data) = match bytes {
        [0, 0, 0xfe, 0xff, rest @ ..] => (4, false, rest),
        [0xff, 0xfe, 0, 0, rest @ ..] => (4, true, rest),
        [0xfe, 0xff, rest @ ..] => (2, false, rest),
        [0xff, 0xfe, rest @ ..] => (2, true, rest),
        [0, 0, _, _, ..] => (4, false, bytes),
        [_, 0, 0, 0, ..] => (4, true, bytes),
        [0, _, ..] => (2, false, bytes),
        [_, 0, ..] => (2, true, bytes),
        _ => {
            let utf8 = bytes.strip_prefix(&[0xef, 0xbb, 0xbf]).unwrap_or(bytes);
            return Ok(Cow::Borrowed(utf8));
        }
    };
    if !data.len().is_multiple_of(width) {
        return Err("truncated manifest code unit".into());
    }
    let mut text = String::new();
    if width == 2 {
        let units = data.chunks_exact(2).map(|pair| {
            let word = [pair[0], pair[1]];
            if little {
                u16::from_le_bytes(word)
            } else {
                u16::from_be_bytes(word)
            }
        });
        for character in char::decode_utf16(units) {
            text.push(character?);
        }
    } else {
        for chunk in data.chunks_exact(4) {
            let word = chunk.try_into()?;
            let scalar = if little {
                u32::from_le_bytes(word)
            } else {
                u32::from_be_bytes(word)
            };
            text.push(char::try_from(scalar)?);
        }
    }
    Ok(Cow::Owned(text.into_bytes()))
}

// The owner layout is also an input to historical workers. Keep exact
// numbers for transport even when they do not fit a JSON Value integer.
// The regular manifest decoder and its depth limit stay unchanged.
pub(crate) fn owner_document(bytes: &[u8]) -> Result<(Value, Option<Box<RawValue>>)> {
    fn exact(value: &Value) -> bool {
        match value {
            Value::Object(rows) => rows.values().all(exact),
            Value::Array(rows) => rows.iter().all(exact),
            _ => !value.is_f64(),
        }
    }
    let data = json_bytes(bytes)?;
    match serde_json::from_slice::<Unique>(&data) {
        Ok(Unique(value)) if exact(&value) => return Ok((value, None)),
        Ok(_) => (),
        Err(e) if e.is_syntax() && e.to_string().starts_with("recursion limit exceeded") => (),
        Err(e) if e.to_string().starts_with("number out of range") => (),
        Err(e) => return Err(e.into()),
    }
    let raw: &RawValue = serde_json::from_slice(&data)?;
    let (layout, wire) = extended_owner(raw)?;
    Ok((layout, Some(wire)))
}

// RawValue checks the complete JSON grammar. Decode one scalar at a time
// and fold complete containers into the parent without recursive descent.
// Keep the canonical field order for the assignment even in extensions.
fn extended_owner(raw: &RawValue) -> Result<(Value, Box<RawValue>)> {
    const INVALID: &str = "invalid Report owner layout JSON";
    enum Frame {
        Array(Vec<Value>, Vec<Box<RawValue>>),
        Object(Map<String, Value>, BTreeMap<String, Box<RawValue>>),
    }
    let mut stack: Vec<(Frame, Option<String>)> = Vec::new();
    let mut rest = raw.get();
    while !rest.is_empty() {
        rest = rest.trim_start_matches([' ', '\t', '\r', '\n', ',', ':']);
        let (value, wire) = match rest.as_bytes().first().ok_or(INVALID)? {
            b'{' | b'[' => {
                if stack.len() >= 1024 {
                    return Err("Report owner layout nesting exceeds limit".into());
                }
                let frame = if rest.starts_with('{') {
                    Frame::Object(Map::new(), BTreeMap::new())
                } else {
                    Frame::Array(Vec::new(), Vec::new())
                };
                stack.push((frame, None));
                rest = &rest[1..];
                continue;
            }
            b'}' | b']' => {
                rest = &rest[1..];
                match stack.pop().ok_or(INVALID)?.0 {
                    Frame::Object(m, w) => (Value::Object(m), serde_json::value::to_raw_value(&w)?),
                    Frame::Array(v, w) => (Value::Array(v), serde_json::value::to_raw_value(&w)?),
                }
            }
            b'-' | b'0'..=b'9' => {
                let mut stream = serde_json::Deserializer::from_str(rest).into_iter::<&RawValue>();
                let literal = stream.next().ok_or(INVALID)??;
                rest = &rest[stream.byte_offset()..];
                let value = match serde_json::from_str(literal.get()) {
                    Ok(v) => v,
                    // A large integer is only meaningful in an unconsumed
                    // extension. It must never qualify as a run or attempt.
                    Err(_) if !literal.get().contains(['.', 'e', 'E']) => Value::Null,
                    Err(error) => return Err(error.into()),
                };
                (value, literal.to_owned())
            }
            _ => {
                let mut stream = serde_json::Deserializer::from_str(rest).into_iter::<Value>();
                let scalar = stream.next().ok_or(INVALID)??;
                rest = &rest[stream.byte_offset()..];
                let wire = serde_json::value::to_raw_value(&scalar)?;
                (scalar, wire)
            }
        };
        match stack.last_mut() {
            Some((Frame::Array(items, encoded), _)) => {
                items.push(value);
                encoded.push(wire);
            }
            Some((Frame::Object(fields, encoded), key)) => {
                if let Some(name) = key.take() {
                    if fields.insert(name.clone(), value).is_some() {
                        return Err("duplicate JSON field in Report owner layout".into());
                    }
                    encoded.insert(name, wire);
                } else if let Value::String(name) = value {
                    *key = Some(name);
                } else {
                    return Err(INVALID.into());
                }
            }
            None if rest.is_empty() => return Ok((value, wire)),
            _ => return Err(INVALID.into()),
        }
    }
    Err(INVALID.into())
}
