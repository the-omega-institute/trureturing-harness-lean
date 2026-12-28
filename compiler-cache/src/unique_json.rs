//! Decode a manifest or a Report shard with unique object names.
#![cfg(not(verus_keep_ghost))]
use serde::de::{self, Deserialize, Deserializer, MapAccess, SeqAccess, Visitor};
use serde_json::{Map, Value};
use std::fmt;
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

// Require unique decoded names at every depth, including unconsumed extensions.
struct Unique(Value);

impl<'de> Deserialize<'de> for Unique {
    fn deserialize<D: Deserializer<'de>>(decoder: D) -> std::result::Result<Self, D::Error> {
        decoder.deserialize_any(Reader).map(Self)
    }
}

struct Reader;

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
            object.insert(key, map.next_value::<Unique>()?.0);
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

// json.loads(bytes) also recognizes UTF-16/32 from a BOM or the first JSON
// character. The caller hashes and measures the wire bytes before decoding.
// Both decoders retain serde_json's default recursion guard. Including the
// root, the 128th nested object or array is rejected even in unused fields.
pub(crate) fn decode(bytes: &[u8]) -> Result<Value> {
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
            return Ok(serde_json::from_slice::<Unique>(utf8)?.0);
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
    Ok(serde_json::from_str::<Unique>(&text)?.0)
}
