//! The archived reader rejects duplicate properties, including those inside declaration rows.
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// Produce the duplicate-key diagnostic before inserting a value into the object.
pub fn require_unique<E, F: FnOnce() -> E>(present: bool, duplicate: F) -> (result: Result<(), E>)
    requires present ==> duplicate.requires(()),
    ensures result.is_err() == present,
        result.is_err() ==> duplicate.ensures((), result.unwrap_err()),
{
    if present { Err(duplicate()) } else { Ok(()) }
}
}

#[cfg(not(verus_keep_ghost))]
use serde::de::{self, Deserialize, Deserializer, MapAccess, SeqAccess, Visitor};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Map, Number, Value};
#[cfg(not(verus_keep_ghost))]
use std::fmt;
#[cfg(not(verus_keep_ghost))]
use std::io::Read;

#[cfg(not(verus_keep_ghost))]
struct Unique(Value);
#[cfg(not(verus_keep_ghost))]
struct JsonValue;

#[cfg(not(verus_keep_ghost))]
impl<'de> Deserialize<'de> for Unique {
    fn deserialize<D: Deserializer<'de>>(input: D) -> Result<Self, D::Error> {
        input.deserialize_any(JsonValue).map(Unique)
    }
}

#[cfg(not(verus_keep_ghost))]
impl<'de> Visitor<'de> for JsonValue {
    type Value = Value;
    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("a JSON value with unique object keys")
    }
    fn visit_bool<E>(self, v: bool) -> Result<Value, E> {
        Ok(Value::Bool(v))
    }
    fn visit_i64<E>(self, v: i64) -> Result<Value, E> {
        Ok(Value::Number(v.into()))
    }
    fn visit_u64<E>(self, v: u64) -> Result<Value, E> {
        Ok(Value::Number(v.into()))
    }
    fn visit_f64<E: de::Error>(self, v: f64) -> Result<Value, E> {
        Number::from_f64(v)
            .map(Value::Number)
            .ok_or_else(|| E::custom("invalid JSON number"))
    }
    fn visit_str<E>(self, v: &str) -> Result<Value, E> {
        Ok(Value::String(v.to_owned()))
    }
    fn visit_string<E>(self, v: String) -> Result<Value, E> {
        Ok(Value::String(v))
    }
    fn visit_unit<E>(self) -> Result<Value, E> {
        Ok(Value::Null)
    }
    fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Value, A::Error> {
        let mut values = Vec::new();
        while let Some(Unique(value)) = seq.next_element()? {
            values.push(value);
        }
        Ok(Value::Array(values))
    }
    fn visit_map<A: MapAccess<'de>>(self, mut input: A) -> Result<Value, A::Error> {
        let mut object = Map::new();
        while let Some((key, Unique(value))) = input.next_entry::<String, Unique>()? {
            require_unique(object.contains_key(&key), || {
                de::Error::custom(format!("duplicate JSON property: {key}"))
            })?;
            object.insert(key, value);
        }
        Ok(Value::Object(object))
    }
}

#[cfg(not(verus_keep_ghost))]
pub fn read(input: impl Read) -> Result<Value, serde_json::Error> {
    serde_json::from_reader::<_, Unique>(input).map(|v| v.0)
}
