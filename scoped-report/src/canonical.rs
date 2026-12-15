use crate::policy;
use serde::de::{self, MapAccess, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer};
use serde_json::value::RawValue;
use std::collections::BTreeMap;
use std::fmt::{self, Write};

// Only scoped input data uses this encoder. Keep the published UTF-16 escapes
// and spaces, even when the transport was compact or its keys were reordered.
fn quoted(text: &str) -> String {
    let escaped = serde_json::to_string(text).expect("a string serializes as JSON");
    if escaped.is_ascii() {
        return escaped;
    }
    let mut out = String::with_capacity(escaped.len());
    for ch in escaped.chars() {
        match policy::supplementary(ch as u32) {
            Some((hi, lo)) => write!(&mut out, "\\u{hi:04X}\\u{lo:04X}").unwrap(),
            None => out.push(ch),
        }
    }
    out
}

struct Input(String);

impl<'de> Deserialize<'de> for Input {
    fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        struct Read;
        impl<'de> Visitor<'de> for Read {
            type Value = Input;
            fn expecting(&self, f: &mut fmt::Formatter) -> fmt::Result {
                f.write_str("a scoped input value")
            }
            fn visit_unit<E>(self) -> Result<Input, E> {
                Ok(Input("null".into()))
            }
            fn visit_bool<E>(self, v: bool) -> Result<Input, E> {
                Ok(Input(v.to_string()))
            }
            fn visit_i64<E>(self, v: i64) -> Result<Input, E> {
                Ok(Input(v.to_string()))
            }
            fn visit_u64<E>(self, v: u64) -> Result<Input, E> {
                Ok(Input(v.to_string()))
            }
            fn visit_str<E>(self, v: &str) -> Result<Input, E> {
                Ok(Input(quoted(v)))
            }
            fn visit_seq<S: SeqAccess<'de>>(self, mut items: S) -> Result<Input, S::Error> {
                let mut out = String::from("[");
                while let Some(Input(value)) = items.next_element()? {
                    if out.len() > 1 {
                        out.push_str(", ");
                    }
                    out.push_str(&value);
                }
                out.push(']');
                Ok(Input(out))
            }
            fn visit_map<M: MapAccess<'de>>(self, mut map: M) -> Result<Input, M::Error> {
                let mut fields = BTreeMap::new();
                while let Some((name, Input(value))) = map.next_entry::<String, Input>()? {
                    if fields.insert(name, value).is_some() {
                        return Err(de::Error::custom("duplicate scoped input field"));
                    }
                }
                let mut out = String::from("{");
                for (name, value) in fields {
                    if out.len() > 1 {
                        out.push_str(", ");
                    }
                    out.push_str(&quoted(&name));
                    out.push_str(": ");
                    out.push_str(&value);
                }
                out.push('}');
                Ok(Input(out))
            }
        }
        d.deserialize_any(Read)
    }
}

pub(super) fn input(raw: &RawValue) -> Result<Vec<u8>, serde_json::Error> {
    serde_json::from_str::<Input>(raw.get()).map(|v| v.0.into_bytes())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn canonicalizes_scoped_data_and_surrogate_boundaries() {
        let raw = RawValue::from_string(format!(
            "{{\"z\":[false,null,1,\"\\t\\u001f\"],\"a\":\"{}\u{10000}\u{10ffff}\"}}",
            '\u{03b1}'
        ))
        .unwrap();
        let expected = format!(
            "{{\"a\": \"{}\\uD800\\uDC00\\uDBFF\\uDFFF\", \"z\": [false, null, 1, \"\\t\\u001f\"]}}",
            '\u{03b1}'
        );
        assert_eq!(input(&raw).unwrap(), expected.as_bytes());
    }
    #[test]
    fn duplicate_fields_in_nested_inputs_fail_closed() {
        let raw =
            RawValue::from_string(r#"{"scope":{"module":"A","\u006dodule":"B"}}"#.into()).unwrap();
        assert!(input(&raw).is_err());
    }
}
