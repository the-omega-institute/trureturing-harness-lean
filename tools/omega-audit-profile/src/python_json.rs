//! Compact Python JSON for ordered declarations and canonical compiler checkpoint IDs.
use crate::Result;
use serde::de::{Deserialize, Deserializer, MapAccess, Visitor};
use serde_json::value::RawValue;
use std::{borrow::Cow, collections::HashMap, fmt, fmt::Write as _};

#[derive(Clone, Debug)]
pub(super) enum Json {
    Null,
    Bool(bool),
    Integer(String),
    Float(f64),
    String(String),
    Array(Vec<Json>),
    Object(Vec<(String, Json)>),
}

struct Fields<'a>(Vec<(String, &'a RawValue)>);

impl<'de> Deserialize<'de> for Fields<'de> {
    fn deserialize<D: Deserializer<'de>>(decoder: D) -> std::result::Result<Self, D::Error> {
        struct Object;
        impl<'de> Visitor<'de> for Object {
            type Value = Fields<'de>;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a JSON object")
            }

            fn visit_map<A: MapAccess<'de>>(
                self,
                mut map: A,
            ) -> std::result::Result<Fields<'de>, A::Error> {
                let mut fields = Vec::new();
                while let Some((key, value)) = map.next_entry::<String, &'de RawValue>()? {
                    fields.push((key, value));
                }
                Ok(Fields(fields))
            }
        }
        decoder.deserialize_map(Object)
    }
}

impl Json {
    pub(super) fn decode(data: &[u8]) -> Result<Self> {
        let data = unicode_text(data)?;
        Self::read(serde_json::from_str::<&RawValue>(&data)?, 0)
    }

    fn read(raw: &RawValue, depth: usize) -> Result<Self> {
        if depth >= 128 {
            return Err("JSON exceeds 128 levels".into());
        }
        let text = raw.get();
        Ok(match text.as_bytes()[0] {
            b'n' => Self::Null,
            b't' => Self::Bool(true),
            b'f' => Self::Bool(false),
            b'"' => Self::String(serde_json::from_str(text)?),
            b'[' => Self::Array(
                serde_json::from_str::<Vec<&RawValue>>(text)?
                    .into_iter()
                    .map(|value| Self::read(value, depth + 1))
                    .collect::<Result<_>>()?,
            ),
            b'{' => {
                let input = serde_json::from_str::<Fields<'_>>(text)?.0;
                let mut positions = HashMap::new();
                let mut fields: Vec<(String, Json)> = Vec::with_capacity(input.len());
                let large = input.len() > 16;
                for (key, raw) in input {
                    // Decode even superseded values. Python keeps the first position and last value.
                    let value = Self::read(raw, depth + 1)?;
                    let position = if large {
                        *positions.entry(key.clone()).or_insert(fields.len())
                    } else {
                        fields
                            .iter()
                            .position(|(first, _)| *first == key)
                            .unwrap_or(fields.len())
                    };
                    if position == fields.len() {
                        fields.push((key, value));
                    } else {
                        fields[position].1 = value;
                    }
                }
                Self::Object(fields)
            }
            _ if text.contains(['.', 'e', 'E']) => Self::Float(text.parse()?),
            _ => Self::Integer(if text == "-0" { "0" } else { text }.to_owned()),
        })
    }

    pub(super) fn fields(&self) -> Result<&[(String, Json)]> {
        match self {
            Self::Object(fields) => Ok(fields),
            _ => Err("expected JSON object".into()),
        }
    }

    pub(super) fn into_fields(self) -> Result<Vec<(String, Json)>> {
        match self {
            Self::Object(fields) => Ok(fields),
            _ => Err("expected JSON object".into()),
        }
    }

    pub(super) fn get(&self, key: &str) -> Option<&Json> {
        self.fields()
            .ok()?
            .iter()
            .find_map(|(name, value)| (name == key).then_some(value))
    }

    pub(super) fn field(&self, key: &str) -> Result<&Json> {
        self.get(key)
            .ok_or_else(|| format!("missing JSON field {key:?}").into())
    }

    pub(super) fn items(&self) -> Result<&[Json]> {
        match self {
            Self::Array(items) => Ok(items),
            _ => Err("expected JSON array".into()),
        }
    }

    pub(super) fn as_str(&self) -> Option<&str> {
        match self {
            Self::String(text) => Some(text),
            _ => None,
        }
    }

    pub(super) fn string(&self) -> Result<&str> {
        self.as_str().ok_or_else(|| "expected JSON string".into())
    }

    pub(super) fn truthy(&self) -> bool {
        match self {
            Self::Null => false,
            Self::Bool(value) => *value,
            Self::Integer(value) => value != "0",
            Self::Float(value) => *value != 0.0,
            Self::String(value) => !value.is_empty(),
            Self::Array(items) => !items.is_empty(),
            Self::Object(fields) => !fields.is_empty(),
        }
    }

    pub(super) fn positive_integer(&self) -> bool {
        matches!(self, Self::Integer(n) if n.as_bytes()[0].is_ascii_digit() && n != "0")
    }

    pub(super) fn encode(&self, sorted: bool) -> String {
        let mut output = String::new();
        self.write(&mut output, sorted);
        match ascii_json(&output) {
            Cow::Borrowed(_) => output,
            Cow::Owned(escaped) => escaped,
        }
    }

    fn write(&self, output: &mut String, sorted: bool) {
        match self {
            Self::Integer(value) => output.push_str(value),
            Self::Float(value) => write_float(output, *value),
            Self::Null => output.push_str("null"),
            Self::Bool(value) => output.push_str(if *value { "true" } else { "false" }),
            Self::String(value) => {
                output.push_str(&serde_json::to_string(value).expect("string serialization"))
            }
            Self::Array(items) => {
                output.push('[');
                for (index, item) in items.iter().enumerate() {
                    if index != 0 {
                        output.push(',');
                    }
                    item.write(output, sorted);
                }
                output.push(']');
            }
            Self::Object(fields) => {
                output.push('{');
                if sorted {
                    let mut fields: Vec<_> = fields.iter().collect();
                    fields.sort_unstable_by(|(a, _), (b, _)| a.cmp(b));
                    write_fields(output, fields.into_iter(), sorted);
                } else {
                    write_fields(output, fields.iter(), sorted);
                }
                output.push('}');
            }
        }
    }
}

fn unicode_text(data: &[u8]) -> Result<Cow<'_, str>> {
    let (data, width, little_endian) = match data {
        [0xff, 0xfe, 0, 0, rest @ ..] => (rest, 4, true),
        [0, 0, 0xfe, 0xff, rest @ ..] => (rest, 4, false),
        [0xff, 0xfe, rest @ ..] => (rest, 2, true),
        [0xfe, 0xff, rest @ ..] => (rest, 2, false),
        [0, 0, 0, _, ..] => (data, 4, false),
        [_, 0, 0, 0, ..] => (data, 4, true),
        [0, _, ..] => (data, 2, false),
        [_, 0, ..] => (data, 2, true),
        _ => {
            let utf8 = data.strip_prefix(b"\xef\xbb\xbf").unwrap_or(data);
            return Ok(Cow::Borrowed(std::str::from_utf8(utf8)?));
        }
    };
    if data.len() % width != 0 {
        return Err("truncated Unicode code unit".into());
    }
    let text = if width == 2 {
        let units = data.chunks_exact(2).map(|chunk| {
            let word = [chunk[0], chunk[1]];
            if little_endian {
                u16::from_le_bytes(word)
            } else {
                u16::from_be_bytes(word)
            }
        });
        char::decode_utf16(units).collect::<std::result::Result<String, _>>()?
    } else {
        data.chunks_exact(4)
            .map(|chunk| {
                let word = [chunk[0], chunk[1], chunk[2], chunk[3]];
                let unit = if little_endian {
                    u32::from_le_bytes(word)
                } else {
                    u32::from_be_bytes(word)
                };
                char::from_u32(unit).ok_or("invalid UTF-32 code point")
            })
            .collect::<std::result::Result<String, _>>()?
    };
    Ok(Cow::Owned(text))
}

impl PartialEq for Json {
    fn eq(&self, other: &Self) -> bool {
        use Json::*;
        match (self, other) {
            (Null, Null) => true,
            (String(a), String(b)) | (Integer(a), Integer(b)) => a == b,
            (Float(a), Float(b)) => a == b,
            (Bool(a), Bool(b)) => a == b,
            (Bool(b), Integer(n)) | (Integer(n), Bool(b)) => n == if *b { "1" } else { "0" },
            (Bool(b), Float(n)) | (Float(n), Bool(b)) => f64::from(*b) == *n,
            (Integer(a), Float(b)) | (Float(b), Integer(a)) => {
                b.is_finite()
                    && b.fract() == 0.0
                    && a == &if *b == 0.0 {
                        "0".to_owned()
                    } else {
                        format!("{b:.0}")
                    }
            }
            (Array(a), Array(b)) => a == b,
            (Object(a), Object(b)) => {
                a.len() == b.len() && a.iter().all(|(key, value)| other.get(key) == Some(value))
            }
            _ => false,
        }
    }
}

fn write_fields<'a>(
    output: &mut String,
    fields: impl Iterator<Item = &'a (String, Json)>,
    sorted: bool,
) {
    for (index, (key, value)) in fields.enumerate() {
        if index != 0 {
            output.push(',');
        }
        output.push_str(&serde_json::to_string(key).expect("key serialization"));
        output.push(':');
        value.write(output, sorted);
    }
}

fn write_float(output: &mut String, value: f64) {
    if value.is_infinite() {
        output.push_str(if value.is_sign_negative() {
            "-Infinity"
        } else {
            "Infinity"
        });
        return;
    }
    // Serde's shortest-roundtrip formatter rounds halfway cases to even, as Python does.
    let rendered = serde_json::to_string(&value).expect("finite number serialization");
    if let Some((mantissa, exponent)) = rendered.split_once('e') {
        let exponent: i32 = exponent.parse().expect("binary64 exponent");
        write!(output, "{mantissa}e{exponent:+03}").expect("string formatting");
    } else if let Some(fraction) = rendered.trim_start_matches('-').strip_prefix("0.0000") {
        // Python switches to exponent notation one decade before serde_json.
        let significant = fraction.trim_start_matches('0');
        let exponent = -5 - (fraction.len() - significant.len()) as i32;
        if value.is_sign_negative() {
            output.push('-');
        }
        let (first, rest) = significant.split_at(1);
        output.push_str(first);
        if !rest.is_empty() {
            output.push('.');
            output.push_str(rest);
        }
        write!(output, "e{exponent:+03}").expect("string formatting");
    } else {
        output.push_str(&rendered);
    }
}

pub(super) fn ascii_json(encoded: &str) -> Cow<'_, str> {
    // A JSON string was already quoted by serde. Python ensure_ascii also escapes DEL.
    if encoded.bytes().all(|byte| byte < 0x7f) {
        return Cow::Borrowed(encoded);
    }
    let mut output = String::with_capacity(encoded.len());
    for unit in encoded.encode_utf16() {
        if unit < 0x7f {
            output.push(char::from(unit as u8));
        } else {
            write!(output, "\\u{unit:04x}").expect("string formatting");
        }
    }
    Cow::Owned(output)
}
