//! Lake 4.35 trace data used to bootstrap the local workspace reader.
#![cfg(not(verus_keep_ghost))]

use crate::receipt::Result;
use serde::de::{self, Deserialize, Deserializer, MapAccess, SeqAccess, Visitor};
use serde_json::{json, Map, Value};
use std::fmt;

const M: u64 = 0xc6a4a7935bd1e995;

// The same ordered Lake.Hash.nil and lean_uint64_mix_hash fold as
// compiler-cache/src/compiler_imports.rs, independent of archive selection.
pub(crate) fn fold(parts: impl IntoIterator<Item = u64>) -> u64 {
    parts.into_iter().fold(0x6bb, |h, item| {
        let k = item.wrapping_mul(M);
        (h ^ k ^ (k >> 47) ^ M).wrapping_mul(M)
    })
}

/// Match the pinned runtime's little-endian MurmurHash64A with seed 11,
/// followed by Lake.Hash.ofByteArray. No workspace code runs before this.
pub(crate) fn bootstrap(data: &[u8]) -> String {
    let mut h = 11 ^ (data.len() as u64).wrapping_mul(M);
    let mut words = data.chunks_exact(8);
    for bytes in &mut words {
        let k = u64::from_le_bytes(bytes.try_into().unwrap()).wrapping_mul(M);
        h = (h ^ (k ^ (k >> 47)).wrapping_mul(M)).wrapping_mul(M);
    }
    let tail = words.remainder();
    if !tail.is_empty() {
        let mut rest = [0; 8];
        rest[..tail.len()].copy_from_slice(tail);
        h = (h ^ u64::from_le_bytes(rest)).wrapping_mul(M);
    }
    h = (h ^ (h >> 47)).wrapping_mul(M);
    format!("{:016x}", fold([h ^ (h >> 47)]))
}

pub(crate) fn valid_hash(s: &str) -> bool {
    crate::policy::lake_hash(s.as_bytes())
}

fn tree_hash(tree: &Value) -> Result<u64> {
    let nodes = tree.as_array().ok_or("expected a Lake input tree")?;
    let mut parts = Vec::with_capacity(nodes.len());
    for node in nodes {
        let Some([Value::String(_), child]) = node.as_array().map(Vec::as_slice) else {
            return Err("invalid Lake trace pair".into());
        };
        parts.push(match child {
            Value::String(hash) if valid_hash(hash) => u64::from_str_radix(hash, 16)?,
            _ => tree_hash(child)?,
        });
    }
    Ok(fold(parts))
}

pub(crate) fn input_hash(tree: &Value) -> Result<String> {
    Ok(format!("{:016x}", tree_hash(tree)?))
}

pub(crate) fn metadata(bytes: &[u8], compiler: bool) -> Result<Value> {
    let mut value = parse(bytes)?;
    let obj = value.as_object_mut().ok_or("expected Lake metadata")?;
    // Lake ltar omits compiler inputs and may omit an empty build log.
    if compiler
        && obj.len() == 3 + usize::from(obj.contains_key("log"))
        && ["depHash", "outputs", "schemaVersion"]
            .iter()
            .all(|k| obj.contains_key(*k))
    {
        obj.insert("synthetic".into(), Value::Bool(true));
        obj.insert("inputs".into(), json!([]));
        obj.entry("log").or_insert_with(|| json!([]));
    }
    if obj.len() != 6
        || !obj.contains_key("outputs")
        || value["schemaVersion"] != "2025-09-10"
        || !value["log"].is_array()
        || !value["depHash"].as_str().is_some_and(valid_hash)
    {
        return Err("invalid Lake build metadata".into());
    }
    let inputs = value["inputs"]
        .as_array()
        .ok_or("missing Lake input tree")?;
    match value["synthetic"].as_bool() {
        Some(true) if inputs.is_empty() => (),
        Some(false) if !inputs.is_empty() && value["depHash"] == input_hash(&value["inputs"])? => {
            ()
        }
        _ => return Err("inconsistent Lake dependency trace".into()),
    }
    Ok(value)
}

pub(crate) fn parse(bytes: &[u8]) -> Result<Value> {
    Ok(
        serde_json::from_slice::<Unique>(bytes.strip_prefix(&[0xef, 0xbb, 0xbf]).unwrap_or(bytes))?
            .0,
    )
}

// Reuse the recursive unique-key decoder from compiler-cache/src/sparse_manifest.rs.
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn workspace_reader_byte_order_and_trailing_bytes() {
        let data: Vec<u8> = (0..16).collect();
        for (len, expected) in [
            (0, "21c42906adea99f5"),
            (1, "0a3709df87e5625c"),
            (7, "725dd4843e484a54"),
            (8, "930573a54016898a"),
            (9, "45f8d19fb1c07657"),
            (15, "3b0d0f52b73a4042"),
            (16, "53dbe9afa39431d9"),
        ] {
            assert_eq!(bootstrap(&data[..len]), expected);
        }
    }

    #[test]
    fn ordered_dependency_evidence_and_compiler_only_short_form() {
        let mut trace = json!({
            "inputs":[["source","0000000000000001"],["more",[["object","0000000000000002"]]]],
            "depHash":"af1f696345ec91ee", "schemaVersion":"2025-09-10",
            "log":[], "synthetic":false, "outputs":"0000000000000003"
        });
        assert_eq!(
            metadata(trace.to_string().as_bytes(), false).unwrap(),
            trace
        );
        trace["inputs"].as_array_mut().unwrap().reverse();
        assert!(metadata(trace.to_string().as_bytes(), false).is_err());
        trace["synthetic"] = json!(true);
        assert!(metadata(trace.to_string().as_bytes(), false).is_err());
        for key in ["inputs", "synthetic", "log"] {
            trace.as_object_mut().unwrap().remove(key);
        }
        let compact = trace.to_string();
        assert!(metadata(compact.as_bytes(), false).is_err());
        assert_eq!(
            metadata(compact.as_bytes(), true).unwrap()["synthetic"],
            true
        );
        assert!(parse(br#"{"log":[{"a":1,"\u0061":2}]}"#).is_err());
        assert!(parse(br#"{}{}"#).is_err());
        assert!(input_hash(&json!([["label", "000000000000000A"]])).is_err());
        assert!(input_hash(&json!([[42, "000000000000000a"]])).is_err());
    }
}
