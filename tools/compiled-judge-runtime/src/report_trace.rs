use crate::{inputs, policy};
use serde::de::{Deserialize, Deserializer, Error as _, MapAccess, SeqAccess, Visitor};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::fs;
use std::path::PathBuf;

type Result<T> = std::result::Result<T, Box<dyn Error>>;
type Names = BTreeSet<String>;
type Hashes = BTreeMap<String, String>;

// A plain JSON Value would discard repeated keys, including keys in nested diagnostics.
struct Unique(Value);

impl<'de> Deserialize<'de> for Unique {
    fn deserialize<D: Deserializer<'de>>(d: D) -> std::result::Result<Self, D::Error> {
        d.deserialize_any(TraceVisitor)
    }
}

struct TraceVisitor;

impl<'de> Visitor<'de> for TraceVisitor {
    type Value = Unique;
    fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.write_str("JSON with unique object keys")
    }
    fn visit_bool<E>(self, v: bool) -> std::result::Result<Unique, E> {
        Ok(Unique(v.into()))
    }
    fn visit_i64<E>(self, v: i64) -> std::result::Result<Unique, E> {
        Ok(Unique(v.into()))
    }
    fn visit_u64<E>(self, v: u64) -> std::result::Result<Unique, E> {
        Ok(Unique(v.into()))
    }
    fn visit_f64<E>(self, v: f64) -> std::result::Result<Unique, E> {
        Ok(Unique(v.into()))
    }
    fn visit_str<E>(self, v: &str) -> std::result::Result<Unique, E> {
        Ok(Unique(v.into()))
    }
    fn visit_unit<E>(self) -> std::result::Result<Unique, E> {
        Ok(Unique(Value::Null))
    }
    fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> std::result::Result<Unique, A::Error> {
        let mut items = vec![];
        while let Some(Unique(v)) = seq.next_element()? {
            items.push(v);
        }
        Ok(Unique(Value::Array(items)))
    }
    fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> std::result::Result<Unique, A::Error> {
        let mut rows = serde_json::Map::new();
        while let Some((key, Unique(v))) = map.next_entry()? {
            if rows.insert(key, v).is_some() {
                return Err(A::Error::custom("duplicate trace key"));
            }
        }
        Ok(Unique(Value::Object(rows)))
    }
}

pub fn inspect(request: Value) -> Result<Value> {
    let (stage, root, names, trusted): (PathBuf, PathBuf, Names, bool) =
        serde_json::from_value(request)?;
    let mut hashes = Hashes::new();
    let mut local = Vec::new();
    let mut invalid = Names::new();
    let directory = root.join("lean-inspector/modules");
    if root.is_symlink() || root.join("lean-inspector").is_symlink() || directory.is_symlink() {
        return Err("unsafe trace directory".into());
    }
    for name in names {
        if !inputs::report_name(&name) {
            return Err("invalid trace name".into());
        }
        let trace = format!("{name}.zip.trace");
        let path = directory.join(&trace);
        if path.is_symlink() {
            return Err("unsafe trace".into());
        }
        let exists = path.is_file();
        if trusted && !exists {
            continue;
        }
        let staged = stage.join("lean-inspector/modules");
        let bytes = fs::read(staged.join(&trace))?;
        let Unique(published) = serde_json::from_slice(&bytes)?;
        let dep = published["depHash"]
            .as_str()
            .ok_or("invalid dependency hash")?;
        if !trusted {
            let hash = published["outputs"]
                .as_str()
                .and_then(|v| v.strip_suffix(".zip"))
                .ok_or("invalid trace output")?;
            if !policy::lake_hash(hash.as_bytes())
                || !policy::lake_hash(dep.as_bytes())
                || hash.as_bytes() != fs::read(staged.join(format!("{name}.zip.hash")))?
            {
                return Err("invalid Lake report hash".into());
            }
            hashes.insert(name.clone(), hash.to_owned());
        }
        if exists {
            let live = fs::read(path)?;
            if !trusted || live != bytes {
                local.push(name.clone());
            }
            if !serde_json::from_slice::<Unique>(&live).is_ok_and(|Unique(row)| {
                row.is_object()
                    && ["schemaVersion", "depHash", "outputs"]
                        .iter()
                        .all(|k| row[*k] == published[*k])
            }) {
                invalid.insert(name);
            }
        }
    }
    Ok(json!([hashes, local, invalid]))
}

pub fn verify(request: Value) -> Result<Value> {
    let (expected, local, mut invalid, readings): (Hashes, Vec<String>, Names, Vec<String>) =
        serde_json::from_value(request)?;
    if readings.len() != expected.len() + local.len()
        || !expected.values().eq(readings.iter().take(expected.len()))
    {
        return Err("Lake artifact hash mismatch".into());
    }
    for (name, status) in local
        .into_iter()
        .zip(readings.into_iter().skip(expected.len()))
    {
        if status != "valid" {
            invalid.insert(name);
        }
    }
    Ok(json!(invalid))
}
