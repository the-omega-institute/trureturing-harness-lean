//! Generation checkpoint receipts may cover only part of the requested graph.
use crate::publication_policy::equal_bytes;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost,verus_spec(end => ensures
    end.is_some() == (size > 0 && 0 < length && start + length <= size && size <= 1610612736),
    end.is_some() ==> end.unwrap() == start + length
))]
fn extent(start: u64, length: u64, size: u64) -> Option<u64> {
    if size > 1610612736 || start >= size || length == 0 || length > size - start {
        None
    } else {
        Some(start + length)
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (prior <= start)
))]
fn disjoint(prior: u64, start: u64) -> bool {
    prior <= start
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (repository && dev && publisher && (manual || scheduled) && source@==advertised@)
))]
fn trusted(
    repository: bool,
    dev: bool,
    publisher: bool,
    manual: bool,
    scheduled: bool,
    source: &[u8],
    advertised: &[u8],
) -> bool {
    repository && dev && publisher && (manual || scheduled) && equal_bytes(source, advertised)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::publication_policy::lowercase_hex;
    use serde::{
        Deserialize, Deserializer,
        de::{self, MapAccess, SeqAccess, Visitor},
    };
    use serde_json::{Map, Value, json};
    use sha2::{Digest, Sha256};
    use std::{
        collections::{BTreeMap, BTreeSet},
        error::Error,
        fmt,
    };
    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    const LIMIT: u64 = 128 * 1024 * 1024;

    // serde_json::Value alone keeps the last duplicate. Enforce uniqueness
    // even in extension objects that are not used by this reader.
    struct Unique(Value);
    impl<'de> Deserialize<'de> for Unique {
        fn deserialize<D: Deserializer<'de>>(d: D) -> std::result::Result<Self, D::Error> {
            d.deserialize_any(Reader).map(Self)
        }
    }
    struct Reader;
    impl<'de> Visitor<'de> for Reader {
        type Value = Value;
        fn expecting(&self, f: &mut fmt::Formatter) -> fmt::Result {
            f.write_str("a unique-key JSON value")
        }
        fn visit_map<M: MapAccess<'de>>(self, mut m: M) -> std::result::Result<Value, M::Error> {
            let mut v = Map::new();
            while let Some(key) = m.next_key::<String>()? {
                if v.contains_key(&key) {
                    return Err(de::Error::custom("duplicate index field"));
                }
                v.insert(key, m.next_value::<Unique>()?.0);
            }
            Ok(Value::Object(v))
        }
        fn visit_seq<S: SeqAccess<'de>>(self, mut s: S) -> std::result::Result<Value, S::Error> {
            let mut v = Vec::new();
            while let Some(x) = s.next_element::<Unique>()? {
                v.push(x.0)
            }
            Ok(Value::Array(v))
        }
        fn visit_str<E: de::Error>(self, s: &str) -> std::result::Result<Value, E> {
            Ok(json!(s))
        }
        fn visit_u64<E: de::Error>(self, n: u64) -> std::result::Result<Value, E> {
            Ok(json!(n))
        }
        fn visit_i64<E: de::Error>(self, n: i64) -> std::result::Result<Value, E> {
            Ok(json!(n))
        }
        fn visit_f64<E: de::Error>(self, n: f64) -> std::result::Result<Value, E> {
            Ok(json!(n))
        }
        fn visit_bool<E: de::Error>(self, b: bool) -> std::result::Result<Value, E> {
            Ok(json!(b))
        }
        fn visit_unit<E: de::Error>(self) -> std::result::Result<Value, E> {
            Ok(Value::Null)
        }
    }

    fn digest(v: &Value) -> Option<&str> {
        v.as_str().filter(|s| lowercase_hex(s.as_bytes(), 64))
    }
    fn strings(v: &Value) -> Option<Vec<&str>> {
        v.as_array()?.iter().map(Value::as_str).collect()
    }
    enum Inventory<'a> {
        Keys(Vec<&'a str>),
        Conflict,
    }
    fn inventory(index: &Value) -> Option<Inventory<'_>> {
        if !lowercase_hex(index["source"].as_str()?.as_bytes(), 40)
            || index
                .get("schema")
                .is_some_and(|s| s != "lean-cache-generation-v1")
        {
            return None;
        }
        let rows = index["targets"].as_object()?;
        let volumes = index["volumes"].as_object()?;
        let mut ranges = BTreeMap::<&str, Vec<(u64, u64)>>::new();
        let mut owners = BTreeSet::new();
        let mut contents = BTreeMap::new();
        let mut graph = BTreeMap::new();
        let mut keys = Vec::new();
        for (name, row) in rows {
            let key = digest(&row["key"])?;
            let volume = digest(&row["volume"])?;
            let sha = digest(&row["sha256"])?;
            let offset = row["offset"].as_u64()?;
            let length = row["bytes"].as_u64()?;
            let end = extent(offset, length, volumes.get(volume)?.as_u64()?)?;
            let deps = strings(&row["deps"])?;
            let mut paths = strings(&row["paths"])?;
            if name.is_empty()
                || paths.is_empty()
                || deps.iter().collect::<BTreeSet<_>>().len() != deps.len()
            {
                return None;
            }
            paths.sort_unstable();
            let content = (sha, length, paths.clone());
            if contents.get(key).is_some_and(|prior| prior != &content) {
                return Some(Inventory::Conflict);
            }
            contents.insert(key, content);
            for p in paths {
                if p.split('/').any(|part| matches!(part, "" | "." | "..")) || !owners.insert(p) {
                    return None;
                }
            }
            ranges.entry(volume).or_default().push((offset, end));
            keys.push(key);
            // External dependencies can be supplied by another receipt.
            graph.insert(
                name.clone(),
                deps.into_iter()
                    .filter(|d| rows.contains_key(*d))
                    .map(str::to_owned)
                    .collect(),
            );
        }
        for path in &owners {
            if path
                .match_indices('/')
                .any(|(i, _)| owners.contains(&path[..i]))
            {
                return None;
            }
        }
        if ranges.len() != volumes.len() {
            return None;
        }
        for frames in ranges.values_mut() {
            frames.sort_unstable();
            if frames.windows(2).any(|w| !disjoint(w[0].1, w[1].0)) {
                return None;
            }
        }
        crate::compiler_keys::runtime::dependency_order(&graph).ok()?;
        keys.sort_unstable();
        Some(Inventory::Keys(keys))
    }
    fn valid_id(v: &Value) -> Result<&str> {
        v.as_str()
            .filter(|x| {
                !x.is_empty() && !x.starts_with('0') && x.bytes().all(|c| c.is_ascii_digit())
            })
            .ok_or_else(|| "invalid checkpoint producer".into())
    }
    pub(crate) fn read_index(
        meta: &Value,
        bytes: &[u8],
        lookup: impl FnOnce(&str, &str) -> Result<Value>,
    ) -> Result<Option<Value>> {
        if bytes.len() as u64 > LIMIT
            || digest(&meta["digest"]) != Some(format!("{:x}", Sha256::digest(bytes)).as_str())
        {
            return Ok(None);
        }
        let Ok(Unique(index)) = serde_json::from_slice(bytes) else {
            return Ok(None);
        };
        let keys = match inventory(&index) {
            None => return Ok(None),
            Some(Inventory::Conflict) => {
                return Err("conflicting artifacts for one input key".into());
            }
            Some(Inventory::Keys(keys)) => keys,
        };
        let Some(mut advertised) = strings(&meta["advertised"]) else {
            return Ok(None);
        };
        advertised.sort_unstable();
        if advertised.is_empty() || advertised != keys {
            return Ok(None);
        }
        let producer = &index["producer"];
        let run = lookup(valid_id(&producer["run"])?, valid_id(&producer["attempt"])?)?;
        if !trusted(
            run["repository"]["full_name"] == "the-omega-institute/trureturing",
            run["head_branch"] == "dev",
            run["path"] == ".github/workflows/cache-release-publish.yml",
            run["event"] == "workflow_dispatch",
            run["event"] == "schedule",
            index["source"].as_str().ok_or("missing source")?.as_bytes(),
            meta["source"]
                .as_str()
                .ok_or("missing advertised source")?
                .as_bytes(),
        ) {
            return Err("untrusted checkpoint producer".into());
        }
        Ok(Some(index))
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn receipt_distinguishes_invalid_data_from_conflicting_or_untrusted_inputs() {
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};

    let volume = "5".repeat(64);
    let key = "1".repeat(64);
    let other = "2".repeat(64);
    let source = "b".repeat(40);
    let original = json!({"producer":{"run":"1","attempt":"2"},"source":source,"volumes":{(volume.clone()):8},
        "targets":{"A":{"key":key,"deps":["Unavailable"],"paths":["A"],"volume":volume,"sha256":"a".repeat(64),"bytes":4,"offset":0},
        "B":{"key":other,"deps":["A"],"paths":["B"],"volume":volume,"sha256":"b".repeat(64),"bytes":4,"offset":4}}});
    let producer = json!({"repository":{"full_name":"the-omega-institute/trureturing"},
        "event":"schedule","head_branch":"dev","path":".github/workflows/cache-release-publish.yml"});
    let check = |bytes: String, publisher: &Value| {
        let meta = json!({"digest":format!("{:x}", Sha256::digest(bytes.as_bytes())),
            "source":source,"advertised":[other,key]});
        runtime::read_index(&meta, bytes.as_bytes(), |run, attempt| {
            assert_eq!((run, attempt), ("1", "2"));
            Ok(publisher.clone())
        })
    };
    assert_eq!(
        check(original.to_string(), &producer).unwrap().as_ref(),
        Some(&original)
    );
    let duplicated = original
        .to_string()
        .replace(r#""offset":0"#, r#""offset":0,"offset":0"#);
    assert!(check(duplicated, &producer).unwrap().is_none());
    for (field, bad) in [
        ("bytes", json!(u64::MAX)),
        ("offset", json!(3)),
        ("deps", json!(["B"])),
        ("paths", json!(["A/B"])),
    ] {
        let mut input = original.clone();
        input["targets"]["B"][field] = bad;
        assert!(check(input.to_string(), &producer).unwrap().is_none());
    }
    let mut conflict = original.clone();
    conflict["targets"]["B"]["key"] = json!(key);
    assert_eq!(
        check(conflict.to_string(), &producer)
            .unwrap_err()
            .to_string(),
        "conflicting artifacts for one input key"
    );
    let mut invalid = producer;
    invalid["head_branch"] = json!("feature");
    assert_eq!(
        check(original.to_string(), &invalid)
            .unwrap_err()
            .to_string(),
        "untrusted checkpoint producer"
    );
}
