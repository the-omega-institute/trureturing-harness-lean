//! Bind the physical compiler layout to concrete outputs of the dependency graph.
use crate::publication_policy::{equal_bytes, lowercase_hex};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok ==> size > 0 && id@.len()==64 && digest@.len()==64,
    ok ==> forall|i:int| 0<=i<64 ==>
        (('0' as u8) <= (#[trigger] id@[i]) <= ('9' as u8) || ('a' as u8) <= id@[i] <= ('f' as u8)),
    ok ==> forall|i:int| 0<=i<64 ==>
        (('0' as u8) <= (#[trigger] digest@[i]) <= ('9' as u8) || ('a' as u8) <= digest@[i] <= ('f' as u8))
))]
fn address(id: &[u8], digest: &[u8], size: u64) -> bool {
    size > 0 && lowercase_hex(id, 64) && lowercase_hex(digest, 64)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (expected@ == actual@ && complete && members>0)
))]
fn usable_origin(expected: &[u8], actual: &[u8], complete: bool, members: usize) -> bool {
    complete && members > 0 && equal_bytes(expected, actual)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (known && !duplicate && selected==required)
))]
fn ready(known: bool, duplicate: bool, selected: usize, required: usize) -> bool {
    known && !duplicate && selected == required
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (regular && named && size>0 && size<=134217728)
))]
fn manifest_allowed(regular: bool, named: bool, size: u64) -> bool {
    regular && named && size > 0 && size <= 134217728
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures ok == (remaining < prior)))]
fn contributes(prior: usize, remaining: usize) -> bool {
    remaining < prior
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::staged_compiler::runtime::fingerprint;
    use serde_json::{Map, Value, json};
    use std::collections::{BTreeMap, BTreeSet, VecDeque};
    use std::io::Read;

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    type Rows = Map<String, Value>;
    pub(crate) type Selected = BTreeMap<String, (String, String)>;
    type Inventory = BTreeMap<String, String>;

    fn field<'a>(row: &'a Value, key: &str) -> Result<&'a str> {
        row[key]
            .as_str()
            .ok_or_else(|| format!("invalid compiler {key}").into())
    }
    fn strings(v: &Value) -> Result<Vec<&str>> {
        v.as_array()
            .ok_or("missing compiler members")?
            .iter()
            .map(|s| s.as_str().ok_or_else(|| "invalid compiler member".into()))
            .collect()
    }
    fn units(plan: &Value) -> Result<&Rows> {
        plan["compiler_dag"]["units"]
            .as_object()
            .ok_or_else(|| "invalid compiler units".into())
    }
    pub fn inventory(entries: &Value) -> Result<Inventory> {
        let mut cache = BTreeMap::new();
        for row in entries
            .as_array()
            .ok_or("invalid compiler cache inventory")?
        {
            let id = field(row, "id")?;
            let digest = field(row, "sha256")?;
            if !address(
                id.as_bytes(),
                digest.as_bytes(),
                row["bytes"].as_u64().unwrap_or(0),
            ) {
                return Err("invalid compiler cache address".into());
            }
            cache
                .entry(id.to_string())
                .or_insert_with(|| digest.to_string());
        }
        Ok(cache)
    }

    // Only a complete set for the same cache ID, digest and archive size
    // represents one compiler output. Combining alternatives is unsound.
    #[derive(Default)]
    pub struct Physical(
        BTreeMap<String, BTreeMap<String, BTreeMap<(String, u64), BTreeSet<String>>>>,
    );
    impl Physical {
        fn select<'a>(&'a self, key: &str, id: &str, members: &[&str]) -> Option<&'a String> {
            let (actual, outputs) = self.0.get(key)?.get_key_value(id)?;
            outputs.iter().find_map(|((digest, _), present)| {
                usable_origin(
                    id.as_bytes(),
                    actual.as_bytes(),
                    members.iter().all(|m| present.contains(*m)),
                    members.len(),
                )
                .then_some(digest)
            })
        }
    }
    pub fn select(plan: &Value, cache: &Inventory, physical: &Physical) -> Result<Selected> {
        let units = units(plan)?;
        let mut remaining = BTreeMap::new();
        let mut reverse: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
        let mut queue = VecDeque::new();
        for (key, unit) in units {
            let deps = strings(&unit["deps"])?;
            let mut unique = BTreeSet::new();
            for dep in &deps {
                if !units.contains_key(*dep) || !unique.insert(*dep) {
                    return Err("invalid compiler dependency".into());
                }
                reverse.entry(*dep).or_default().push(key);
            }
            if deps.is_empty() {
                queue.push_back(key.as_str());
            }
            remaining.insert(key.as_str(), deps.len());
        }
        let mut selected = Selected::new();
        let mut visited = 0;
        while let Some(key) = queue.pop_front() {
            visited += 1;
            let unit = &units[key];
            let mut deps = strings(&unit["deps"])?;
            deps.sort_unstable();
            let parents: Vec<_> = deps
                .iter()
                .filter_map(|d| selected.get(*d).map(|(id, digest)| json!([d, id, digest])))
                .collect();
            if ready(
                units.contains_key(key),
                selected.contains_key(key),
                parents.len(),
                deps.len(),
            ) {
                let id = if unit.get("context").is_some() {
                    fingerprint(&json!(["lean-compiler-checkpoint-v3", key, parents]))?
                } else {
                    key.to_owned()
                };
                let members = strings(&unit["members"])?;
                if let Some(sha) = physical
                    .select(key, &id, &members)
                    .or_else(|| cache.get(&id))
                {
                    selected.insert(key.to_owned(), (id, sha.clone()));
                }
            }
            for child in reverse.get(key).into_iter().flatten() {
                let count = remaining.get_mut(child).ok_or("unknown dependent")?;
                *count -= 1;
                if *count == 0 {
                    queue.push_back(child);
                }
            }
        }
        if visited != units.len() {
            return Err("compiler dependency cycle".into());
        }
        Ok(selected)
    }

    fn seed<'a>(plan: &'a Value, name: &str) -> Result<&'a str> {
        let seeds = &plan["compiler_dag"]["seeds"];
        let key = field(&seeds["owners"], name)?;
        let sha = field(&seeds["rows"][key], "sha256")?;
        if !lowercase_hex(sha.as_bytes(), 64) {
            return Err("invalid compiler seed digest".into());
        }
        Ok(sha)
    }
    fn bind(row: &mut Value, outputs: &BTreeMap<&str, &str>) -> Result<()> {
        let inputs: Vec<_> = outputs.iter().collect();
        let assembly = fingerprint(&json!([field(row, "fingerprint")?, inputs]))?;
        let id = fingerprint(&json!([field(row, "key")?, assembly]))?;
        row["asset"] = json!(format!("compiler-shard-{id}.tar.gz"));
        row["assembly"] = json!(assembly);
        Ok(())
    }
    pub fn assembled(plan: &Value, selected: &Selected) -> Result<Value> {
        assembly_rows(plan, selected, false)
    }
    pub(crate) fn assembly_rows(plan: &Value, selected: &Selected, partial: bool) -> Result<Value> {
        let mut owners = BTreeMap::new();
        for (key, unit) in units(plan)? {
            for name in strings(&unit["members"])? {
                if owners.insert(name, key).is_some() {
                    return Err("duplicate compiler unit member".into());
                }
            }
        }
        let mut rows = Map::new();
        'group: for (group, shard) in plan["shards"]
            .as_object()
            .ok_or("missing compiler shards")?
        {
            if let Some(row) = plan["inherited"].get(group) {
                rows.insert(group.clone(), row.clone());
                continue;
            }
            let mut inputs = BTreeMap::new();
            for name in strings(&shard["members"])? {
                let digest = match owners.get(name) {
                    Some(key) if partial && !selected.contains_key(*key) => continue 'group,
                    Some(key) => selected
                        .get(*key)
                        .ok_or_else(|| format!("missing selected compiler unit {key}"))?
                        .1
                        .as_str(),
                    None => seed(plan, name)?,
                };
                if inputs.insert(name, digest).is_some() {
                    return Err("duplicate assembly member".into());
                }
            }
            let mut row = shard.clone();
            bind(&mut row, &inputs)?;
            rows.insert(group.clone(), row);
        }
        Ok(Value::Object(rows))
    }

    pub fn origin(input: impl Read) -> Result<Value> {
        const LIMIT: u64 = 128 * 1024 * 1024;
        let gzip = flate2::read::GzDecoder::new(input.take(LIMIT));
        let mut archive = tar::Archive::new(gzip.take(LIMIT + 512));
        let mut entries = archive.entries()?.raw(true);
        let mut first = entries.next().ok_or("missing compiler manifest")??;
        let header = first.header();
        let size = header.size()?;
        if !manifest_allowed(
            header.entry_type().is_file(),
            header.path_bytes().as_ref() == b"shard-members.json",
            size,
        ) {
            return Err("invalid physical compiler member manifest".into());
        }
        let mut bytes = Vec::new();
        if first.read_to_end(&mut bytes)? as u64 != size {
            return Err("incomplete physical compiler member manifest".into());
        }
        let members: Rows = serde_json::from_slice(&bytes)?;
        let mut names = members.keys().collect::<Vec<_>>();
        names.sort_unstable();
        let first = names.first().ok_or("empty compiler manifest")?;
        let mut origin = members[*first]["compiler_assembly"].clone();
        if !origin.is_object() {
            return Err("missing compiler assembly".into());
        }
        origin["members"] = json!(names);
        Ok(origin)
    }

    impl Physical {
        pub fn add(&mut self, plan: &Value, origin: &Value, asset: &str) -> Result<Value> {
            let group = field(origin, "group")?;
            if !group.split('.').all(|p| {
                !p.is_empty()
                    && p.bytes()
                        .all(|c| c.is_ascii_alphanumeric() || c == b'_' || c == b'-')
            }) {
                return Err("invalid physical group name".into());
            }
            let members = strings(&origin["members"])?;
            if members.is_empty() || members.windows(2).any(|m| m[0] >= m[1]) {
                return Err("invalid physical compiler members".into());
            }
            let keys = members
                .iter()
                .map(|name| Ok(json!([name, field(&plan["targets"][*name], "key")?])))
                .collect::<Result<Vec<_>>>()?;
            let fp = fingerprint(&json!([
                [plan["schema"], "compiler"],
                plan["mathlib"],
                keys
            ]))?;
            let mut outputs = BTreeMap::new();
            let mut remaining: BTreeSet<&str> = members.iter().copied().collect();
            let mut claims = Vec::new();
            for (key, row) in origin["origins"]
                .as_object()
                .ok_or("missing compiler origins")?
            {
                let unit = units(plan)?.get(key).ok_or("unknown compiler unit")?;
                let [Value::String(id), Value::String(sha), length] =
                    row.as_array().ok_or("invalid origin receipt")?.as_slice()
                else {
                    return Err("invalid origin receipt".into());
                };
                let size = length.as_u64().unwrap_or(0);
                if !address(id.as_bytes(), sha.as_bytes(), size) {
                    return Err("invalid compiler unit address".into());
                }
                let mut seen = Vec::new();
                for name in strings(&unit["members"])? {
                    if remaining.remove(name) {
                        outputs.insert(name, sha.as_str());
                        seen.push(name.to_owned());
                    }
                }
                if seen.is_empty() {
                    return Err("unrelated compiler origin".into());
                }
                claims.push((key, id, sha, size, seen));
            }
            for name in remaining {
                outputs.insert(name, seed(plan, name)?);
            }
            let key = format!("{}-{group}.tar.gz", field(plan, "mathlib_version")?);
            if key.chars().count() > 512 {
                return Err("compiler key too long".into());
            }
            let mut descriptor = json!({"key":key,"fingerprint":fp});
            bind(&mut descriptor, &outputs)?;
            if descriptor["asset"] != asset {
                return Err("physical checkpoint differs from selected outputs".into());
            }
            for (key, id, sha, size, seen) in claims {
                self.0
                    .entry(key.clone())
                    .or_default()
                    .entry(id.clone())
                    .or_default()
                    .entry((sha.clone(), size))
                    .or_default()
                    .extend(seen);
            }
            descriptor["members"] = origin["members"].clone();
            descriptor["artifact_kind"] = json!("compiler");
            descriptor["group"] = json!(group);
            descriptor["origins"] = origin["origins"].clone();
            Ok(descriptor)
        }
    }

    pub(crate) fn unit_row(key: &str, unit: &Value) -> Result<Value> {
        let asset = format!("compiler-unit-{key}.tar.gz");
        let mut members = strings(&unit["members"])?;
        members.sort_unstable();
        Ok(
            json!({"key":asset,"asset":asset,"members":members,"fingerprint":key,"artifact_kind":"compiler"}),
        )
    }

    // Recover the complete, ordered ownership list for the selected address.
    // Two compressed alternatives cannot jointly cover one logical unit.
    pub(crate) fn complete_rows(
        plan: &Value,
        selected: &Selected,
        cache: &Value,
        parts: &[Value],
    ) -> Result<Value> {
        let mut sizes = BTreeMap::new();
        for entry in cache.as_array().ok_or("missing unit inventory")? {
            sizes.entry(field(entry, "id")?).or_insert(&entry["bytes"]);
        }
        let mut owners = BTreeMap::<&str, BTreeMap<u64, Vec<&Value>>>::new();
        for row in parts {
            for (key, address) in row["origins"]
                .as_object()
                .ok_or("missing physical origins")?
            {
                let Some((id, sha)) = selected.get(key) else {
                    continue;
                };
                if address[0] == *id && address[1] == *sha {
                    let size = address[2].as_u64().ok_or("invalid origin size")?;
                    owners
                        .entry(key)
                        .or_default()
                        .entry(size)
                        .or_default()
                        .push(row);
                }
            }
        }
        let mut receipts = Rows::new();
        for (key, (id, sha)) in selected {
            let mut row = unit_row(key, &units(plan)?[key])?;
            row["version"] = json!("actions-cache");
            row["cache_id"] = json!(id);
            row["sha256"] = json!(sha);
            if let Some(alternatives) = owners.get_mut(key.as_str()) {
                for (size, candidates) in alternatives {
                    let mut remaining: BTreeSet<_> =
                        strings(&row["members"])?.into_iter().collect();
                    fn order<'a>(r: &&'a Value) -> (Option<&'a str>, Option<&'a str>) {
                        (r["asset"].as_str(), r["version"].as_str())
                    }
                    candidates.sort_by_key(order);
                    let mut cover = Vec::new();
                    for &part in candidates.iter() {
                        let prior = remaining.len();
                        for member in strings(&part["members"])? {
                            remaining.remove(member);
                        }
                        if contributes(prior, remaining.len()) {
                            cover.push(part)
                        }
                        if remaining.is_empty() {
                            break;
                        }
                    }
                    if remaining.is_empty() {
                        row["physical"] = json!(cover);
                        row["bytes"] = json!(size);
                        break;
                    }
                }
            }
            if row.get("physical").is_none() {
                row["bytes"] =
                    (*sizes.get(id.as_str()).ok_or("missing selected unit size")?).clone();
            }
            receipts.insert(key.to_owned(), row);
        }
        Ok(Value::Object(receipts))
    }
}
