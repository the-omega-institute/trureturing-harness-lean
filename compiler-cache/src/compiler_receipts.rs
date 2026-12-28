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
    ok == (matches_plan && addressed && version_len > 0)
))]
fn valid_result(matches_plan: bool, addressed: bool, version_len: usize) -> bool {
    matches_plan && addressed && version_len > 0
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (assigned > 0 && distinct == assigned && returned == assigned && matched)
))]
fn exact_batch(assigned: usize, distinct: usize, returned: usize, matched: bool) -> bool {
    assigned > 0 && distinct == assigned && returned == assigned && matched
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (expected@ == actual@ && complete && members>0)
))]
fn usable_origin(expected: &[u8], actual: &[u8], complete: bool, members: usize) -> bool {
    complete && members > 0 && equal_bytes(expected, actual)
}

#[cfg_attr(verus_keep_ghost,verus_spec(chosen => ensures
    physical.is_some() ==> chosen == physical,
    physical.is_none() ==> chosen == cached
))]
fn prefer_physical<T>(physical: Option<T>, cached: Option<T>) -> Option<T> {
    match physical {
        Some(output) => Some(output),
        None => cached,
    }
}

// The caller recognizes exactly one unsupported response. Decoding and
// materialization errors must propagate before this decision.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    match rows {
        Some(value) => result == Ok::<T, &str>(value),
        None => result is Err && result->Err_0@ == "report receipts require the rolling reader"@,
    }
))]
pub(crate) fn observed_response<T>(rows: Option<T>) -> Result<T, &'static str> {
    match rows {
        Some(value) => Ok(value),
        None => Err("report receipts require the rolling reader"),
    }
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
pub(crate) fn manifest_allowed(regular: bool, named: bool, size: u64) -> bool {
    regular && named && size > 0 && size <= 134217728
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures ok == (remaining < prior)))]
fn contributes(prior: usize, remaining: usize) -> bool {
    remaining < prior
}

#[cfg_attr(verus_keep_ghost,verus_spec(yes => ensures
    yes == (first<=part && (part as int) < (first as int)+8)
))]
fn reserved(first: u64, part: u64) -> bool {
    first <= part && part - first < 8
}

#[cfg_attr(verus_keep_ghost,verus_spec(yes => ensures
    yes == (same && bound && remaining < before)
))]
fn accepts_part(same: bool, bound: bool, before: usize, remaining: usize) -> bool {
    same && bound && contributes(before, remaining)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (unique && identity && available==required)
))]
fn admit_task(unique: bool, identity: bool, available: usize, required: usize) -> bool {
    unique && identity && available == required
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (index < count)
))]
fn valid_index(index: usize, count: usize) -> bool {
    index < count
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
                if let Some(sha) =
                    prefer_physical(physical.select(key, &id, &members), cache.get(&id))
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

    // The report reader already observed both inventories. Do not poll again or
    // apply the compiler inventory's address checks ahead of checked_receipts.
    fn observed_selection(plan: &Value, entries: &Rows, parts: &mut [Value]) -> Option<Selected> {
        for unit in units(plan).ok()?.values() {
            if strings(&unit["members"]).ok()?.is_empty() {
                return None;
            }
        }
        let mut cache = Inventory::new();
        for (id, entry) in entries {
            cache.insert(id.clone(), entry["sha256"].as_str()?.to_owned());
        }
        let mut physical = Physical::default();
        for (index, part) in parts.iter_mut().enumerate() {
            part["asset"].as_str()?;
            part["version"].as_str()?;
            let members = strings(&part["members"]).ok()?;
            for (key, origin) in part["origins"].as_object()? {
                let [Value::String(id), Value::String(sha), size] = origin.as_array()?.as_slice()
                else {
                    return None;
                };
                physical
                    .0
                    .entry(key.clone())
                    .or_default()
                    .entry(id.clone())
                    .or_default()
                    .entry((sha.clone(), size.as_u64()?))
                    .or_default()
                    .extend(members.iter().map(|s| (*s).to_owned()));
            }
            part["index"] = json!(index);
        }
        // Cycles, missing vertices and duplicate edges need graphlib's semantics.
        select(plan, &cache, &physical).ok()
    }

    pub(crate) fn observed(units: Value, entries: Value, physical: Value) -> Result<Option<Value>> {
        let plan = json!({"compiler_dag": {"units": units}});
        let (Some(entries), Value::Array(mut parts)) = (entries.as_object(), physical) else {
            return Ok(None);
        };
        let Some(selected) = observed_selection(&plan, entries, &mut parts) else {
            return Ok(None);
        };
        let sizes = Value::Array(
            entries
                .iter()
                .map(|(id, entry)| json!({"id": id, "bytes": entry["bytes"]}))
                .collect(),
        );
        let mut result = complete_rows(&plan, &selected, &sizes, &parts)?;
        // Return references into the caller's snapshot. It retains the original
        // cache fields, physical objects and graphlib insertion order.
        for row in result
            .as_object_mut()
            .ok_or("invalid selected rows")?
            .values_mut()
        {
            let indices: Vec<_> = row["physical"]
                .as_array()
                .into_iter()
                .flatten()
                .map(|part| &part["index"])
                .collect();
            *row = json!([row["cache_id"], indices]);
        }
        Ok(Some(result))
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

    pub(crate) fn physical_row(plan: &Value, group: &str, names: &Value) -> Result<Value> {
        if !crate::shard_plan::runtime::valid_name(group) {
            return Err("invalid physical group name".into());
        }
        let members = strings(names)?;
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
        let key = format!("{}-{group}.tar.gz", field(plan, "mathlib_version")?);
        if key.chars().count() > 512 {
            return Err("compiler key too long".into());
        }
        Ok(json!({"key":key,"fingerprint":fp,"members":names,"artifact_kind":"compiler"}))
    }

    impl Physical {
        pub fn add(&mut self, plan: &Value, origin: &Value, asset: &str) -> Result<Value> {
            let group = field(origin, "group")?;
            let mut descriptor = physical_row(plan, group, &origin["members"])?;
            let members = strings(&origin["members"])?;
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

    fn part(plan: &Value, tag: &str) -> Result<u64> {
        let n = tag
            .strip_prefix(field(plan, "version")?)
            .and_then(|s| s.strip_prefix("-part-"))
            .filter(|n| !n.starts_with('0') && n.bytes().all(|b| b.is_ascii_digit()))
            .ok_or("invalid compiler receipt part")?
            .parse::<u64>()?;
        if n < 2 {
            return Err("invalid compiler receipt part".into());
        }
        Ok(n)
    }

    fn validate_physical(plan: &Value, key: &str, row: &Value, parts: &Value) -> Result<()> {
        let mut remaining: BTreeSet<_> = strings(&row["members"])?.into_iter().collect();
        let address = json!([row["cache_id"], row["sha256"], row["bytes"]]);
        let parts = parts
            .as_array()
            .filter(|p| !p.is_empty())
            .ok_or("empty physical receipt")?;
        for p in parts {
            let tag = field(p, "version")?;
            if tag != field(plan, "version")? {
                part(plan, tag)?;
            }
            let sha = field(p, "sha256")?;
            let size = p["bytes"].as_u64().unwrap_or(0);
            if !lowercase_hex(sha.as_bytes(), 64) || size == 0 {
                return Err("invalid physical receipt address".into());
            }
            let mut expected = Physical::default().add(plan, p, field(p, "asset")?)?;
            expected["version"] = json!(tag);
            expected["sha256"] = json!(sha);
            expected["bytes"] = json!(size);
            let before = remaining.len();
            for name in strings(&expected["members"])? {
                remaining.remove(name);
            }
            if !accepts_part(
                *p == expected,
                expected["origins"][key] == address,
                before,
                remaining.len(),
            ) {
                return Err("physical receipt does not match compiler unit".into());
            }
        }
        if !remaining.is_empty() {
            return Err("incomplete physical compiler receipt".into());
        }
        Ok(())
    }

    fn unit_identity(plan: &Value, unit: &Value) -> Result<String> {
        let mut inputs = BTreeMap::new();
        for name in strings(&unit["members"])? {
            inputs.insert(name, field(&plan["targets"][name], "key")?);
        }
        let pairs: Vec<_> = inputs.iter().collect();
        let identity = if unit["context"].is_null() {
            json!(["lean-compiler-unit-v2", plan["mathlib"], pairs])
        } else {
            json!([
                "lean-compiler-unit-v3",
                plan["mathlib"],
                pairs,
                unit["context"]
            ])
        };
        Ok(fingerprint(&identity)?)
    }

    fn checkpoint_id(unit: &Value, key: &str, rows: &Rows) -> Result<String> {
        let mut deps = strings(&unit["deps"])?;
        deps.sort_unstable();
        let mut parents = Vec::new();
        for dep in deps {
            let parent = rows
                .get(dep)
                .ok_or("missing compiler prerequisite receipt")?;
            parents.push(json!([
                dep,
                field(parent, "cache_id")?,
                field(parent, "sha256")?
            ]));
        }
        Ok(fingerprint(&json!([
            "lean-compiler-checkpoint-v3",
            key,
            parents
        ]))?)
    }

    pub(crate) fn pending_unit(plan: &Value, receipts: &Value, key: &str) -> Result<Value> {
        let checked = checked(plan, receipts)?;
        let entries = checked.as_object().ok_or("invalid compiler receipts")?;
        let unit = units(plan)?.get(key).ok_or("unknown compiler unit")?;
        if entries.contains_key(key)
            || unit_identity(plan, unit)? != key
            || strings(&unit["deps"])?
                .iter()
                .any(|name| !entries.contains_key(*name))
        {
            return Err("unit is complete or differs from the assignment".into());
        }
        let mut row = unit_row(key, unit)?;
        if unit.get("context").is_some() {
            row["cache_id"] = json!(checkpoint_id(unit, key, entries)?);
        }
        Ok(row)
    }

    fn result_identity<'a>(
        key: &str,
        expected: &Value,
        receipt: &'a Value,
    ) -> Result<(&'a str, u64, &'a str)> {
        let sha = field(receipt, "sha256")?;
        let size = receipt["bytes"].as_u64().unwrap_or(0);
        let version = field(receipt, "version")?;
        let matches_plan = ["key", "asset", "fingerprint", "members", "artifact_kind"]
            .iter()
            .all(|&name| {
                expected
                    .get(name)
                    .is_some_and(|v| !v.is_null() && receipt.get(name) == Some(v))
            });
        if !valid_result(
            matches_plan,
            address(key.as_bytes(), sha.as_bytes(), size),
            version.len(),
        ) {
            return Err("compiler receipt differs from planned inputs".into());
        }
        Ok((sha, size, version))
    }

    // Individual jobs return only their own outputs. Full restore also binds every parent below.
    pub(crate) fn checked_results(request: &Value) -> Result<(&Rows, &Rows)> {
        let units = request["units"]
            .as_object()
            .ok_or("invalid compiler units")?;
        let entries = request["receipts"]
            .as_object()
            .ok_or("missing compiler receipts")?;
        for (key, receipt) in entries {
            let unit = units.get(key).ok_or("unknown compiler receipt")?;
            result_identity(key, unit, receipt)?;
        }
        Ok((units, entries))
    }

    fn assigned_results(request: &Value) -> Result<()> {
        let assigned = request["assignment"]
            .as_array()
            .ok_or("invalid assignment")?;
        let valid = match field(request, "phase")? {
            "units" => {
                let (_, receipts) = checked_results(request)?;
                let keys = strings(&request["assignment"])?;
                let distinct = keys.iter().collect::<BTreeSet<_>>();
                exact_batch(
                    assigned.len(),
                    distinct.len(),
                    receipts.len(),
                    keys.iter().all(|key| receipts.contains_key(*key)),
                )
            }
            "shards" => {
                let result = request["receipts"]
                    .as_object()
                    .ok_or("invalid shard result")?;
                let lanes = result
                    .get("lanes")
                    .and_then(Value::as_array)
                    .ok_or("missing lanes")?;
                let ids = assigned
                    .iter()
                    .map(Value::as_u64)
                    .collect::<Option<BTreeSet<_>>>()
                    .ok_or("invalid lane assignment")?;
                exact_batch(
                    assigned.len(),
                    ids.len(),
                    lanes.len(),
                    result.len() == 1 && lanes == assigned,
                )
            }
            _ => return Err("unknown compiler phase".into()),
        };
        if !valid {
            return Err("compiler result differs from assigned batch".into());
        }
        Ok(())
    }

    pub fn results_command(path: &std::ffi::OsStr, assigned: bool) -> std::process::ExitCode {
        let run = || -> Result<()> {
            let request: Value = serde_json::from_slice(&std::fs::read(path)?)?;
            if assigned {
                return assigned_results(&request);
            }
            checked_results(&request).map(|_| ())
        };
        match run() {
            Ok(()) => std::process::ExitCode::SUCCESS,
            Err(e) => {
                eprintln!("{e}");
                std::process::ExitCode::FAILURE
            }
        }
    }

    pub(crate) fn checked(plan: &Value, receipts: &Value) -> Result<Value> {
        let units = units(plan)?;
        let entries = receipts.as_object().ok_or("missing compiler receipts")?;
        let mut rows = Rows::new();
        for (key, r) in entries {
            let unit = units.get(key).ok_or("unknown compiler receipt")?;
            let mut row = unit_row(key, unit)?;
            let (sha, size, version) = result_identity(key, &row, r)?;
            if unit_identity(plan, unit)? != *key {
                return Err("compiler receipt differs from planned inputs".into());
            }
            if version != "actions-cache"
                && !reserved(
                    unit["part"].as_u64().ok_or("missing compiler part")?,
                    part(plan, version)?,
                )
            {
                return Err("compiler receipt outside reserved range".into());
            }
            row["version"] = json!(version);
            row["sha256"] = json!(sha);
            row["bytes"] = json!(size);
            if unit.get("context").is_some() {
                let id = field(r, "cache_id")?;
                if version != "actions-cache" || !lowercase_hex(id.as_bytes(), 64) {
                    return Err("invalid compiler worker cache address".into());
                }
                row["cache_id"] = json!(id);
                if let Some(parts) = r.get("physical") {
                    validate_physical(plan, key, &row, parts)?;
                    row["physical"] = parts.clone();
                }
            }
            rows.insert(key.clone(), row);
        }
        // Bind the selected bytes of every parent, independent of receipt order.
        for (key, row) in &rows {
            if let Some(id) = row.get("cache_id") {
                if *id != checkpoint_id(&units[key], key, &rows)? {
                    return Err("compiler checkpoint differs from selected prerequisites".into());
                }
            }
        }
        Ok(Value::Object(rows))
    }

    fn restore_scope<'a>(encoded: &str, names: &[&'a str]) -> Result<Vec<&'a str>> {
        use base64::{Engine, engine::general_purpose::STANDARD};
        let limit = names.len().div_ceil(8);
        let compressed = STANDARD.decode(encoded)?;
        let mut bytes = Vec::new();
        let mut decoder = flate2::read::ZlibDecoder::new(compressed.as_slice());
        decoder
            .by_ref()
            .take(limit as u64 + 1)
            .read_to_end(&mut bytes)?;
        if bytes.len() > limit {
            return Err("compiler restore scope exceeds module count".into());
        }
        let mut restored = Vec::new();
        for (i, byte) in bytes.iter().enumerate() {
            for bit in 0..8 {
                if byte & (1 << bit) == 0 {
                    continue;
                }
                let index = 8 * i + bit;
                if !valid_index(index, names.len()) {
                    return Err("compiler restore bit outside module table".into());
                }
                restored.push(names[index]);
            }
        }
        restored.sort_unstable();
        restored.dedup();
        Ok(restored)
    }

    pub(crate) fn restore_inputs(plan: &Value, order: &Value, receipts: Value) -> Result<Value> {
        let dag = &plan["compiler_dag"];
        let units = units(plan)?;
        let received = receipts.as_object().ok_or("missing checked receipts")?;
        let assignment = strings(order)?;
        let mut available: BTreeSet<_> = received.keys().map(String::as_str).collect();
        let mut seen = BTreeSet::new();
        let mut steps = Vec::new();
        let names = if assignment.is_empty() {
            Vec::new()
        } else {
            strings(&dag["names"])?
        };
        for key in assignment {
            let unit = units.get(key).ok_or("unknown assigned compiler unit")?;
            let deps = strings(&unit["deps"])?;
            let count = deps.iter().filter(|d| available.contains(**d)).count();
            if !admit_task(
                seen.insert(key),
                unit_identity(plan, unit)? == key,
                count,
                deps.len(),
            ) {
                return Err("invalid compiler assignment or missing prerequisites".into());
            }
            let scope = restore_scope(field(unit, "restore")?, &names)?;
            steps.push(json!({"unit":key,"restore":scope}));
            available.insert(key);
        }
        let seeds = &dag["seeds"];
        let mut owners = seeds["owners"]
            .as_object()
            .ok_or("missing compiler seed owners")?
            .clone();
        let mut rows = seeds["rows"]
            .as_object()
            .ok_or("missing compiler seed rows")?
            .clone();
        let fallbacks = seeds.get("fallbacks").cloned().unwrap_or_else(|| json!({}));
        if !fallbacks.is_object() {
            return Err("invalid compiler fallback map".into());
        }
        for (key, row) in received {
            let members: BTreeSet<_> = strings(&units[key]["members"])?.into_iter().collect();
            for name in &members {
                owners.insert(name.to_string(), json!(key));
            }
            rows.insert(key.clone(), row.clone());
            // A physical shard may also contain modules owned by unrelated units.
            for shard in row["physical"].as_array().into_iter().flatten() {
                let address = format!("{}/{}", field(shard, "version")?, field(shard, "asset")?);
                for name in strings(&shard["members"])? {
                    if members.contains(name) {
                        owners.insert(name.to_owned(), json!(address));
                    }
                }
                rows.insert(address, shard.clone());
            }
        }
        Ok(json!({"steps":steps,"rows":rows,"owners":owners,"fallbacks":fallbacks}))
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

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn observed_complete_cover_binds_the_child_before_cache_fallback() {
            let units = json!({
                "P": {"deps": [], "members": ["a", "b"]},
                "例😀": {"deps": ["P"], "context": "x", "members": ["c"]}
            });
            let child = "8383325228c5fee5c26241ee4c97723354cb735e49fceac9df4253049ce40d70";
            let entries = json!({"P": {"sha256": "cached", "bytes": 1},
                                 (child): {"sha256": "child", "bytes": 2}});
            let part = |asset: &str, member: &str, sha: &str, size: u64| {
                json!({"asset": asset, "version": "v", "members": [member],
                       "origins": {"P": ["P", sha, size]}})
            };
            let mut parts = vec![
                part("z", "a", "A", 3),
                part("x", "b", "A", 2),
                part("a", "b", "B", 3),
            ];
            let read = |rows: &[Value]| {
                observed(units.clone(), entries.clone(), json!(rows))
                    .unwrap()
                    .unwrap()
            };
            assert_eq!(read(&parts), json!({"P": ["P", []]}));
            parts.extend([
                part("x", "b", "A", 3),
                part("x", "b", "A", 3),
                part("a", "a", "B", 3),
            ]);
            assert_eq!(
                read(&parts),
                json!({"P": ["P", [3, 0]], "例😀": [child, []]})
            );
        }

        #[test]
        fn observed_missing_parent_blocks_children_and_invalid_graph_defers() {
            let mut units = json!({"P": {"deps": [], "members": ["a"]},
                                   "C": {"deps": ["P"], "members": ["b"]}});
            let entries = json!({"C": {"sha256": "cached", "bytes": 1}});
            assert_eq!(
                observed(units.clone(), entries.clone(), json!([])).unwrap(),
                Some(json!({}))
            );
            units["C"]["deps"] = json!(["P", "P"]);
            assert_eq!(observed(units, entries, json!([])).unwrap(), None);
        }
    }

    #[test]
    fn worker_receipts_and_prerequisites() {
        use sha2::{Digest, Sha256};
        let source = "b".repeat(40);
        let version = format!("lean-modules-{source}");
        let check = |plan: &Value, receipts: &Value, ok: bool| {
            let result = checked(plan, receipts);
            assert_eq!(result.is_ok(), ok, "{result:?}");
            if ok {
                assert_eq!(result.unwrap(), *receipts);
            }
        };
        let hash = |v: Value| format!("{:x}", Sha256::digest(serde_json::to_vec(&v).unwrap()));
        let mut plan = json!({"kind":"compiler","version":version,"source":source,"mathlib":"mathlib","mathlib_version":"v4.29.0","schema":"lean-module-shards-v1","targets":{"A":{"key":"a"},"B":{"key":"b"}},"compiler_dag":{"units":{}}});
        let mut receipts = json!({});
        let mut deps = json!([]);
        let mut parents = json!([]);
        let mut keys = vec![];
        for (name, input) in [("A", "a"), ("B", "b")] {
            let key = hash(json!([
                "lean-compiler-unit-v3",
                "mathlib",
                [[name, input]],
                true
            ]));
            let id = hash(json!(["lean-compiler-checkpoint-v3", key, parents]));
            let asset = format!("compiler-unit-{key}.tar.gz");
            plan["compiler_dag"]["units"][&key] =
                json!({"context":true,"members":[name],"deps":deps});
            receipts[&key] = json!({"key":asset,"asset":asset,"fingerprint":key,"members":[name],"artifact_kind":"compiler","cache_id":id,"version":"actions-cache","sha256":"c".repeat(64),"bytes":45});
            deps = json!([key]);
            parents = json!([[key, id, "c".repeat(64)]]);
            keys.push(key);
        }
        check(&plan, &receipts, true);
        let first = &keys[0];
        let second = &keys[1];
        let restore = |plan: &Value, order: Value, received: Value, ok: bool| {
            let result =
                checked(plan, &received).and_then(|rows| restore_inputs(plan, &order, rows));
            assert_eq!(result.is_ok(), ok, "{result:?}");
            result.unwrap_or(Value::Null)
        };
        let mut worker = plan.clone();
        worker["compiler_dag"]["names"] = json!(["A", "B"]);
        worker["compiler_dag"]["seeds"] =
            json!({"rows":{"old":{"asset":"old"}},"owners":{"A":"old"},"fallbacks":{"B":"old"}});
        // zlib-compressed little-endian masks for the empty set and bit zero.
        worker["compiler_dag"]["units"][first]["restore"] = json!("eAEDAAAAAAE=");
        worker["compiler_dag"]["units"][second]["restore"] = json!("eAFjBAAAAgAC");
        let parent = json!({(first):receipts[first]});
        let task = restore(&worker, json!([second]), parent.clone(), true);
        assert_eq!(task["owners"]["A"], *first);
        assert_eq!(task["rows"][first], receipts[first]);
        assert_eq!(task["fallbacks"]["B"], "old");
        assert_eq!(task["steps"], json!([{"unit":second,"restore":["A"]}]));
        let batch = restore(&worker, json!(keys), json!({}), true);
        assert_eq!(batch["steps"][0]["restore"], json!([]));
        assert_eq!(batch["steps"][1]["restore"], json!(["A"]));
        assert_eq!(
            restore(&worker, json!([]), receipts.clone(), true)["steps"],
            json!([])
        );
        for invalid in [
            json!([second]),
            json!([second, first]),
            json!([first, first]),
            json!(["unknown"]),
        ] {
            restore(&worker, invalid, json!({}), false);
        }
        let mut changed = worker.clone();
        changed["targets"]["B"]["key"] = json!("different");
        restore(&changed, json!([second]), parent.clone(), false);
        let mut truncated = worker.clone();
        truncated["compiler_dag"]["units"][second]["restore"] = json!("eAFjBAA=");
        restore(&truncated, json!([second]), parent.clone(), false);
        worker["compiler_dag"]["names"] = json!([]);
        restore(&worker, json!([second]), parent, false);
        let mut missing = receipts.clone();
        missing.as_object_mut().unwrap().remove(first);
        check(&plan, &missing, false);
        for (k, v) in [
            ("bytes", json!(0)),
            ("sha256", json!("4".repeat(64))),
            ("cache_id", json!("e".repeat(64))),
            ("physical", json!([])),
            ("physical", json!([{}])),
            ("members", json!(["B"])),
        ] {
            let mut altered = receipts.clone();
            altered[first][k] = v;
            check(&plan, &altered, false);
        }
        let key = hash(json!(["lean-compiler-unit-v2", "mathlib", [["A", "a"]]]));
        let asset = format!("compiler-unit-{key}.tar.gz");
        plan["compiler_dag"]["units"] = json!({(key.clone()):{"members":["A"],"part":20}});
        for part in [19, 20, 27, 28] {
            let old = json!({(key.clone()):{"key":asset,"asset":asset,"fingerprint":key,"members":["A"],"artifact_kind":"compiler","version":format!("{version}-part-{part}"),"sha256":"1".repeat(64),"bytes":1}});
            check(&plan, &old, (20..28).contains(&part));
        }
    }
}
