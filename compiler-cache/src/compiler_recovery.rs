//! Reuse interrupted compiler outputs after unit identities have been fixed.
use crate::publication_policy::{equal_bytes, lowercase_hex};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok ==> id@ == sha@ && id@.len()==64 && 0<size<=134217728
))]
fn catalog_address(id: &[u8], sha: &[u8], size: u64) -> bool {
    size > 0 && size <= 134217728 && lowercase_hex(id, 64) && equal_bytes(id, sha)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (!taken && wanted@ == input@ && (!previous || coherent))
))]
fn eligible(wanted: &[u8], input: &[u8], taken: bool, previous: bool, coherent: bool) -> bool {
    !taken && (!previous || coherent) && equal_bytes(wanted, input)
}

#[cfg_attr(verus_keep_ghost,verus_spec(save => ensures
    save == (accepted && previous && coherent)
))]
fn fallback(accepted: bool, previous: bool, coherent: bool) -> bool {
    accepted && previous && coherent
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::compiler_receipts::runtime::{Physical, inventory, select};
    use crate::module_promotion::runtime::{
        cache_catalog, compiler_assets, compiler_inventory, read_bytes,
    };
    use crate::staged_compiler::runtime::fingerprint;
    use serde_json::{Map, Value, json};
    use std::{
        collections::{BTreeMap, BTreeSet},
        ffi::OsStr,
        fs,
        process::ExitCode,
    };

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    type Rows = Map<String, Value>;
    const V3: &str = "compiler-checkpoints-v3";

    // A repeated input or dependency field must not silently replace its predecessor.
    struct Checked(Value);
    impl<'de> serde::Deserialize<'de> for Checked {
        fn deserialize<D: serde::Deserializer<'de>>(de: D) -> std::result::Result<Self, D::Error> {
            de.deserialize_any(CatalogReader)
        }
    }

    struct CatalogReader;
    impl<'de> serde::de::Visitor<'de> for CatalogReader {
        type Value = Checked;
        fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
            f.write_str("compiler catalog with unique fields")
        }
        fn visit_str<E>(self, value: &str) -> std::result::Result<Checked, E> {
            Ok(Checked(Value::String(value.to_owned())))
        }
        fn visit_seq<A: serde::de::SeqAccess<'de>>(
            self,
            mut seq: A,
        ) -> std::result::Result<Checked, A::Error> {
            let mut values = Vec::new();
            while let Some(Checked(v)) = seq.next_element()? {
                values.push(v);
            }
            Ok(Checked(Value::Array(values)))
        }
        fn visit_map<A: serde::de::MapAccess<'de>>(
            self,
            mut map: A,
        ) -> std::result::Result<Checked, A::Error> {
            let mut values = Rows::new();
            while let Some((name, Checked(v))) = map.next_entry()? {
                if values.insert(name, v).is_some() {
                    return Err(serde::de::Error::custom("duplicate compiler catalog field"));
                }
            }
            Ok(Checked(Value::Object(values)))
        }
    }

    fn decode(bytes: &[u8]) -> Result<Value> {
        Ok(serde_json::from_slice::<Checked>(bytes)?.0)
    }

    #[derive(Default)]
    struct Sources {
        catalogs: Vec<Value>,
        archives: BTreeMap<String, Value>,
    }

    fn address<'a>(name: &'a str, prefix: &str, suffix: &str) -> Option<&'a str> {
        name.strip_prefix(prefix)?
            .strip_suffix(suffix)
            .filter(|s| lowercase_hex(s.as_bytes(), 64))
    }

    impl Sources {
        fn actions(&mut self) -> Result<()> {
            let units = compiler_inventory("unit")?;
            inventory(&units)?;
            for row in units.as_array().ok_or("missing compiler units")? {
                let id = row["id"].as_str().ok_or("invalid compiler unit")?;
                self.archives.entry(id.to_owned()).or_insert_with(|| {
                    json!({
                    "version":"actions-cache","sha256":row["sha256"],"bytes":row["bytes"]})
                });
            }
            if self.archives.is_empty() {
                return Ok(());
            }
            let catalogs = compiler_inventory("catalog")?;
            let mut seen = BTreeSet::new();
            let mut ordered = Vec::new();
            for row in catalogs.as_array().ok_or("missing compiler catalogs")? {
                let id = row["id"].as_str().ok_or("invalid catalog id")?;
                let sha = row["sha256"].as_str().ok_or("invalid catalog digest")?;
                let bytes = row["bytes"].as_u64().unwrap_or(0);
                if !catalog_address(id.as_bytes(), sha.as_bytes(), bytes) {
                    return Err("invalid compiler cache catalog".into());
                }
                if seen.insert(id) {
                    ordered.push((id, bytes));
                }
            }
            for (id, bytes) in ordered.into_iter().rev() {
                if let Some(catalog) = cache_catalog(id, bytes)? {
                    self.catalogs.push(decode(&catalog)?);
                }
            }
            Ok(())
        }

        fn release(&mut self, version: &str, name: &str, asset: &Value) -> Result<()> {
            let raw = asset["digest"].as_str().unwrap_or_default();
            let sha = raw.strip_prefix("sha256:").unwrap_or(raw);
            let bytes = asset["size"].as_u64().unwrap_or(0);
            if let Some(id) = address(name, "compiler-units-", ".json") {
                if !catalog_address(id.as_bytes(), sha.as_bytes(), bytes) {
                    return Err("invalid compiler unit catalog".into());
                }
                self.catalogs.push(decode(&read_bytes(asset)?)?);
            } else if let Some(id) = address(name, "compiler-unit-", ".tar.gz") {
                self.archives.entry(id.to_owned()).or_insert_with(|| {
                    json!({
                    "version":version,"sha256":sha,"bytes":bytes})
                });
            }
            Ok(())
        }
    }

    // Normalize legacy rows for the same dependency and checkpoint selector used
    // by physical assembly. A v1 identity has no compatible archive.
    pub(crate) fn units(catalog: &Value, coherent: bool) -> Result<Rows> {
        let mut result = Rows::new();
        let mathlib = &catalog["mathlib"];
        for (key, row) in catalog["units"]
            .as_object()
            .ok_or("invalid checkpoint units")?
        {
            let inputs = if coherent { &row["inputs"] } else { row };
            let inputs = inputs.as_object().ok_or("invalid checkpoint inputs")?;
            let mut pairs = inputs.iter().collect::<Vec<_>>();
            pairs.sort_unstable_by_key(|(n, _)| *n);
            let members = pairs.iter().map(|(name, _)| *name).collect::<Vec<_>>();
            let mut unit = json!({"members":members,"deps":[]});
            let expected = if coherent {
                let context = row["context"]
                    .as_str()
                    .ok_or("missing checkpoint context")?;
                if !lowercase_hex(context.as_bytes(), 64) {
                    return Err("invalid checkpoint context".into());
                }
                unit["context"] = json!(context);
                unit["deps"] = row["deps"].clone();
                fingerprint(&json!(["lean-compiler-unit-v3", mathlib, pairs, context]))?
            } else {
                fingerprint(&json!(["lean-compiler-unit-v2", mathlib, pairs]))?
            };
            if &expected != key {
                if !coherent
                    && &fingerprint(&json!(["lean-compiler-unit-v1", mathlib, pairs]))? == key
                {
                    continue;
                }
                return Err("compiler unit inputs differ from catalog".into());
            }
            result.insert(key.clone(), unit);
        }
        Ok(result)
    }

    pub(crate) fn recover(mut request: Value) -> Result<Value> {
        let mut schedule = request["schedule"].take();
        let plan = &request["plan"];
        let mathlib = plan["mathlib"].as_str().ok_or("missing mathlib")?;
        let mut cold = BTreeMap::new();
        for unit in schedule["units"]
            .as_object()
            .ok_or("invalid compiler schedule")?
            .values()
        {
            for member in unit["members"]
                .as_array()
                .ok_or("invalid compiler members")?
            {
                let name = member.as_str().ok_or("invalid compiler member")?;
                let wanted = plan["targets"][name]["key"]
                    .as_str()
                    .ok_or("missing compiler input")?;
                if cold.insert(name.to_owned(), wanted).is_some() {
                    return Err("duplicate compiler member".into());
                }
            }
        }
        if cold.is_empty() {
            return Ok(schedule);
        }
        let seeds = &mut schedule["seeds"];
        if !seeds["owners"].is_object() || !seeds["rows"].is_object() {
            return Err("missing seed maps".into());
        }
        let mut sources = Sources::default();
        sources.actions()?;
        compiler_assets(plan, |v, n, a| sources.release(v, n, a))?;
        sources.catalogs.sort_by_key(|c| c["format"] != V3);
        let cache = sources
            .archives
            .iter()
            .filter_map(|(id, row)| {
                let sha = row["sha256"].as_str()?;
                (lowercase_hex(sha.as_bytes(), 64) && row["bytes"].as_u64()? > 0)
                    .then(|| (id.clone(), sha.to_owned()))
            })
            .collect();
        let mut taken = BTreeSet::new();
        let mut fallbacks = Rows::new();
        for catalog in sources.catalogs {
            if catalog["mathlib"]
                .as_str()
                .ok_or("missing catalog mathlib")?
                != mathlib
            {
                continue;
            }
            let coherent = catalog["format"] == V3;
            let dag = json!({"compiler_dag":{"units":units(&catalog,coherent)?}});
            for (key, (id, _)) in select(&dag, &cache, &Physical::default())? {
                let archive = &sources.archives[&id];
                let version = archive["version"]
                    .as_str()
                    .ok_or("missing compiler version")?;
                let asset = format!("compiler-unit-{key}.tar.gz");
                let owner = format!("{version}/{asset}");
                let unit = &catalog["units"][&key];
                let inputs = if coherent { &unit["inputs"] } else { unit };
                let mut used = false;
                for (name, input) in inputs.as_object().ok_or("invalid checkpoint inputs")? {
                    let Some(wanted) = cold.get(name) else {
                        continue;
                    };
                    let input = input.as_str().ok_or("invalid compiler input")?;
                    let previous = &seeds["owners"][name];
                    let existing = previous.as_str().is_some_and(|s| !s.is_empty());
                    let accepted = eligible(
                        wanted.as_bytes(),
                        input.as_bytes(),
                        taken.contains(name),
                        existing,
                        coherent,
                    );
                    if fallback(accepted, existing, coherent) {
                        fallbacks.insert(name.clone(), previous.clone());
                    }
                    if accepted {
                        used = true;
                        taken.insert(name.clone());
                        seeds["owners"][name] = json!(owner);
                    }
                }
                if used {
                    let mut row = archive.clone();
                    row["key"] = json!(asset);
                    row["asset"] = json!(asset);
                    row["fingerprint"] = json!(key);
                    row["artifact_kind"] = json!("compiler");
                    row["members"] = dag["compiler_dag"]["units"][&key]["members"].clone();
                    if coherent {
                        row["cache_id"] = json!(id);
                    }
                    seeds["rows"][&owner] = row;
                }
            }
        }
        if !fallbacks.is_empty() {
            seeds["fallbacks"] = Value::Object(fallbacks);
        }
        Ok(schedule)
    }

    pub fn run(path: &OsStr) -> ExitCode {
        let request = || -> Result<Value> { recover(serde_json::from_slice(&fs::read(path)?)?) };
        match request() {
            Ok(value) => {
                println!("{value}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("compiler recovery: {e}");
                ExitCode::FAILURE
            }
        }
    }
}
