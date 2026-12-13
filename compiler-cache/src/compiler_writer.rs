//! Persist a compiler plan only for the protected publisher and its clean checkout.
use crate::publication_policy::addressed_tag;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok ==> protected && compiler && coherent && tag@.len()==53 && source@.len()==40
))]
fn allowed(protected: bool, compiler: bool, coherent: bool, tag: &[u8], source: &[u8]) -> bool {
    protected
        && compiler
        && coherent
        && tag.len() == 53
        && source.len() == 40
        && addressed_tag(tag, source, false)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (0 < size <= 134217728)
))]
fn metadata_size(size: usize) -> bool {
    size > 0 && size <= 134217728
}

#[cfg_attr(verus_keep_ghost,verus_spec(write => ensures
    write == (!finished && !resumed)
))]
fn write_layout(finished: bool, resumed: bool) -> bool {
    !finished && !resumed
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::compiler_receipts::runtime::{Physical, select};
    use crate::compiler_recovery::runtime::units;
    use crate::module_promotion::runtime::{put_catalog, verify_checkout};
    use crate::staged_compiler::runtime::wire_json;
    use serde_json::{Map, Value, json};
    use std::{
        collections::{BTreeMap, BTreeSet},
        env,
        ffi::OsStr,
        fs,
        process::ExitCode,
    };
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    fn catalog(plan: &Value) -> Result<Option<Vec<u8>>> {
        let mut rows = Map::new();
        let mut seen = BTreeSet::new();
        let mathlib = plan["mathlib"].as_str().ok_or("missing compiler mathlib")?;
        let targets = plan["targets"]
            .as_object()
            .ok_or("missing compiler targets")?;
        for (key, unit) in plan["compiler_dag"]["units"]
            .as_object()
            .ok_or("missing compiler units")?
        {
            let mut inputs = Map::new();
            for member in unit["members"]
                .as_array()
                .ok_or("missing compiler members")?
            {
                let name = member.as_str().ok_or("invalid compiler member")?;
                if !seen.insert(name) {
                    return Err("repeated compiler member".into());
                }
                let target = targets.get(name).ok_or("unknown compiler member")?;
                inputs.insert(
                    name.to_owned(),
                    json!(target["key"].as_str().ok_or("missing compiler input")?),
                );
            }
            if inputs.is_empty() {
                return Err("empty compiler unit".into());
            }
            rows.insert(
                key.clone(),
                json!({"inputs":inputs,"context":unit["context"],"deps":unit["deps"]}),
            );
        }
        if rows.is_empty() {
            return Ok(None);
        }
        let catalog = json!({"format":"compiler-checkpoints-v3","mathlib":mathlib,"units":rows});
        // The reader recomputes each content address. Walk its dependency graph
        // with an empty cache to reject cycles and unknown prerequisites.
        let checked = json!({"compiler_dag":{"units":units(&catalog,true)?}});
        select(&checked, &BTreeMap::new(), &Physical::default())?;
        let data = wire_json(&catalog)?.into_bytes();
        if !metadata_size(data.len()) {
            return Err("invalid compiler catalog size".into());
        }
        Ok(Some(data))
    }

    fn encode(value: &Value) -> Result<Vec<u8>> {
        let data = wire_json(value)?.into_bytes();
        if !metadata_size(data.len()) {
            return Err("invalid compiler metadata size".into());
        }
        Ok(data)
    }

    pub(crate) fn compose(mut req: Value) -> Result<(Value, Option<Vec<u8>>)> {
        use crate::module_promotion::runtime::validate_layout;
        use crate::shard_plan::runtime::distribute;
        use crate::staged_compiler::runtime::fingerprint;
        use std::cmp::Reverse;
        let mut plan = req["plan"].take();
        let finished = req["finished"]
            .as_bool()
            .ok_or("missing publication state")?;
        let resumed = req["resumed"].as_bool().ok_or("missing checkpoint state")?;
        let fresh = write_layout(finished, resumed);
        if plan["source_only"] != !fresh || req["base"]["version"] != plan["base_version"] {
            return Err("inconsistent compiler base or publication state".into());
        }
        let mut dag = req["schedule"].take();
        dag.as_object_mut()
            .ok_or("missing compiler schedule")?
            .remove("catalog");
        let targets = plan["targets"]
            .as_object()
            .ok_or("missing compiler targets")?;
        if !dag["modules"]
            .as_object()
            .ok_or("missing worker metadata")?
            .keys()
            .eq(targets.keys())
            || !dag["files"].is_object()
            || !dag["environment"].is_array()
            || !dag["seeds"].is_object()
        {
            return Err("incomplete compiler worker snapshot".into());
        }
        let workers = usize::try_from(req["workers"].as_u64().ok_or("missing workers")?)?;
        let mut groups = Map::new();
        let mut missing = Vec::new();
        let mut partials = Map::new();
        let shards = plan["shards"]
            .as_object()
            .ok_or("missing compiler shards")?;
        let existing = plan["inherited"]
            .as_object()
            .ok_or("missing compiler receipts")?;
        if existing.keys().any(|n| !shards.contains_key(n)) {
            return Err("unknown inherited group".into());
        }
        for (name, shard) in shards {
            let mut weight = 0u64;
            for member in shard["members"].as_array().ok_or("missing shard members")? {
                let n = member.as_str().ok_or("invalid shard member")?;
                if plan["targets"][n]["shard"] != name.as_str() {
                    return Err("wrong compiler shard owner".into());
                }
                weight = weight
                    .checked_add(req["sizes"][n].as_u64().ok_or("missing compiler size")?)
                    .ok_or("compiler weight overflow")?;
            }
            groups.insert(name.clone(), shard["members"].clone());
            if let Some(row) = existing.get(name) {
                if req["base"]["shards"][name] != *row {
                    partials.insert(name.clone(), row.clone());
                }
            } else {
                missing.push((Reverse(weight), name.clone()));
            }
        }
        let lanes = distribute(missing, workers)?;
        let inputs = targets
            .iter()
            .map(|(n, t)| json!([n, t["key"]]))
            .collect::<Vec<_>>();
        let fp = fingerprint(&json!([
            ["lean-module-shards-v1", "compiler"],
            plan["mathlib"],
            inputs
        ]))?;
        let mut layout = json!({"version":plan["version"],"mathlib_version":plan["mathlib_version"],
            "base_version":plan["base_version"],"kind":"compiler","capacity":plan["capacity"],
            "partials":partials,"groups":groups,"fingerprint":fp});
        if !lanes.is_empty() && req["legacy"].as_object().is_some_and(|obj| !obj.is_empty()) {
            layout["legacy"] = req["legacy"].clone();
            plan["legacy"] = req["legacy"].clone();
        }
        validate_layout(
            &layout,
            &plan,
            plan["version"].as_str().ok_or("missing compiler tag")?,
        )?;
        plan["lanes"] = json!(lanes);
        plan["source_only"] = json!(true);
        plan["compiler_dag"] = dag;
        Ok((plan, fresh.then(|| encode(&layout)).transpose()?))
    }

    pub(crate) fn persist(
        plan: &Value,
        layout: Option<&[u8]>,
        full: bool,
    ) -> Result<Option<Vec<u8>>> {
        crate::module_publication::runtime::admit_compiler_plan()?;
        let source = plan["source"].as_str().ok_or("missing compiler source")?;
        let tag = plan["version"].as_str().ok_or("missing compiler version")?;
        if !allowed(
            env::var("GITHUB_REPOSITORY")? == "the-omega-institute/trureturing",
            plan["kind"] == "compiler" && plan["schema"] == "lean-module-shards-v1",
            plan["compiler_dag"]["coherent"] == true,
            tag.as_bytes(),
            source.as_bytes(),
        ) {
            return Err("unexpected compiler publisher or plan".into());
        }
        verify_checkout(source)?;
        let bytes = full.then(|| encode(plan)).transpose()?;
        if let Some(data) = catalog(plan)? {
            put_catalog(&data)?;
            verify_checkout(source)?;
        }
        if let Some(data) = &bytes {
            crate::module_promotion::runtime::store_compiler_metadata(plan, layout, data)?;
        }
        Ok(bytes)
    }
    pub fn run(path: &OsStr, full: bool) -> ExitCode {
        let request = || -> Result<()> {
            use std::io::Write;
            let input = serde_json::from_slice(&fs::read(path)?)?;
            let (plan, layout) = if full { compose(input)? } else { (input, None) };
            if let Some(data) = persist(&plan, layout.as_deref(), full)? {
                std::io::stdout().lock().write_all(&data)?;
            }
            Ok(())
        };
        match request() {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => {
                eprintln!("compiler catalog: {e}");
                ExitCode::FAILURE
            }
        }
    }
}
