#![cfg(not(verus_keep_ghost))]
use super::{demanded_indices, whole_unit};
use crate::{
    catalog,
    compiler_receipts::runtime::Physical,
    operation_budget,
    receipt_selection::runtime::{field, strings, units},
    report_cache::{
        backfill::{deadline, unit_row, Names, Result, Rows},
        base, batch, catalog_reader, evidence,
        warm::truthy,
    },
};
use serde::Deserialize;
use serde_json::{json, Value};
use std::{
    collections::{btree_map::Entry, BTreeMap, BTreeSet},
    env,
    ffi::OsStr,
    fs::{self, File},
    io::{BufReader, Seek, Write},
    path::Path,
    process::{Command, Output},
    rc::Rc,
    time::Instant,
};

pub(in crate::report_cache::backfill) fn content_roots(root: &Path, plan: &Value) -> Result<Names> {
    let deadline = deadline()?;
    select_roots(
        root,
        plan,
        env::var_os("TRURETURING_REPORT_SCRIBE").as_deref(),
        |cmd| operation_budget::output_until(cmd, deadline),
    )
}

fn select_roots(
    root: &Path,
    plan: &Value,
    scribe: Option<&OsStr>,
    mut run: impl FnMut(&mut Command) -> Result<Output>,
) -> Result<Names> {
    let base = plan["base_version"].as_str().unwrap_or_default();
    let Ok(revision) = base::version_source(base, false, false) else {
        return Ok(Names::new());
    };
    let source = field(plan, "source")?;
    if source == revision {
        return Ok(Names::new());
    }
    let mut git = |args: &[&str]| run(Command::new("git").args(args).current_dir(root));
    let probe = git(&["cat-file", "-e", &format!("{revision}^{{tree}}")])?;
    if !probe.status.success() {
        if probe.status.code().is_none() {
            return Err("compiler baseline probe interrupted".into());
        }
        checked(
            git(&[
                "fetch",
                "--no-tags",
                "--depth=1",
                "--filter=blob:none",
                "origin",
                revision,
            ])?,
            "git fetch",
        )?;
    }
    let paths = checked(
        git(&[
            "diff",
            "--no-renames",
            "--name-only",
            "-z",
            revision,
            source,
            "--",
            "Blueprint",
            "D5",
            "Reg",
            "Golden",
        ])?,
        "git diff",
    )?;
    if paths.is_empty() {
        return Ok(Names::new());
    }

    let executable = scribe
        .map(Path::new)
        .filter(|p| p.is_absolute())
        .ok_or("report backfill requires the pinned Scribe executable")?;
    let stage = tempfile::tempdir()?;
    let manifest = stage.path().join("paths");
    fs::write(&manifest, paths)?;
    // Preserve NUL-delimited bytes. Scribe also needs the diff base to tell
    // frozen annotations apart from changes to a target's identity.
    let output = run(Command::new(executable)
        .current_dir(root)
        .args(["lean-inputs", "--affected", "--paths-from"])
        .arg(manifest)
        .args(["--base", revision]))?;
    #[derive(Deserialize)]
    struct Scope {
        targets: Names,
    }
    Ok(serde_json::from_slice::<Scope>(&checked(output, "Scribe")?)?.targets)
}

fn checked(output: Output, action: &str) -> Result<Vec<u8>> {
    if !output.status.success() {
        return Err(format!("Report backfill {action} failed ({})", output.status).into());
    }
    Ok(output.stdout)
}

// The release and catalog readers own authentication and transport. Tests
// exercise the same evidence checks with in-memory observations.
pub(in crate::report_cache::backfill) trait Observations {
    fn plan(&mut self, version: &str, source: &str) -> Result<Option<Value>>;
    fn asset(&mut self, version: &str, name: &str) -> Result<Option<Value>>;
    fn header(&mut self, version: &str, asset: &Value, sha: &str) -> Result<Value>;
    fn catalogs(&mut self, mathlib: &str, sources: &[String], stream: &mut File) -> Result<()>;
}

impl Observations for base::Reader {
    fn plan(&mut self, version: &str, source: &str) -> Result<Option<Value>> {
        self.require_tag(version, source)?;
        self.document(version, "compiler-plan-v2.json")
    }

    fn asset(&mut self, version: &str, name: &str) -> Result<Option<Value>> {
        Ok(self
            .wave_catalog(version)?
            .and_then(|rows| rows.get(name).cloned()))
    }

    fn header(&mut self, version: &str, asset: &Value, sha: &str) -> Result<Value> {
        Ok(self.origin_reader()(version, asset, sha)?)
    }

    fn catalogs(&mut self, mathlib: &str, sources: &[String], stream: &mut File) -> Result<()> {
        let mut pending = None;
        let mut reader = catalog_reader::Reader {
            mathlib: catalog_reader::commit(mathlib)?,
            attempt: &mut |args, seconds| batch::final_read(args, seconds, &mut pending),
            environment: &|k: &str| env::var(k).unwrap_or_default(),
        };
        reader.history(sources, |row| {
            stream.write_all(&row.body)?;
            stream.write_all(b"\n")?;
            Ok(())
        })
    }
}

type Address = (String, String, String, u64);
type Location = (String, String, Value);

pub(in crate::report_cache::backfill) struct History<'a, R = base::Reader> {
    current: &'a Value,
    reader: R,
    native: Names,
    plans: BTreeMap<String, Option<Rc<Value>>>,
    headers: BTreeMap<Address, Value>,
    resolved: BTreeMap<String, Option<Location>>,
    demand_order: Vec<String>,
    upgrade_order: Vec<String>,
    raw_order: Vec<String>,
}

impl<'a> History<'a> {
    pub(in crate::report_cache::backfill) fn new(
        plan: &'a Value,
        deadline: Instant,
    ) -> Result<Self> {
        Self::with_reader(plan, base::Reader::for_listing(deadline)?)
    }
}

impl<'a, R: Observations> History<'a, R> {
    fn with_reader(current: &'a Value, reader: R) -> Result<Self> {
        let mut native = Names::new();
        for row in units(current)?.values() {
            native.extend(strings(&row["members"])?.into_iter().map(str::to_owned));
        }
        Ok(Self {
            current,
            reader,
            native,
            plans: BTreeMap::new(),
            headers: BTreeMap::new(),
            resolved: BTreeMap::new(),
            demand_order: Vec::new(),
            upgrade_order: Vec::new(),
            raw_order: Vec::new(),
        })
    }

    pub(in crate::report_cache::backfill) fn counts(&self) -> (usize, usize, usize) {
        (self.plans.len(), self.headers.len(), self.resolved.len())
    }

    pub(in crate::report_cache::backfill) fn demand_order(&self) -> &[String] {
        &self.demand_order
    }

    pub(in crate::report_cache::backfill) fn raw_order(&self) -> &[String] {
        &self.raw_order
    }

    pub(in crate::report_cache::backfill) fn upgrade_order(&self) -> &[String] {
        &self.upgrade_order
    }

    fn plan(&mut self, source: &str) -> Result<Option<Rc<Value>>> {
        if let Some(held) = self.plans.get(source) {
            return Ok(held.clone());
        }
        let version = format!("lean-modules-{source}");
        let plan = match self.reader.plan(&version, source)? {
            Some(mut plan) => {
                if plan["source"] != source
                    || plan["version"] != version
                    || plan["kind"] != "compiler"
                    || plan["mathlib"] != self.current["mathlib"]
                {
                    return Err("inherited compiler plan differs from its protected source".into());
                }
                if truthy(&plan["compiler_dag"]["coherent"]) {
                    // Discard serialized compile environments and import graphs before
                    // retaining a plan across units or following another generation.
                    let mut keep = plan["compiler_dag"]["units"].take();
                    for unit in keep
                        .as_object_mut()
                        .ok_or("invalid compiler units")?
                        .values_mut()
                    {
                        unit.as_object_mut()
                            .filter(|row| row.contains_key("members"))
                            .ok_or("missing compiler members")?
                            .retain(|field, _| field == "members");
                    }
                    let targets = plan["targets"]
                        .as_object_mut()
                        .ok_or("missing compiler targets")?;
                    for target in targets.values_mut() {
                        if let Value::Object(row) = target {
                            row.retain(|key, _| key == "key");
                        }
                    }
                    let mut reduced = json!({
                        "schema":"lean-module-shards-v1", "source":source, "version":version,
                        "mathlib":plan["mathlib"], "mathlib_version":field(&plan, "mathlib_version")?,
                        "compiler_dag":{}
                    });
                    reduced["targets"] = plan["targets"].take();
                    reduced["compiler_dag"]["units"] = keep;
                    reduced["compiler_dag"]["seeds"] = plan["compiler_dag"]
                        .get_mut("seeds")
                        .ok_or("missing compiler seeds")?
                        .take();
                    Some(Rc::new(reduced))
                } else {
                    None
                }
            }
            None => None,
        };
        self.plans.insert(source.to_owned(), plan.clone());
        Ok(plan)
    }

    fn origins(&mut self, owner: &Value, seed: &Value) -> Result<&Rows> {
        let version = field(seed, "version")?;
        let name = field(seed, "asset")?;
        let sha = field(seed, "sha256")?;
        let size = seed["bytes"]
            .as_u64()
            .filter(|&s| s > 0)
            .ok_or("invalid compiler seed size")?;
        let address = (version.to_owned(), name.to_owned(), sha.to_owned(), size);
        let physical = match self.headers.entry(address) {
            Entry::Occupied(held) => held.into_mut(),
            Entry::Vacant(slot) => {
                let asset = self.reader.asset(version, name)?.unwrap_or_default();
                if !evidence::confirmed(
                    asset["state"] == "uploaded" && asset["name"] == name,
                    asset["size"].as_u64().unwrap_or_default(),
                    size,
                    asset["digest"].as_str().unwrap_or_default().as_bytes(),
                    format!("sha256:{sha}").as_bytes(),
                ) {
                    return Err(format!(
                        "inherited compiler asset differs from its published receipt: {name}"
                    )
                    .into());
                }
                let origin = self.reader.header(version, &asset, sha)?;
                let row = Physical::default().add(owner, &origin, name)?;
                slot.insert(row)
            }
        };
        // Check the requesting seed even on cache hits. Two addresses can
        // refer to one publication while claiming different member sets.
        if physical["assembly"] != seed["assembly"] || physical["members"] != seed["members"] {
            return Err(format!(
                "inherited compiler assembly differs from its selected seed: {name}"
            )
            .into());
        }
        physical["origins"]
            .as_object()
            .ok_or_else(|| "missing compiler origins".into())
    }

    fn locate(&mut self, name: &str) -> Result<Option<Location>> {
        if let Some(held) = self.resolved.get(name) {
            return Ok(held.clone());
        }
        let location = if self.native.contains(name) {
            None
        } else {
            self.follow(name)?
        };
        self.resolved.insert(name.to_owned(), location.clone());
        Ok(location)
    }

    fn follow(&mut self, name: &str) -> Result<Option<Location>> {
        let wanted = &self.current["targets"][name]["key"];
        if !truthy(wanted) {
            return Ok(None);
        }
        let mut seen = Names::from([field(self.current, "source")?.to_owned()]);
        let mut previous: Option<Rc<Value>> = None;
        loop {
            let current = previous.as_deref().unwrap_or(self.current);
            let seeds = &current["compiler_dag"]["seeds"];
            let Some(address) = seeds["owners"][name].as_str() else {
                return Ok(None);
            };
            let seed = &seeds["rows"][address];
            if !truthy(&seed["assembly"]) || !strings(&seed["members"])?.contains(&name) {
                return Ok(None);
            }
            let Ok(source) = base::version_source(field(seed, "version")?, false, true) else {
                return Ok(None);
            };
            if !seen.insert(source.to_owned()) {
                return Ok(None);
            }
            let Some(owner) = self.plan(source)? else {
                return Ok(None);
            };
            if owner["targets"][name]["key"] != *wanted {
                return Ok(None);
            }
            let mut location = None;
            for (key, receipt) in self.origins(&owner, seed)? {
                if strings(&units(&owner)?[key]["members"])?.contains(&name) {
                    if location.is_some() {
                        return Err(format!("ambiguous original compiler unit: {name}").into());
                    }
                    location = Some((source.to_owned(), key.clone(), receipt.clone()));
                }
            }
            if location.is_some() {
                return Ok(location);
            }
            previous = Some(owner);
        }
    }

    pub(in crate::report_cache::backfill) fn demanded(
        &mut self,
        roots: &Names,
        targets: &Value,
        fact_keys: &Value,
        covered: &Names,
    ) -> Result<Rows> {
        self.demand_order.clear();
        let roots: Vec<_> = roots.iter().map(String::as_str).collect();
        let flags: Vec<_> = roots
            .iter()
            .map(|&n| (fact_keys.get(n).is_some(), covered.contains(n)))
            .collect();
        let mut checked = BTreeSet::new();
        let mut order = Vec::new();
        let mut groups = BTreeMap::<String, (Rows, Vec<String>)>::new();
        'roots: for index in demanded_indices(&flags) {
            let name = roots[index];
            let Some(location) = self.locate(name)? else {
                continue;
            };
            let (origin, key, receipt) = &location;
            if !checked.insert((origin.clone(), key.clone())) {
                continue;
            }
            let owner = self.plan(origin)?.ok_or("missing original compiler plan")?;
            let members = strings(&units(&owner)?[key]["members"])?;
            for member in &members {
                if self.locate(member)?.as_ref() != Some(&location) {
                    continue 'roots;
                }
            }
            let (names, facts) = report_inputs(&members, targets, fact_keys)?;
            if facts.get(name).is_none() {
                continue;
            }
            let row = unit_row(
                key,
                receipt,
                &self.current["mathlib"],
                targets,
                &names,
                &facts,
            )?;
            let (rows, keys) = groups.entry(origin.clone()).or_insert_with(|| {
                order.push(origin.clone());
                (Rows::new(), Vec::new())
            });
            rows.insert(key.clone(), row);
            keys.push(key.clone());
        }
        // The JSON map sorts keys. Recovery instead walks origins in first-hit
        // order and then units in encounter order within each origin.
        let mut flat = Names::new();
        for origin in order {
            for key in &groups[&origin].1 {
                if flat.insert(key.clone()) {
                    self.demand_order.push(key.clone());
                }
            }
        }
        Ok(groups
            .into_iter()
            .map(|(origin, (rows, _))| (origin, Value::Object(rows)))
            .collect())
    }

    pub(in crate::report_cache::backfill) fn upgrades(
        &mut self,
        _root: &Path,
        targets: &Value,
        fact_keys: &Value,
    ) -> Result<(Rows, Rows)> {
        self.raw_order.clear();
        self.upgrade_order.clear();
        let plan = self.current;
        let seeds = &plan["compiler_dag"]["seeds"];
        let mut by_origin = BTreeMap::<String, BTreeMap<&str, &str>>::new();
        if let Some(owners) = seeds.get("owners") {
            for (name, address) in owners.as_object().ok_or("invalid compiler seed owners")? {
                let address = address.as_str().ok_or("invalid compiler seed address")?;
                let seed = &seeds["rows"][address];
                let Ok(origin) = base::version_source(field(seed, "version")?, false, true) else {
                    continue;
                };
                if !self.native.contains(name)
                    && truthy(&seed["assembly"])
                    && plan["source"] != origin
                {
                    by_origin
                        .entry(origin.to_owned())
                        .or_default()
                        .insert(name, address);
                }
            }
        }
        let mut inherited = Rows::new();
        let mut raw = Rows::new();
        if by_origin.is_empty() {
            return Ok((inherited, raw));
        }
        let mathlib = field(plan, "mathlib")?;
        let sources: Vec<_> = by_origin.keys().cloned().collect();
        // The history reader can fail after emitting valid rows. Consume none
        // until it succeeds, then decode just one catalog at a time.
        let mut stream = tempfile::tempfile()?;
        self.reader.catalogs(mathlib, &sources, &mut stream)?;
        stream.rewind()?;
        let mut raw_by_origin = BTreeMap::new();
        let catalogs =
            serde_json::Deserializer::from_reader(BufReader::new(stream)).into_iter::<Historical>();
        for item in catalogs {
            let Historical {
                source,
                keys,
                units: catalog_reader::Ordered(rows),
            } = item?;
            let sources = by_origin
                .remove(&source)
                .ok_or("unexpected historical Report source")?;
            if rows.is_empty() {
                continue;
            }
            let Some(owner) = self.plan(&source)? else {
                continue;
            };
            if !keys.is_object() {
                return Err("missing historical Report keys".into());
            }
            let mut observed = BTreeSet::new();
            let mut upgraded = Rows::new();
            let mut previous = Vec::new();
            for (key, prior) in rows {
                let Some(unit) = units(&owner)?.get(&key) else {
                    continue;
                };
                if units(plan)?.contains_key(&key) {
                    continue;
                }
                let members = strings(&unit["members"])?;
                if !whole_unit(members.len(), |i| -> Result<bool> {
                    let name = members[i];
                    let Some(&address) = sources.get(name) else {
                        return Ok(false);
                    };
                    Ok(strings(&seeds["rows"][address]["members"])?.contains(&name)
                        && field(&owner["targets"][name], "key")?
                            == field(&plan["targets"][name], "key")?)
                })? {
                    continue;
                }
                let (names, facts) = report_inputs(&members, targets, fact_keys)?;
                if names.is_empty() || prior["members"] != json!(names) {
                    continue;
                }
                let inputs = names
                    .iter()
                    .map(|name| Ok((name.as_str(), field(&keys, name)?)))
                    .collect::<Result<Vec<_>>>()?;
                if !whole_unit(inputs.len(), |i| -> Result<bool> {
                    let (name, key) = inputs[i];
                    Ok(field(&targets[name], "key")? == key)
                })? || !truthy(&facts)
                {
                    continue;
                }
                catalog::validate(&key, &prior, mathlib, &inputs)?;
                // Observe every selected asset before rejecting a different
                // receipt. A bad second manifest must still fail the read.
                let addresses: BTreeSet<_> = members.iter().map(|n| sources[n]).collect();
                let mut matches = true;
                for address in addresses {
                    observed.insert(address);
                    let origins = self.origins(&owner, &seeds["rows"][address])?;
                    matches &= origins.get(&key) == Some(&prior["compiler_receipt"]);
                }
                if matches {
                    let row = unit_row(
                        &key,
                        &prior["compiler_receipt"],
                        &plan["mathlib"],
                        targets,
                        &names,
                        &facts,
                    )?;
                    upgraded.insert(key.clone(), row);
                    previous.push((key, field(&prior, "id")?.to_owned(), prior));
                }
            }
            println!("Inherited Report source {source}: {} matching whole units, {} compiler assembly manifests.", upgraded.len(), observed.len());
            if !upgraded.is_empty() {
                inherited.insert(source.clone(), Value::Object(upgraded));
                raw_by_origin.insert(source, previous);
            }
        }
        // Legacy catalogs arrive after modern ones. Source order, not fetch
        // order, determines precedence and the original raw restore slots.
        let mut flat = Names::new();
        for rows in raw_by_origin.into_values() {
            for (key, id, prior) in rows {
                if flat.insert(key.clone()) {
                    self.upgrade_order.push(key);
                }
                if raw.insert(id.clone(), prior).is_none() {
                    self.raw_order.push(id);
                }
            }
        }
        Ok((inherited, raw))
    }
}

#[derive(Deserialize)]
struct Historical {
    source: String,
    // Empty and noncoherent histories have no candidate rows to bind.
    #[serde(default)]
    keys: Value,
    units: catalog_reader::Ordered,
}

fn report_inputs(members: &[&str], targets: &Value, fact_keys: &Value) -> Result<(Names, Value)> {
    let mut names = Names::new();
    let mut facts = Rows::new();
    for &name in members {
        let target = targets.get(name).ok_or("missing Report target")?;
        if target.get("report_inputs").is_some() {
            names.insert(name.to_owned());
            if let Some(value) = fact_keys.get(name) {
                facts.insert(name.to_owned(), value.clone());
            }
        }
    }
    Ok((names, Value::Object(facts)))
}

#[cfg(test)]
#[path = "tests.rs"]
mod tests;
