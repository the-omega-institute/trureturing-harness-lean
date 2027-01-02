#![cfg(not(verus_keep_ghost))]
use super::{mode, origins, partition, settle, Mode, Names, Result, Rows};
use crate::{
    checkout, checkout_request, coordinator_inputs, coordinator_wave, operation_budget,
    owner_layout,
    policy::report_hex,
    poll::monotonic_ns,
    publication_policy::clean_checkout,
    report_cache::{
        base::Reader,
        batch, catalog_checkout, catalog_reader, catalog_writer, evidence_base, inventory,
        listing::Listing,
        physical::Physical,
        request,
        restore::{self, Recovery},
        reuse::{self, Lane},
        reuse_units,
        unit_restore::Downloads,
        warm::truthy,
    },
};
use serde::Deserialize;
use serde_json::{json, value::RawValue, Value};
use std::{
    collections::BTreeMap,
    env, fs,
    path::Path,
    process::Command,
    time::{Duration, Instant},
};

type Pairs = Vec<(String, Value)>;
type Addresses = BTreeMap<String, String>;
const WIDTH: usize = 16;
const RETRY: &str = "Report unit backfill has unconfirmed units; retry the same protected source";

fn environment(key: &str) -> String {
    env::var(key).unwrap_or_default()
}

pub(crate) fn run() -> Result<()> {
    reuse::supervised(
        "TRURETURING_REPORT_BACKFILL_PARENT",
        "report-backfill",
        || {
            let count = backfill(
                &env::current_dir()?,
                &env::args().nth(3).ok_or("missing Report source")?,
            )?;
            println!("Verified {count} previously published module reports.");
            Ok(())
        },
        || Ok(|| Ok(())),
    )
}

pub(in crate::report_cache) fn pinned(root: &Path, source: &str) -> Result<bool> {
    if !report_hex(source.as_bytes(), 40) {
        return Ok(false);
    }
    let git = |args: &[&str]| -> Result<Vec<u8>> {
        let out = Command::new("git").args(args).current_dir(root).output()?;
        if !out.status.success() {
            return Err("cannot inspect Report checkout".into());
        }
        Ok(out.stdout)
    };
    let head = git(&["rev-parse", "--verify", "HEAD"])?;
    let status = git(&[
        "status",
        "--porcelain=v1",
        "--untracked-files=all",
        "--",
        "*.lean",
        "lean-toolchain",
        "*lake-manifest.json",
        "*lakefile.toml",
        "Meta/tools-release.json",
        "lean-report-inputs.json",
        "src/D5Checks/*.py",
        "src/OmegaChecks/*.py",
    ])?;
    if !status.is_empty() {
        return Err("compile inputs differ from the checked-out commit".into());
    }
    Ok(clean_checkout(
        source.as_bytes(),
        head.trim_ascii(),
        &status,
    ))
}

pub(in crate::report_cache) fn deadline() -> Result<Instant> {
    let raw = env::var_os("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS");
    let seconds = operation_budget::operation_timeout(raw.as_ref().map(|s| s.as_encoded_bytes()))
        .ok_or("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS must be 1..21600")?;
    Ok(Instant::now() + Duration::from_secs(seconds.into()))
}

fn backfill(root: &Path, source: &str) -> Result<usize> {
    if !request::publisher(&environment, &environment("GITHUB_EVENT_NAME"))
        || environment("INPUT_OPERATION") != "backfill"
    {
        return Err("only the protected generation publisher can stage a checkpoint".into());
    }
    env::var("GITHUB_RUN_ID")?;
    env::var("GITHUB_RUN_ATTEMPT")?;
    if !pinned(root, source)? {
        return Err("report cache backfill requires the exact pinned checkout".into());
    }
    if environment("TRURETURING_REPORT_CACHE").is_empty() {
        return Err("report cache backfill requires the Actions Cache transport".into());
    }
    let limit = deadline()?;
    let mut reports = Reader::for_backfill()?;
    let version = format!("lean-modules-{source}-report");
    let legacy = reports.document(&version, "report-progress-v1.json")?;
    let owners = reports.document(&version, "report-compiler-owners-v1.json")?;
    let mut compiler = Reader::for_backfill()?;
    let plan = compiler
        .document(&format!("lean-modules-{source}"), "compiler-plan-v2.json")?
        .unwrap_or_default();
    let exact = environment("REPORT_PUBLISHED_BACKFILL") == "true";
    let route = mode(
        exact,
        truthy(&plan["compiler_dag"]["coherent"]),
        truthy(&plan) || legacy.is_some() || owners.is_some(),
    );
    let mathlib = match route {
        Mode::Reject => {
            return Err("exact Report unit backfill requires a coherent compiler plan".into())
        }
        Mode::Empty => return Ok(0),
        Mode::History => catalog_checkout::publication_mathlib(root)?,
        Mode::Units => field(&plan, "mathlib")?.to_owned(),
    };
    let projection = catalog_checkout::ordinary(root)?;
    let modules = coordinator_wave::module_rows(&projection)?;
    let targets = &projection["targets"];
    let build = root.join(".lake/build");
    let legacy = legacy.as_ref().filter(|r| truthy(r));
    let owners = owners.as_ref().filter(|r| truthy(r));
    if matches!(route, Mode::History) {
        let wanted: Names = object(targets)?
            .iter()
            .filter(|(_, v)| v.get("report_inputs").is_some())
            .map(|(k, _)| k.clone())
            .collect();
        let (rows, selections) = match legacy {
            Some(layout) => restore::matching(layout, source, &mathlib, &wanted, targets)?,
            None => (json!({}), BTreeMap::new()),
        };
        let mut verified = Names::new();
        if let Some(layout) = owners {
            let scratch = tempfile::tempdir()?;
            verified.extend(
                Recovery::new(root, &modules, targets, source, &mathlib, scratch.path())?.owners(
                    &mut reports,
                    layout,
                    &wanted,
                )?,
            );
        }
        if !selections.is_empty() {
            verified.extend(
                Recovery::new(root, &modules, targets, source, &mathlib, &build)?.verified(
                    &mut reports,
                    &rows,
                    &selections,
                )?,
            );
        }
        return Ok(verified.len());
    }

    fs::create_dir_all(root.join(".lake"))?;
    checkout_request::verify_plan(root.to_str().ok_or("invalid Report root")?, source, &plan)?;
    if !checkout::matches(&plan["targets"], targets) {
        return Err(checkout_request::INPUTS.into());
    }
    let (receipts, missing) = receipts(&plan, source, targets)?;
    let official = reports.publication(&version, false)?;
    if exact && official.is_none() {
        return Err("exact Report backfill requires a published Report".into());
    }
    if official.is_some() && missing {
        return Err("Published Report backfill is missing compiler unit receipts".into());
    }
    let (keys, parents) =
        coordinator_wave::fact_graph(root, targets, &owner_layout::keys(targets)?)?;
    let native = coordinator_wave::select(&plan, targets, &receipts, &keys)?;
    let mut history = origins::History::new(&plan, limit)?;
    let mut catalog = Catalog::default();
    if exact {
        catalog.load(&mathlib, Some(source), limit)?;
    }
    let facts = json!(keys);
    let (upgrades, raw) = if official.is_some() && !keys.is_empty() {
        history.upgrades(root, targets, &facts)?
    } else {
        (Rows::new(), Rows::new())
    };
    let mut known = Vec::new();
    let mut units = Rows::new();
    for pair in &native {
        let key = pair[0].as_str().ok_or("missing Report unit")?;
        known.push(key.to_owned());
        units.insert(key.to_owned(), pair[1].clone());
    }
    let mut rows = flatten(&upgrades)?;
    for key in history.upgrade_order() {
        if !units.contains_key(key) {
            known.push(key.clone());
        }
        units.insert(
            key.clone(),
            rows.remove(key).ok_or("missing upgraded Report unit")?,
        );
    }
    let originals = ordered(&raw, history.raw_order())?;
    let mut work = Work {
        root,
        source,
        mathlib: &mathlib,
        plan: &plan,
        targets,
        native: &native,
        keys: &facts,
        checked: false,
        official,
        owners,
        legacy,
        reports,
        compiler,
        recovery: Recovery::new(root, &modules, targets, source, &mathlib, &build)?,
        listing: Listing::default(),
        present: Addresses::new(),
        catalog,
        limit,
        confirmed: Names::new(),
        disk: Names::new(),
        published: Names::new(),
        units,
        order: known.clone(),
        lane: Lane {
            source: source.into(),
            lane: 0,
            width: 1,
            modules: modules.clone(),
            targets: Value::Null,
            scope: json!({}),
            plan: json!({"fact_graph":[keys,parents]}),
        },
    };
    let mut roots = Names::new();
    if work.official.is_some() && !keys.is_empty() {
        roots = origins::content_roots(root, &plan)?;
        roots.retain(|n| keys.contains_key(n));
    }
    if roots.is_empty() {
        return work.known(known, &upgrades, &originals);
    }
    work.remove_hits(&mut roots)?;
    let priority: Names = known
        .iter()
        .filter(|k| intersects(&work.units[*k], &roots))
        .cloned()
        .collect();
    let mut count = work.known(priority.iter().cloned().collect(), &upgrades, &originals)?;
    let mut covered: Names = work.units.values().flat_map(fact_names).cloned().collect();
    let remaining: Vec<_> = roots.difference(&covered).cloned().collect();
    for chunk in remaining.chunks(WIDTH) {
        let demanded =
            history.demanded(&chunk.iter().cloned().collect(), targets, &facts, &covered)?;
        let rows = flatten(&demanded)?;
        if rows.is_empty() {
            continue;
        }
        for key in history.demand_order() {
            if !work.units.contains_key(key) {
                work.order.push(key.clone());
            }
        }
        covered.extend(rows.values().flat_map(fact_names).cloned());
        work.units.extend(rows);
        count += work.recover(history.demand_order(), &demanded, &[], true, false)?;
    }
    let (plans, headers, lookups) = history.counts();
    println!("Report origin recovery: {} explicit roots after live fact hits, {plans} historical plans, {headers} distinct assemblies, {lookups} distinct member lookups.",roots.len());
    known.retain(|k| !priority.contains(k));
    Ok(count + work.known(known, &upgrades, &originals)?)
}

fn field<'a>(row: &'a Value, name: &str) -> Result<&'a str> {
    row.get(name)
        .and_then(Value::as_str)
        .ok_or_else(|| format!("missing Report {name}").into())
}
fn object(row: &Value) -> Result<&Rows> {
    row.as_object()
        .ok_or_else(|| "invalid Report mapping".into())
}
fn fact_names(row: &Value) -> impl Iterator<Item = &String> {
    row["facts"].as_object().into_iter().flat_map(|m| m.keys())
}
fn intersects(row: &Value, roots: &Names) -> bool {
    fact_names(row).any(|n| roots.contains(n))
}
fn flatten(groups: &Rows) -> Result<Rows> {
    let mut rows = Rows::new();
    for group in groups.values() {
        rows.extend(object(group)?.clone());
    }
    Ok(rows)
}
fn ordered(rows: &Rows, keys: &[String]) -> Result<Pairs> {
    keys.iter()
        .map(|k| Ok((k.clone(), rows.get(k).ok_or("unknown Report unit")?.clone())))
        .collect()
}

fn receipts(plan: &Value, source: &str, targets: &Value) -> Result<(Pairs, bool)> {
    let mut expected = Names::new();
    for (key, row) in object(&plan["compiler_dag"]["units"])? {
        for name in Vec::<&str>::deserialize(&row["members"])? {
            if targets
                .get(name)
                .ok_or("missing Report target")?
                .get("report_inputs")
                .is_some()
            {
                expected.insert(key.clone());
                break;
            }
        }
    }
    if expected.is_empty() {
        return Ok((vec![], false));
    }
    let limit = deadline()?;
    let mut inventory = inventory::Backfill::new(limit);
    let mut physical = Physical::assigned(Reader::for_physical(limit)?, source, Rows::new())?;
    for refresh in [false, true] {
        if refresh {
            inventory.snapshot()?;
        }
        let parts = physical.checkpoints(plan)?;
        let entries = inventory.entries()?;
        let (order, _, _, mut verified) =
            coordinator_inputs::receipt_rows(plan, Some(&entries), &parts)?;
        let missing = expected.iter().any(|k| verified.get(k).is_none());
        if !missing || refresh {
            return Ok((
                order
                    .into_iter()
                    .map(|k| {
                        let row = verified[&k].take();
                        (k, row)
                    })
                    .collect(),
                missing,
            ));
        }
    }
    Err("unreachable Report inventory state".into())
}

#[derive(Default)]
struct Catalog {
    body: Option<Box<RawValue>>,
    source_only: bool,
}

impl Catalog {
    fn load(&mut self, mathlib: &str, source: Option<&str>, limit: Instant) -> Result<()> {
        if self.body.is_some() {
            return Ok(());
        }
        let mut pending = None;
        let mut reader = catalog_reader::Reader {
            mathlib: catalog_reader::commit(mathlib)?,
            attempt: &mut |a, b| batch::final_read(a, b, &mut pending),
            environment: &environment,
        };
        let (catalog, only) = match source {
            Some(id) => reader.recovery(id, limit)?,
            None => (reader.read(None, true)?, false),
        };
        let body = match catalog {
            Some(c) => String::from_utf8(c.body)?,
            None => "null".to_owned(),
        };
        self.body = Some(RawValue::from_string(body)?);
        self.source_only = only;
        Ok(())
    }
    fn groups(&self) -> Result<Vec<Value>> {
        let prior: Value =
            serde_json::from_str(self.body.as_ref().ok_or("missing catalog lookup")?.get())?;
        if prior.is_null() {
            return Ok(vec![]);
        }
        let mut groups = vec![prior["units"].clone()];
        if let Some(inherited) = prior.get("inherited") {
            for pair in inherited.as_array().ok_or("invalid inherited catalog")? {
                groups.push(pair[1].clone());
            }
        }
        Ok(groups)
    }
}

struct Work<'a> {
    root: &'a Path,
    source: &'a str,
    mathlib: &'a str,
    plan: &'a Value,
    targets: &'a Value,
    native: &'a [Value],
    keys: &'a Value,
    checked: bool,
    official: Option<Value>,
    owners: Option<&'a Value>,
    legacy: Option<&'a Value>,
    reports: Reader,
    compiler: Reader,
    recovery: Recovery<'a>,
    listing: Listing,
    present: Addresses,
    catalog: Catalog,
    limit: Instant,
    confirmed: Names,
    disk: Names,
    published: Names,
    units: Rows,
    order: Vec<String>,
    lane: Lane,
}

impl Work<'_> {
    fn refresh(&mut self) -> Result<()> {
        let reports = &self.reports;
        self.present = self
            .listing
            .refresh(
                true,
                |n| reports.report_listing_page(true, true, n),
                monotonic_ns,
            )?
            .clone();
        Ok(())
    }

    fn remove_hits(&mut self, roots: &mut Names) -> Result<()> {
        self.catalog.load(self.mathlib, None, self.limit)?;
        let mut active = BTreeMap::new();
        let groups = self.catalog.groups()?;
        for group in &groups {
            for row in object(group)?.values().filter(|v| intersects(v, roots)) {
                active.insert(field(row, "id")?, row);
            }
        }
        if !active.is_empty() {
            self.refresh()?;
        }
        for (id, row) in active {
            if self.present.contains_key(id) {
                for (name, key) in object(&row["facts"])? {
                    if self.keys.get(name) == Some(key) {
                        roots.remove(name);
                    }
                }
            }
        }
        Ok(())
    }

    fn known(
        &mut self,
        keys: Vec<String>,
        upgrades: &Rows,
        raw: &[(String, Value)],
    ) -> Result<usize> {
        if keys.len() <= WIDTH {
            return self.recover(&keys, upgrades, raw, false, false);
        }
        self.refresh()?;
        let hits = keys
            .iter()
            .map(|k| Ok(self.present.contains_key(field(&self.units[k], "id")?)))
            .collect::<Result<Vec<_>>>()?;
        let (live, cold) = partition(&hits);
        let select =
            |indices: &[usize]| indices.iter().map(|&i| keys[i].clone()).collect::<Vec<_>>();
        let mut total = self.recover(&select(&live), upgrades, raw, false, true)?;
        for batch in cold.chunks(WIDTH) {
            total += self.recover(&select(batch), upgrades, raw, false, false)?;
        }
        Ok(total)
    }

    fn publish(&mut self, upgrades: &Rows, written: &Names) -> Result<()> {
        for k in written {
            self.confirmed
                .insert(field(&self.units[k], "id")?.to_owned());
        }
        self.catalog.load(self.mathlib, None, self.limit)?;
        let mut names = Names::new();
        let mut planned = BTreeMap::new();
        for pair in self.native {
            names.extend(Names::deserialize(&pair[1]["members"])?);
        }
        let mut groups = Vec::new();
        for (origin, rows) in upgrades {
            let group = object(rows)?;
            let keys: Vec<_> = self
                .order
                .iter()
                .filter(|k| group.contains_key(*k))
                .cloned()
                .collect();
            groups.push((origin, ordered(group, &keys)?));
        }
        // The first demand for an origin fixes its catalog position. JSON
        // object iteration alone would silently sort different sources.
        let positions: BTreeMap<_, _> =
            self.order.iter().enumerate().map(|(i, k)| (k, i)).collect();
        groups.sort_by_key(|(_, rows)| rows.first().and_then(|(k, _)| positions.get(k)).copied());
        for rows in upgrades.values().chain(self.catalog.groups()?.iter()) {
            for (key, row) in object(rows)? {
                names.extend(Names::deserialize(&row["members"])?);
                names.extend(fact_names(row).cloned());
                if let Some(unit) = self.plan["compiler_dag"]["units"].get(key) {
                    let members = &unit["members"];
                    names.extend(Names::deserialize(members)?);
                    planned.insert(key.clone(), members);
                }
            }
        }
        let mut targets = BTreeMap::new();
        let mut facts = BTreeMap::new();
        for name in &names {
            if let Some(row) = self.targets.get(name) {
                targets.insert(name, (&row["key"], row.get("report_inputs").is_some()));
            }
            if let Some(key) = self.keys.get(name) {
                facts.insert(name, key);
            }
        }
        let live: Names = self
            .present
            .keys()
            .chain(&self.confirmed)
            .cloned()
            .collect();
        let request = json!({"source":self.source,"mathlib":self.mathlib,"units":self.native,
            "targets":targets,"present":live,"facts":facts,"planned":planned,"upgrades":groups});
        let mut pending = None;
        self.catalog.body = Some(catalog_writer::backfill(
            request,
            self.catalog
                .body
                .take()
                .ok_or("missing protected catalog state")?,
            self.catalog.source_only,
            &mut |args, seconds| batch::final_read(args, seconds, &mut pending),
        )?);
        Ok(())
    }

    fn recover(
        &mut self,
        keys: &[String],
        upgrades: &Rows,
        raw: &[(String, Value)],
        official_only: bool,
        listed: bool,
    ) -> Result<usize> {
        if keys.is_empty() {
            return Ok(0);
        }
        if !listed {
            self.refresh()?;
        }
        let mut missing = Vec::new();
        let mut ids = Rows::new();
        let mut wanted = Names::new();
        for key in keys {
            let row = &self.units[key];
            if self.present.contains_key(field(row, "id")?) {
                continue;
            }
            missing.push(key.clone());
            ids.insert(key.clone(), row["id"].clone());
            wanted.extend(Names::deserialize(&row["members"])?);
        }
        if missing.is_empty() {
            self.publish(upgrades, &Names::new())?;
            return Ok(0);
        }
        if let Some(report) = self.official.as_ref().filter(|_| !self.checked) {
            let parent = self
                .compiler
                .publication(&format!("lean-modules-{}", self.source), true)?
                .filter(|r| r["source"] == self.source && report["source"] == self.source)
                .ok_or("backfill requires the same published compiler source")?;
            evidence_base::validate_report_pair(report, &parent, field(report, "mathlib")?)?;
            self.checked = true;
        }
        let local = if official_only {
            &self.published
        } else {
            &self.disk
        };
        let mut restored: Names = wanted.intersection(local).cloned().collect();
        let mut pending = None;
        let mut downloads = Downloads::new()?;
        let lane = &mut self.lane;
        lane.scope = json!({"unit_ids":ids,"addresses":self.present});
        lane.plan["report_units"] =
            Value::Object(ordered(&self.units, &missing)?.into_iter().collect());
        if !raw.is_empty() && restored.len() != wanted.len() {
            restored.extend(downloads.reports(
                self.root,
                lane,
                raw,
                &(&wanted - &restored),
                true,
                &mut pending,
            )?);
        }
        self.disk.extend(restored.iter().cloned());
        let mut recover = |names: &Names| -> Result<Names> {
            let local = if official_only {
                &self.published
            } else {
                &self.disk
            };
            let mut recovered: Names = names.intersection(local).cloned().collect();
            if let Some(official) = &self.official {
                let needed = names - &recovered;
                if !needed.is_empty() {
                    let loaded = self
                        .recovery
                        .official(&mut self.reports, official, &needed)?;
                    self.published.extend(loaded.iter().cloned());
                    recovered.extend(loaded);
                }
            } else {
                if let Some(layout) = self.owners {
                    recovered.extend(self.recovery.owners(&mut self.reports, layout, names)?);
                }
                if let Some(layout) = self.legacy.filter(|_| !names.is_subset(&recovered)) {
                    recovered.extend(self.recovery.legacy(
                        &mut self.reports,
                        layout,
                        &(names - &recovered),
                    )?);
                }
            }
            if !official_only && !names.is_subset(&recovered) {
                recovered.extend(self.recovery.actions(&(names - &recovered))?);
            }
            self.disk.extend(recovered.iter().cloned());
            Ok(recovered)
        };
        if !wanted.is_subset(&restored) {
            restored.extend(recover(&(&wanted - &restored))?);
        }
        let mut parents = None;
        let (written, complete) = reuse_units::backfill(
            self.root,
            lane,
            &mut restored,
            &mut |units, names| {
                if !units {
                    return recover(names);
                }
                if parents.is_none() {
                    parents = Some(ordered(&self.units, &self.order)?);
                }
                downloads.reports(
                    self.root,
                    lane,
                    parents.as_deref().unwrap_or_default(),
                    names,
                    true,
                    &mut pending,
                )
            },
            &missing,
        )?;
        drop(downloads);
        let prior = keys.len() - missing.len();
        settle(
            self.official.is_some(),
            written == complete,
            complete.len() == missing.len(),
            !written.is_empty() || prior != 0,
            || self.publish(upgrades, &written),
            || RETRY.into(),
        )?;
        println!(
            "Backfill confirmed {} new units, {prior} already present, {} waiting for reports.",
            written.len(),
            missing.len() - written.len()
        );
        Ok(written
            .iter()
            .map(|k| self.units[k]["members"].as_array().map_or(0, Vec::len))
            .sum())
    }
}
