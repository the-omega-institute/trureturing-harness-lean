//! Reconstruct the compiler coordinator's pending lanes for one source.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok ==> planned && fresh && id@.len() == 64,
    ok ==> forall|i:int| 0 <= i < 64 ==>
        (('0' as u8) <= (#[trigger] id@[i]) <= ('9' as u8) || ('a' as u8) <= id@[i] <= ('f' as u8))
))]
fn pending_key(id: &[u8], planned: bool, fresh: bool) -> bool {
    planned && fresh && crate::publication_policy::lowercase_hex(id, 64)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (index < count && fresh && mapped)
))]
fn physical_lane(index: u64, count: u64, fresh: bool, mapped: bool) -> bool {
    index < count && fresh && mapped
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (fresh && (scheduled || received))
))]
fn covered_dependency(fresh: bool, scheduled: bool, received: bool) -> bool {
    fresh && (scheduled || received)
}

#[cfg_attr(verus_keep_ghost, verus_spec(yes => ensures
    yes == (resume && !coherent)
))]
fn historical_resume(resume: bool, coherent: bool) -> bool {
    resume && !coherent
}

#[cfg_attr(verus_keep_ghost, verus_spec(yes => ensures
    yes == (resume && !coherent && members > 0 && recovered == members)
))]
fn omit_unit(resume: bool, coherent: bool, members: usize, recovered: usize) -> bool {
    historical_resume(resume, coherent) && members > 0 && recovered == members
}

#[cfg_attr(verus_keep_ghost, verus_spec(yes => ensures
    yes == (resume && !coherent && has_seeds)
))]
fn update_seeds(resume: bool, coherent: bool, has_seeds: bool) -> bool {
    historical_resume(resume, coherent) && has_seeds
}

#[cfg_attr(verus_keep_ghost, verus_spec(yes => ensures
    yes == (resume && coherent)
))]
fn retain_receipts(resume: bool, coherent: bool) -> bool {
    resume && coherent
}

enum Refresh {
    Receipts,
    Pending,
    Resume,
}

#[cfg_attr(verus_keep_ghost, verus_spec(mode => ensures
    (mode is Receipts) == !shards,
    (mode is Pending) == (shards && !resume),
    (mode is Resume) == (shards && resume)
))]
fn refresh_mode(resume: bool, shards: bool) -> Refresh {
    if !shards {
        Refresh::Receipts
    } else if resume {
        Refresh::Resume
    } else {
        Refresh::Pending
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(yes => ensures
    yes == (missing > 0)
))]
fn pending_lane(missing: usize) -> bool {
    missing > 0
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (count > 0 && count == distinct && units != shards)
))]
fn valid_scope(count: usize, distinct: usize, units: bool, shards: bool) -> bool {
    count > 0 && count == distinct && units != shards
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (groups > 0 && groups <= 256 && received == distinct)
))]
fn scope_request(groups: usize, received: usize, distinct: usize) -> bool {
    groups > 0 && groups <= 256 && received == distinct
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (lane < count && groups > 0 && groups == distinct)
))]
fn assigned_lane(lane: usize, count: usize, groups: usize, distinct: usize) -> bool {
    lane < count && groups > 0 && groups == distinct
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (coherent && count > 0 && count == distinct && last < lanes)
))]
fn assigned_batch(
    coherent: bool,
    count: usize,
    distinct: usize,
    last: usize,
    lanes: usize,
) -> bool {
    coherent && count > 0 && count == distinct && last < lanes
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (requested > 0 && completed == requested)
))]
fn complete_batch(requested: usize, completed: usize) -> bool {
    requested > 0 && completed == requested
}

#[cfg_attr(verus_keep_ghost,verus_spec(yes => ensures
    yes == (!complete && assembled)
))]
fn needs_assembly(complete: bool, assembled: bool) -> bool {
    !complete && assembled
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (coherent && unique && assigned == completed + pending)
))]
fn worker_layout(
    coherent: bool,
    unique: bool,
    assigned: usize,
    completed: usize,
    pending: usize,
) -> bool {
    coherent && unique && completed <= assigned && assigned - completed == pending
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::compiler_receipts::runtime::{
        Selected, assembly_rows, assigned_results, checked_results, complete_rows,
        verify_refreshed_receipts,
    };
    use crate::module_promotion::runtime::{
        checked_compiler_plan, coherent_units, compiler_receipts, expand, load_splits,
        recover_rows, unit_entries, validate_compiler_plan, verify_checkout,
    };
    use crate::module_publication::runtime::check_publisher;
    use crate::staged_compiler::runtime::matches_plan;
    use serde::Serialize;
    use serde_json::ser::{CompactFormatter, Formatter};
    use serde_json::{Map, Value, json};
    use std::{
        borrow::Cow,
        collections::{BTreeMap, BTreeSet},
        env,
        ffi::{OsStr, OsString},
        fs,
        io::{self, Write},
        path::PathBuf,
        process::ExitCode,
    };

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    type Rows = Map<String, Value>;
    type Splits = BTreeMap<String, Value>;

    fn rows(v: &Value) -> Result<&Rows> {
        v.as_object().ok_or_else(|| "expected compiler map".into())
    }
    fn text(v: &Value) -> Result<&str> {
        v.as_str().ok_or_else(|| "expected compiler name".into())
    }
    fn names(v: &Value) -> Result<Vec<&str>> {
        v.as_array()
            .ok_or("expected compiler list")?
            .iter()
            .map(text)
            .collect()
    }

    fn recover(plan: &mut Value, selected: Option<&Selected>) -> Result<(Splits, Rows)> {
        plan["source_only"] = json!(true);
        let original = if let Some(units) = selected {
            let ready = assembly_rows(plan, units, true)?;
            Some(std::mem::replace(&mut plan["shards"], ready))
        } else {
            None
        };
        let splits = if rows(&plan["shards"])?.is_empty() {
            Splits::new()
        } else {
            load_splits(plan)?
        };
        if let Some(original) = original {
            plan["shards"] = original;
        }
        expand(plan, splits.clone())?;
        // An unassembled child still belongs to a pending lane, but has no
        // content address to look up until its inputs are known.
        let mut ready = if let Some(units) = selected {
            assembly_rows(plan, units, true)?
        } else {
            plan["shards"].clone()
        };
        if selected.is_some() {
            let scoped = plan["shards"]
                .as_object_mut()
                .ok_or("missing compiler shards")?;
            for (group, row) in rows(&ready)? {
                scoped.insert(group.clone(), row.clone());
            }
        }
        let mut complete = Rows::new();
        let inherited = rows(&plan["inherited"])?;
        let remaining = ready.as_object_mut().ok_or("missing compiler shards")?;
        remaining.retain(|name, shard| {
            if let Some(row) = inherited
                .get(name)
                .filter(|r| matches_plan(r, shard, false))
            {
                complete.insert(name.clone(), row.clone());
                return false;
            }
            true
        });
        if !remaining.is_empty() {
            let all = std::mem::replace(&mut plan["shards"], ready);
            let recovered = recover_rows(plan)?;
            for (name, row) in rows(&recovered)? {
                if matches_plan(row, &plan["shards"][name], false) {
                    complete.insert(name.clone(), row.clone());
                }
            }
            plan["shards"] = all;
        }
        Ok((splits, complete))
    }

    fn recovered_seeds(plan: &Value, complete: &Rows) -> Result<(Rows, Rows)> {
        let mut archives = Rows::new();
        let mut owners = Rows::new();
        for (group, row) in complete {
            let key = format!("{}/{}", text(&row["version"])?, text(&row["asset"])?);
            for name in names(&row["members"])? {
                let target = &plan["targets"][name];
                if target["shard"] != *group {
                    return Err("invalid compiler shard assignment".into());
                }
                if target
                    .get("compiler_input")
                    .is_some_and(|v| v != &target["key"])
                {
                    continue;
                }
                archives.entry(key.clone()).or_insert_with(|| row.clone());
                owners.insert(name.into(), json!(key));
            }
        }
        Ok((archives, owners))
    }

    // Traverse breadth-first in dependency order so each retained unit's
    // list of direct successors follows the coordinator's original order.
    fn collapse(units: &Rows, warm: &Rows, resume: bool, coherent: bool) -> Result<Rows> {
        let mut reverse = BTreeMap::<&str, Vec<&str>>::new();
        let mut pending = BTreeMap::new();
        let mut queue = std::collections::VecDeque::new();
        for (key, unit) in units {
            let deps = names(&unit["deps"])?;
            let mut unique = BTreeSet::new();
            for dep in &deps {
                if !units.contains_key(*dep) || !unique.insert(*dep) {
                    return Err("invalid compiler dependency".into());
                }
                reverse.entry(dep).or_default().push(key);
            }
            if deps.is_empty() {
                queue.push_back(key.as_str())
            }
            pending.insert(key.as_str(), deps.len());
        }
        let mut kept = Rows::new();
        let mut forwarded = BTreeMap::<&str, BTreeSet<&str>>::new();
        while let Some(key) = queue.pop_front() {
            let unit = &units[key];
            let mut parents = BTreeSet::new();
            for dep in names(&unit["deps"])? {
                parents.extend(
                    forwarded
                        .get(dep)
                        .ok_or("missing compiler prerequisite")?
                        .iter()
                        .copied(),
                );
            }
            let members = names(&unit["members"])?;
            if members.is_empty() {
                return Err("empty compiler unit".into());
            }
            let count = members.iter().filter(|m| warm.contains_key(**m)).count();
            if omit_unit(resume, coherent, members.len(), count) {
                forwarded.insert(key, parents);
            } else {
                let mut row = unit.clone();
                row["deps"] = json!(parents);
                row["next"] = json!([]);
                for parent in parents {
                    kept.get_mut(parent).ok_or("unknown compiler parent")?["next"]
                        .as_array_mut()
                        .ok_or("missing successors")?
                        .push(json!(key));
                }
                kept.insert(key.into(), row);
                forwarded.insert(key, BTreeSet::from([key]));
            }
            for &child in reverse.get(key).into_iter().flatten() {
                let n = pending.get_mut(child).ok_or("unknown dependent")?;
                *n -= 1;
                if *n == 0 {
                    queue.push_back(child)
                }
            }
        }
        if forwarded.len() != units.len() {
            return Err("compiler dependency cycle".into());
        }
        Ok(kept)
    }

    fn member_owners(remaining: &Rows) -> Result<BTreeMap<&str, &str>> {
        let mut owners = BTreeMap::new();
        for (key, row) in remaining {
            for name in names(&row["members"])? {
                if owners.insert(name, key.as_str()).is_some() {
                    return Err("duplicate compiler owner".into());
                }
            }
        }
        Ok(owners)
    }

    fn ancestors<'a>(units: &'a Rows, mut stack: Vec<&'a str>) -> Result<BTreeSet<&'a str>> {
        let mut needed = BTreeSet::new();
        while let Some(unit) = stack.pop() {
            if needed.insert(unit) {
                let row = units.get(unit).ok_or("unknown compiler prerequisite")?;
                stack.extend(names(&row["deps"])?);
            }
        }
        Ok(needed)
    }

    fn schedule(plan: &Value, remaining: &Rows, splits: &Splits, complete: &Rows) -> Result<Value> {
        let owners = member_owners(remaining)?;
        let mut lanes = Vec::new();
        let mut units = BTreeSet::new();
        let mut lane_units = Rows::new();
        for (i, lane) in plan["lanes"]
            .as_array()
            .ok_or("missing lanes")?
            .iter()
            .enumerate()
        {
            let mut stack = Vec::new();
            let mut missing = 0;
            for group in names(lane)? {
                let children = match splits.get(group) {
                    Some(split) => rows(split)?.keys().map(String::as_str).collect(),
                    None => vec![group],
                };
                for child in children {
                    if complete.contains_key(child) {
                        continue;
                    }
                    missing += 1;
                    for name in names(&plan["shards"][child]["members"])? {
                        if let Some(&key) = owners.get(name) {
                            stack.push(key)
                        }
                    }
                }
            }
            if pending_lane(missing) {
                let needed = ancestors(remaining, stack)?;
                lanes.push(i);
                lane_units.insert(i.to_string(), json!(needed));
                units.extend(needed);
            }
        }
        Ok(json!({"lanes":lanes,"units":units,"lane_units":lane_units}))
    }

    fn run_lane(source: &str, mut plan: Value, lane: usize, checked: &Value) -> Result<()> {
        verify_checkout(source)?;
        let lanes = plan["lanes"].as_array().ok_or("missing compiler lanes")?;
        let groups = names(lanes.get(lane).ok_or("unknown compiler lane")?)?;
        let mut scoped = Rows::new();
        for group in &groups {
            let row = plan["shards"].get(*group).ok_or("unknown assigned shard")?;
            scoped.insert(group.to_string(), row.clone());
        }
        if !assigned_lane(lane, lanes.len(), groups.len(), scoped.len()) {
            return Err("invalid compiler lane".into());
        }
        let groups: Vec<String> = groups.into_iter().map(str::to_owned).collect();
        let mut selected = Selected::new();
        for (key, row) in rows(checked)? {
            let id = row.get("cache_id").map(text).transpose()?.unwrap_or(key);
            selected.insert(
                key.clone(),
                (id.to_owned(), text(&row["sha256"])?.to_owned()),
            );
        }
        let all = std::mem::replace(&mut plan["shards"], Value::Object(scoped));
        let (splits, complete) = recover(&mut plan, Some(&selected))?;
        let mut assigned = Vec::new();
        for group in &groups {
            if let Some(split) = splits.get(group) {
                assigned.extend(rows(split)?.keys());
            } else {
                assigned.push(group);
            }
        }
        let mut pending = Vec::new();
        for &name in &assigned {
            let done = complete.contains_key(name);
            if needs_assembly(done, plan["shards"][name].get("assembly").is_some()) {
                pending.push(name);
            } else if !done {
                return Err(format!("missing receipts for compiler shard {name}").into());
            }
        }
        verify_checkout(source)?;
        let mut seen = BTreeSet::new();
        let mut unique = true;
        for entry in plan["lanes"].as_array().ok_or("missing compiler lanes")? {
            for group in names(entry)? {
                unique &= seen.insert(group);
            }
        }
        if !worker_layout(
            plan["compiler_dag"]["coherent"] == true,
            unique,
            assigned.len(),
            complete.len(),
            pending.len(),
        ) {
            return Err("invalid coherent compiler lane".into());
        }
        if !pending.is_empty() {
            crate::module_publication::runtime::check_compiler_worker()?;
            let scoped = std::mem::replace(&mut plan["shards"], all);
            // Recovery already expanded the selected targets. Keep other lanes reserved.
            let remaining = plan["shards"].as_object_mut().ok_or("missing shards")?;
            for group in &groups {
                remaining.remove(group);
            }
            for (group, row) in rows(&scoped)? {
                if remaining.insert(group.clone(), row.clone()).is_some() {
                    return Err("recovered shard collides with another lane".into());
                }
            }
            plan["lanes"][lane] = json!(assigned);
            let mut inputs = crate::compiler_receipts::runtime::restore_inputs(
                &plan,
                &json!([]),
                checked.clone(),
            )?;
            let dag = &plan["compiler_dag"];
            let layout = crate::compiler_workers::runtime::Layout::planned(dag)?;
            let modules = layout.modules();
            let archive = crate::module_promotion::runtime::ArchivePlan {
                source: source.to_owned(),
                layout: &layout,
                rows: inputs["rows"].take(),
                owners: inputs["owners"].take(),
                fallbacks: inputs["fallbacks"].take(),
            };
            let mut installed = Vec::new();
            for group in pending {
                let members: Vec<String> =
                    serde_json::from_value(plan["shards"][group]["members"].clone())?;
                if !crate::assigned_units::runtime::install(
                    &archive,
                    &mut installed,
                    &members,
                    false,
                    false,
                )? {
                    return Err("missing compiler shard input".into());
                }
                crate::module_promotion::runtime::publish_group(
                    &plan, checked, modules, group, lane,
                )?;
            }
        }
        Ok(())
    }

    struct Selection<'a> {
        pending: Value,
        resume_plan: Cow<'a, Value>,
    }

    fn execute(path: &OsStr, resume: bool) -> Result<Selection<'static>> {
        let (source, plan) = checked_compiler_plan(path)?;
        select_pending(&source, Cow::Owned(plan), resume)
    }

    fn select_pending<'a>(
        source: &str,
        mut original: Cow<'a, Value>,
        resume: bool,
    ) -> Result<Selection<'a>> {
        let mut plan = original.as_ref().clone();
        let coherent = plan["compiler_dag"]["coherent"] == true;
        let mut receipts = None;
        let selected = if coherent {
            let entries = unit_entries(&plan)?;
            let mut parts = Vec::new();
            let selected = coherent_units(&mut plan, &entries, &mut parts)?;
            if retain_receipts(resume, coherent) {
                receipts = Some(complete_rows(&plan, &selected, &entries, &parts)?);
            }
            Some(selected)
        } else {
            None
        };
        let (splits, complete) = recover(&mut plan, selected.as_ref())?;
        let (archives, warm) = recovered_seeds(&plan, &complete)?;
        let empty = Rows::new();
        let units = plan["compiler_dag"]
            .get("units")
            .map(rows)
            .transpose()?
            .unwrap_or(&empty);
        let remaining = collapse(units, &warm, resume, coherent)?;
        let mut pending = schedule(&plan, &remaining, &splits, &complete)?;
        if let Some(receipts) = receipts {
            pending["receipts"] = receipts;
        }
        if update_seeds(
            resume,
            coherent,
            original["compiler_dag"].get("seeds").is_some(),
        ) {
            let dag = &mut original.to_mut()["compiler_dag"];
            dag["units"] = Value::Object(remaining);
            for (field, entries) in [("rows", archives), ("owners", warm)] {
                dag["seeds"][field]
                    .as_object_mut()
                    .ok_or("invalid compiler seeds")?
                    .extend(entries);
            }
        }
        verify_checkout(source)?;
        Ok(Selection {
            pending,
            resume_plan: original,
        })
    }

    fn query(args: &[OsString]) -> Result<Value> {
        let (path, resume) = match args {
            [path] => (path, false),
            [path, option] if option == "--resume" => (path, true),
            _ => return Err("usage: compiler-pending-shards PLAN [--resume]".into()),
        };
        let Selection {
            pending,
            resume_plan,
        } = execute(path, resume)?;
        if resume {
            Ok(json!({"pending":pending,"resume_plan":resume_plan}))
        } else {
            Ok(pending)
        }
    }

    pub fn run(args: &[OsString]) -> ExitCode {
        write_result(query(args))
    }

    fn scan_pending(plan: &Value, resume: bool) -> Result<Value> {
        let source = validate_compiler_plan(plan)?;
        Ok(select_pending(&source, Cow::Borrowed(plan), resume)?.pending)
    }

    pub(crate) fn refresh(
        plan: &Value,
        resume: bool,
        shards: bool,
    ) -> Result<(Value, Option<Value>)> {
        refresh_with(plan, resume, shards, compiler_receipts, scan_pending)
    }

    fn refresh_with(
        plan: &Value,
        resume: bool,
        shards: bool,
        read_receipts: impl FnOnce(&Value) -> Result<Value>,
        read_pending: impl FnOnce(&Value, bool) -> Result<Value>,
    ) -> Result<(Value, Option<Value>)> {
        let (receipts, pending) = match refresh_mode(resume, shards) {
            Refresh::Receipts => (read_receipts(plan)?, None),
            Refresh::Pending => (read_receipts(plan)?, Some(read_pending(plan, false)?)),
            Refresh::Resume => {
                let mut pending = read_pending(plan, true)?;
                let receipts = pending
                    .as_object_mut()
                    .ok_or("invalid compiler resume snapshot")?
                    .remove("receipts")
                    .ok_or("missing compiler resume receipts")?;
                (receipts, Some(pending))
            }
        };
        verify_refreshed_receipts(plan, &receipts)?;
        Ok((receipts, pending))
    }

    // Match the coordinator's compact json.dumps output.
    struct ResumeFormatter;

    impl Formatter for ResumeFormatter {
        fn write_string_fragment<W: ?Sized + Write>(
            &mut self,
            writer: &mut W,
            fragment: &str,
        ) -> io::Result<()> {
            crate::observer_io::write_ascii(writer, fragment)
        }

        fn write_f64<W: ?Sized + Write>(&mut self, writer: &mut W, value: f64) -> io::Result<()> {
            // Use the reader's shortest decimal digits and Python's notation rules.
            let mut bytes = Vec::new();
            CompactFormatter.write_f64(&mut bytes, value)?;
            let number = std::str::from_utf8(&bytes).map_err(io::Error::other)?;
            let (mantissa, exponent) = match number.split_once('e') {
                Some((mantissa, exponent)) => {
                    (mantissa, exponent.parse::<i32>().map_err(io::Error::other)?)
                }
                None => (number, 0),
            };
            let (sign, mantissa) = mantissa
                .strip_prefix('-')
                .map_or(("", mantissa), |unsigned| ("-", unsigned));
            let point = mantissa.find('.').unwrap_or(mantissa.len()) as i32 + exponent;
            let digits = mantissa.replace('.', "");
            let significant = digits.trim_start_matches('0');
            let point = point - (digits.len() - significant.len()) as i32;
            let digits = significant.trim_end_matches('0');
            if digits.is_empty() {
                return write!(writer, "{sign}0.0");
            }
            let exponent = point - 1;
            if !(-4..16).contains(&exponent) {
                let (first, fraction) = digits.split_at(1);
                let dot = if fraction.is_empty() { "" } else { "." };
                return write!(writer, "{sign}{first}{dot}{fraction}e{exponent:+03}");
            }
            if point <= 0 {
                let zeros = (-point) as usize;
                return write!(writer, "{sign}0.{:0>zeros$}{digits}", "");
            }
            let point = point as usize;
            if point < digits.len() {
                let (integer, fraction) = digits.split_at(point);
                return write!(writer, "{sign}{integer}.{fraction}");
            }
            let zeros = point - digits.len();
            write!(writer, "{sign}{digits}{:0>zeros$}.0", "")
        }
    }

    pub(crate) fn resume_bytes(value: &Value) -> Result<Vec<u8>> {
        let mut bytes = Vec::new();
        value.serialize(&mut serde_json::Serializer::with_formatter(
            &mut bytes,
            ResumeFormatter,
        ))?;
        Ok(bytes)
    }

    fn prepare_resume() -> Result<()> {
        check_publisher(false)?;
        let temp = PathBuf::from(env::var_os("RUNNER_TEMP").ok_or("missing RUNNER_TEMP")?);
        if !temp.is_absolute() {
            return Err("RUNNER_TEMP must be an absolute path".into());
        }
        let path = temp.join("module-plan.json");
        let Selection {
            pending,
            resume_plan,
        } = execute(path.as_os_str(), true)?;
        let directory = temp.join("compiler-resume");
        fs::create_dir_all(&directory)?;
        fs::write(
            directory.join("module-plan.json"),
            resume_bytes(&resume_plan)?,
        )?;
        fs::write(directory.join("pending.json"), resume_bytes(&pending)?)?;
        Ok(())
    }

    /// Prepare the compiler resume plan and pending lanes from the current source checkout.
    pub fn prepare_command() -> ExitCode {
        match prepare_resume() {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("{error}");
                ExitCode::FAILURE
            }
        }
    }

    pub(crate) fn verify_schedule(plan: &Value, pending: &Value, receipts: &Value) -> Result<()> {
        let lanes = plan["lanes"].as_array().ok_or("missing compiler lanes")?;
        check_schedule(
            &plan["compiler_dag"]["units"],
            pending,
            receipts,
            u64::try_from(lanes.len()).ok(),
        )
    }

    fn check_schedule(
        units: &Value,
        pending: &Value,
        receipts: &Value,
        lane_count: Option<u64>,
    ) -> Result<()> {
        let (units, receipts) = checked_results(units, receipts)?;
        let mut keys = BTreeSet::new();
        for key in names(&pending["units"])? {
            if !pending_key(key.as_bytes(), units.contains_key(key), keys.insert(key)) {
                return Err("unknown or duplicate pending compiler unit".into());
            }
        }
        let count = lane_count.ok_or("invalid physical lane count")?;
        let lane_units = rows(&pending["lane_units"])?;
        let lanes = pending["lanes"]
            .as_array()
            .ok_or("expected pending lanes")?;
        // Check canonical decimal keys before using cardinality to exclude extra rows.
        let mut seen = BTreeSet::new();
        for lane in lanes {
            let index = lane.as_u64().ok_or("invalid physical lane")?;
            if !physical_lane(
                index,
                count,
                seen.insert(index),
                lane_units.contains_key(&index.to_string()),
            ) {
                return Err("unknown, duplicate or unmapped pending physical lane".into());
            }
        }
        if lanes.len() != lane_units.len() {
            return Err("missing or unexpected physical lane dependency list".into());
        }
        for deps in keys
            .iter()
            .map(|&key| &units[key]["deps"])
            .chain(lane_units.values())
        {
            let mut distinct = BTreeSet::new();
            for dep in names(deps)? {
                if !covered_dependency(
                    distinct.insert(dep),
                    keys.contains(dep),
                    receipts.contains_key(dep),
                ) {
                    return Err("physical plan omits a compiler prerequisite".into());
                }
            }
        }
        Ok(())
    }

    pub fn schedule_command(path: &OsString) -> ExitCode {
        let check = || {
            let input: Value = serde_json::from_slice(&fs::read(path)?)?;
            check_schedule(
                &input["units"],
                &input["pending"],
                &input["receipts"],
                input["lane_count"].as_u64(),
            )
        };
        match check() {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("{error}");
                ExitCode::FAILURE
            }
        }
    }

    pub(crate) fn receipt_groups(
        plan: &Value,
        receipts: &Value,
        groups: &Value,
    ) -> Result<Vec<Value>> {
        let groups = groups.as_array().ok_or("missing compiler groups")?;
        if groups.is_empty() {
            return Ok(Vec::new());
        }
        let receipts = rows(receipts)?;
        let received = receipts.keys().map(String::as_str).collect();
        scope_keys(
            rows(&plan["compiler_dag"]["units"])?,
            &received,
            groups,
            &plan["lanes"],
            &plan["shards"],
        )?
        .into_iter()
        .map(|keys| {
            let rows = keys
                .into_iter()
                .map(|key| {
                    let row = receipts.get(key).ok_or("missing scoped compiler receipt")?;
                    Ok((key.to_owned(), row.clone()))
                })
                .collect::<Result<Rows>>()?;
            Ok(Value::Object(rows))
        })
        .collect()
    }

    fn scope_keys<'a>(
        units: &'a Rows,
        received: &BTreeSet<&'a str>,
        groups: &'a [Value],
        lanes: &Value,
        shards: &Value,
    ) -> Result<Vec<Vec<&'a str>>> {
        let mut owners = None;
        let mut scopes = Vec::new();
        for group in groups {
            let [phase, values] = group.as_array().ok_or("invalid compiler group")?.as_slice()
            else {
                return Err("expected phase and assignment".into());
            };
            let assignment = values.as_array().ok_or("missing assignment")?;
            let mut roots = Vec::new();
            let mut distinct = BTreeSet::new();
            for value in assignment {
                if phase == "units" {
                    let key = text(value)?;
                    distinct.insert(key.to_owned());
                    roots.push(key);
                } else if phase == "shards" {
                    let lane = usize::try_from(value.as_u64().ok_or("invalid compiler lane")?)?;
                    distinct.insert(lane.to_string());
                    if owners.is_none() {
                        owners = Some(member_owners(units)?);
                    }
                    let by_name = owners.as_ref().ok_or("missing compiler owners")?;
                    // Include assembled pieces: their receipts identify physical splits on retry.
                    for shard in names(&lanes[lane])? {
                        for name in names(&shards[shard]["members"])? {
                            if let Some(&key) = by_name.get(name) {
                                roots.push(key);
                            }
                        }
                    }
                }
            }
            if !valid_scope(
                assignment.len(),
                distinct.len(),
                phase == "units",
                phase == "shards",
            ) {
                return Err("invalid receipt assignment".into());
            }
            let needed = ancestors(units, roots)?;
            scopes.push(needed.intersection(received).copied().collect());
        }
        Ok(scopes)
    }

    fn receipt_scopes(input: &Value) -> Result<Value> {
        let units = rows(&input["units"])?;
        let receipts = names(&input["received"])?;
        let received: BTreeSet<_> = receipts.iter().copied().collect();
        let groups = input["groups"]
            .as_array()
            .ok_or("missing compiler groups")?;
        if !scope_request(groups.len(), receipts.len(), received.len()) {
            return Err("invalid compiler scope request".into());
        }
        Ok(json!(scope_keys(
            units,
            &received,
            groups,
            &input["lanes"],
            &input["shards"],
        )?))
    }

    pub fn scope_command(path: &OsString) -> ExitCode {
        let select = || receipt_scopes(&serde_json::from_slice(&std::fs::read(path)?)?);
        write_result(select())
    }

    pub(crate) fn accept_batch(
        plan: &Value,
        phase: &str,
        assignment: &Value,
        result: &Value,
    ) -> Result<()> {
        assigned_results(
            &plan["compiler_dag"]["units"],
            Some(phase),
            assignment,
            result,
        )
    }

    fn batch(args: &[OsString]) -> Result<Value> {
        use crate::module_promotion::runtime::Scratch;
        let [path, assignment, receipts, result] = args else {
            return Err("usage: run-compiler-shard-batch PLAN ASSIGNMENT RECEIPTS RESULT".into());
        };
        let (source, plan) = checked_compiler_plan(path)?;
        let lanes = plan["lanes"].as_array().ok_or("missing compiler lanes")?;
        let requested: Vec<usize> = serde_json::from_slice(&fs::read(assignment)?)?;
        let unique: BTreeSet<_> = requested.iter().copied().collect();
        if !assigned_batch(
            plan["compiler_dag"]["coherent"] == true,
            requested.len(),
            unique.len(),
            unique.last().copied().unwrap_or(0),
            lanes.len(),
        ) {
            return Err("invalid assigned compiler batch".into());
        }
        let result = std::path::absolute(result)?;
        if result.try_exists()? {
            return Err("compiler batch receipt already exists".into());
        }
        let scratch = Scratch::named(result.parent().ok_or("missing receipt parent")?, "batch")?;
        // Every lane must use the source, assignments and receipts admitted for this batch.
        let checked = crate::compiler_receipts::runtime::checked(
            &plan,
            &serde_json::from_slice(&fs::read(receipts)?)?,
        )?;
        let mut completed = Vec::new();
        for lane in &requested {
            run_lane(&source, plan.clone(), *lane, &checked)?;
            completed.push(*lane);
        }
        verify_checkout(&source)?;
        if !complete_batch(requested.len(), completed.len()) {
            return Err("incomplete compiler batch".into());
        }
        let receipt = json!({"lanes":completed});
        let temporary = scratch.0.join("result.json");
        fs::write(&temporary, serde_json::to_vec(&receipt)?)?;
        fs::hard_link(temporary, result)?;
        Ok(receipt)
    }

    pub fn batch_command(args: &[OsString]) -> ExitCode {
        write_result(batch(args))
    }

    fn write_result(result: Result<Value>) -> ExitCode {
        match result.and_then(|data| {
            Ok(std::io::stdout()
                .lock()
                .write_all(&serde_json::to_vec(&data)?)?)
        }) {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => {
                eprintln!("{e}");
                ExitCode::FAILURE
            }
        }
    }

    #[test]
    fn refresh_uses_the_expected_reads_and_checks_receipts() {
        use std::cell::RefCell;

        let key = "a".repeat(64);
        let unit = json!({"key":"archive","asset":"archive","fingerprint":key,
            "members":["M"],"artifact_kind":"compiler"});
        let plan = json!({"compiler_dag":{"units":{(&key):unit}}});
        let mut receipt = unit;
        receipt["version"] = json!("actions-cache");
        receipt["bytes"] = json!(16);
        receipt["sha256"] = json!("b".repeat(64));
        let fresh = json!({(&key):receipt});
        let pending = json!({"lanes":[]});

        for (resume, shards, reads) in [
            (false, false, &["receipts"][..]),
            (true, false, &["receipts"]),
            (false, true, &["receipts", "pending"]),
            (true, true, &["resume"]),
        ] {
            let calls = RefCell::new(Vec::new());
            let result = refresh_with(
                &plan,
                resume,
                shards,
                |input| {
                    assert_eq!(input, &plan);
                    calls.borrow_mut().push("receipts");
                    Ok(fresh.clone())
                },
                |input, resume| {
                    assert_eq!(input, &plan);
                    calls
                        .borrow_mut()
                        .push(if resume { "resume" } else { "pending" });
                    let mut snapshot = pending.clone();
                    if resume {
                        snapshot["receipts"] = fresh.clone();
                    }
                    Ok(snapshot)
                },
            )
            .unwrap();
            assert_eq!(calls.into_inner().as_slice(), reads);
            assert_eq!(result, (fresh.clone(), shards.then(|| pending.clone())));
        }

        let mut invalid = fresh;
        invalid[&key]["bytes"] = json!(0);
        let error = refresh_with(
            &plan,
            true,
            true,
            |_| panic!("must read a single resume snapshot"),
            |_, _| Ok(json!({"lanes":[],"receipts":invalid})),
        )
        .unwrap_err();
        assert_eq!(
            error.to_string(),
            "compiler receipt differs from planned inputs"
        );
    }
}
