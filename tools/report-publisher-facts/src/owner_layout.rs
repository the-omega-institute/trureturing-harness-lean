//! Build and read durable Report owner layouts for a pinned checkout.
use std::collections::{BTreeMap, BTreeSet};
#[cfg(verus_keep_ghost)]
use vstd::{laws_cmp::obeys_cmp, prelude::*};

struct KeyInput<'a> {
    digest: Option<&'a str>,
    // Each decoded input records whether it is in the checkout and is the root itself.
    members: Option<Vec<(bool, bool)>>,
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn exact_members(members: Seq<(bool, bool)>) -> bool {
        (forall|i: int| 0 <= i < members.len() ==> (#[trigger] members[i]).0)
        && (exists|i: int| 0 <= i < members.len() && (#[trigger] members[i]).1)
    }

    spec fn exact_key(row: &KeyInput) -> bool {
        row.digest.is_some() && row.members.is_some()
        && exact_members(row.members.unwrap()@)
        && {
            let bytes = vstd::utf8::encode_utf8(row.digest.unwrap()@);
            bytes.len() == 64 && (forall|i: int| 0 <= i < bytes.len() ==>
                (48 <= #[trigger] bytes[i] <= 57 || 97 <= bytes[i] <= 102))
        }
    }

    spec fn valid_row(row: &Option<KeyInput>) -> bool {
        match row {
            None => true,
            Some(input) => exact_key(input),
        }
    }

    spec fn projected_keys<'a, K>(rows: Seq<(K, Option<KeyInput<'a>>)>, end: nat) -> Map<K, &'a str>
        decreases end,
    {
        if end == 0 {
            Map::empty()
        } else {
            let before = projected_keys(rows, (end - 1) as nat);
            let (name, row) = rows[end as int - 1];
            match row {
                None => before,
                Some(input) => before.insert(name, input.digest.unwrap()),
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok <==> exact_members(members@)))]
fn valid_members(members: &[(bool, bool)]) -> bool {
    let mut root = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= members.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] members@[j]).0,
            root <==> (exists|j: int| 0 <= j < i && (#[trigger] members@[j]).1),
        decreases members.len() - i,
    ))]
    while i < members.len() {
        let (known, is_root) = members[i];
        if !known {
            return false;
        }
        root = root || is_root;
        i += 1;
    }
    root
}

#[cfg_attr(verus_keep_ghost, verus_spec(key => ensures
    key.is_some() <==> exact_key(row),
    key.is_some() ==> key == row.digest,
))]
fn checked_key<'a>(row: &KeyInput<'a>) -> Option<&'a str> {
    let (Some(digest), Some(members)) = (row.digest, &row.members) else {
        return None;
    };
    if crate::policy::report_digest(digest.as_bytes()) && valid_members(members.as_slice()) {
        Some(digest)
    } else {
        None
    }
}

// The JSON object supplies one row per target. The projection consumes all
// report rows and returns the first invalid row before any result is emitted.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires obeys_cmp::<K>(),
    ensures match result {
        Ok(keys) => keys@ == projected_keys(rows@, rows.len() as nat)
            && (forall|j: int| 0 <= j < rows.len() ==> valid_row(&(#[trigger] rows@[j]).1)),
        Err(i) => i < rows.len() && !valid_row(&rows@[i as int].1)
            && (forall|j: int| 0 <= j < i ==> valid_row(&(#[trigger] rows@[j]).1)),
    },
))]
fn project_keys<'a, K: Ord + Copy>(
    rows: &[(K, Option<KeyInput<'a>>)],
) -> Result<BTreeMap<K, &'a str>, usize> {
    let mut keys = BTreeMap::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant obeys_cmp::<K>(), i <= rows.len(),
            keys@ == projected_keys(rows@, i as nat),
            forall|j: int| 0 <= j < i ==> valid_row(&(#[trigger] rows@[j]).1),
        decreases rows.len() - i,
    ))]
    while i < rows.len() {
        let (name, report) = &rows[i];
        if let Some(report) = report {
            let Some(key) = checked_key(report) else {
                return Err(i);
            };
            keys.insert(*name, key);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(valid_row(&rows@[i as int].1));
            assert(keys@ == projected_keys(rows@, (i + 1) as nat)) by {
                reveal_with_fuel(projected_keys, 2);
            }
        }
        i += 1;
    }
    Ok(keys)
}

// A successful claim removes exactly this report from the outstanding keys.
// Compiler-only members do not make claims, even if they have a compiler key.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires obeys_cmp::<K>(),
    ensures
        result == if key.is_none() { Ok(None) }
            else if recorded.is_some() && vstd::utf8::encode_utf8(recorded.unwrap()@)
                == vstd::utf8::encode_utf8(owner@) { Ok(key) }
            else { Err(()) },
        remaining@ == if result.is_ok() && key.is_some() { old(remaining)@.remove(name) }
            else { old(remaining)@ },
))]
fn claim<'a, K: Ord>(
    remaining: &mut BTreeSet<K>,
    name: K,
    key: Option<&'a str>,
    recorded: Option<&str>,
    owner: &str,
) -> Result<Option<&'a str>, ()> {
    if key.is_none() {
        return Ok(None);
    }
    let Some(recorded) = recorded else {
        return Err(());
    };
    if !crate::inspector_rows::equal_bytes(recorded.as_bytes(), owner.as_bytes()) {
        return Err(());
    }
    remaining.remove(&name);
    Ok(key)
}

#[cfg_attr(verus_keep_ghost, verus_spec(complete =>
    requires remaining@.finite(),
    ensures complete <==> remaining@.is_empty(),
))]
fn covers_reports<K>(remaining: &BTreeSet<K>) -> bool {
    remaining.is_empty()
}

#[cfg_attr(verus_keep_ghost, verus_spec(count => ensures
    count == if groups == 0 { Some(0usize) }
        else if workers == 0 || (workers > 256 && groups > 256) { None }
        else if (workers as int) < groups as int { Some(workers as usize) }
        else { Some(groups) },
))]
fn lane_count(workers: u64, groups: usize) -> Option<usize> {
    if groups == 0 {
        Some(0)
    } else if workers == 0 {
        None
    } else {
        let count = if (workers as u128) < groups as u128 {
            workers as usize
        } else {
            groups
        };
        if crate::archives::progress_layout(count, true) {
            Some(count)
        } else {
            None
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures valid <==> run > 0 && attempt > 0))]
fn valid_parent(run: u64, attempt: u64) -> bool {
    run > 0 && attempt > 0
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{keys, run, select_rows};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{claim, covers_reports, lane_count, project_keys, valid_parent, KeyInput};
    use crate::{archives, layout_check, observer_io};
    use serde_json::{json, value::RawValue, Value};
    use std::{
        collections::{BTreeMap, BTreeSet},
        error::Error,
        io::{self, Read, Write},
    };

    type Result<T> = std::result::Result<T, Box<dyn Error>>;

    pub(crate) fn keys(targets: &Value) -> Result<BTreeMap<String, String>> {
        let targets = targets.as_object().ok_or("invalid exact report inputs")?;
        let rows: Vec<_> = targets
            .iter()
            .map(|(name, row)| {
                let report = if row.is_object() && row.get("report_inputs").is_none() {
                    None
                } else {
                    Some(KeyInput {
                        digest: row["key"].as_str(),
                        members: row["report_inputs"].as_array().map(|members| {
                            members
                                .iter()
                                .map(|member| match member.as_str() {
                                    Some(member) => {
                                        (targets.contains_key(member), member == name.as_str())
                                    }
                                    None => (false, false),
                                })
                                .collect()
                        }),
                    })
                };
                (name.as_str(), report)
            })
            .collect();
        let keys = project_keys(&rows)
            .map_err(|i| format!("invalid exact report inputs: {}", rows[i].0))?;
        Ok(keys
            .into_iter()
            .map(|(name, key)| (name.to_owned(), key.to_owned()))
            .collect())
    }

    fn build(
        compiler_plan: &mut Value,
        targets: &Value,
        workers: &Value,
        run: &Value,
        attempt: &Value,
    ) -> Result<Value> {
        let keys = keys(targets)?;
        let mut remaining: BTreeSet<_> = keys.keys().map(String::as_str).collect();
        // The recorded digest uses Python's sorted, compact, ASCII JSON of the original plan.
        compiler_plan.sort_all_objects();
        let shards = compiler_plan["shards"]
            .as_object()
            .ok_or("invalid compiler owner shards")?;
        let mut groups = BTreeMap::new();
        let mut weights = BTreeMap::new();
        for (owner, shard) in shards {
            let mut members = BTreeMap::new();
            for member in shard["members"]
                .as_array()
                .ok_or("invalid compiler owner members")?
            {
                let name = member.as_str().ok_or("invalid compiler owner member")?;
                let key = keys.get(name).map(String::as_str);
                let recorded = compiler_plan["targets"][name]["shard"].as_str();
                if let Some(key) = claim(&mut remaining, name, key, recorded, owner)
                    .map_err(|()| "compiler owner differs from its target")?
                {
                    members.insert(name, key);
                }
            }
            if !members.is_empty() {
                if !layout_check::valid_group(owner, members.len()) {
                    return Err("invalid report owner name or worker count".into());
                }
                weights.insert(owner, members.len());
                groups.insert(owner, json!({"members": members}));
            }
        }
        if !covers_reports(&remaining) {
            return Err("compiler owners omit report targets".into());
        }
        let count = lane_count(workers.as_u64().unwrap_or(0), groups.len())
            .ok_or("invalid report owner name or worker count")?;
        let lanes = if count == 0 {
            json!([])
        } else {
            archives::owner_lanes(json!([count, weights]))?
        };
        if !valid_parent(run.as_u64().unwrap_or(0), attempt.as_u64().unwrap_or(0)) {
            return Err("invalid recorded compiler run or attempt".into());
        }
        Ok(json!({
            "schema": "report-progress-v1",
            "layout_kind": "compiler-owners",
            "source": compiler_plan["source"].as_str().filter(|s| !s.is_empty()).ok_or("missing compiler plan source")?,
            "mathlib": compiler_plan["mathlib"].as_str().filter(|s| !s.is_empty()).ok_or("missing compiler plan mathlib")?,
            "mathlib_version": compiler_plan["mathlib_version"].as_str().filter(|s| !s.is_empty()).ok_or("missing compiler plan mathlib version")?,
            "compiler_plan_digest": observer_io::fingerprint(compiler_plan)?,
            "compiler_parent": {"run": run, "attempt": attempt},
            "groups": groups,
            "lanes": lanes,
        }))
    }

    fn decode(raw: &RawValue) -> Result<Value> {
        Ok(serde_json::from_str(raw.get())?)
    }

    // Extensions have no bearing on the saved keys. Borrow their raw JSON
    // so that deep metadata never enters the recursive Value decoder.
    pub(crate) fn select_rows(raw: &RawValue, names: &[&str]) -> Result<Value> {
        if !raw.get().starts_with('{') {
            return Ok(Value::Null);
        }
        let rows: BTreeMap<String, &RawValue> = serde_json::from_str(raw.get())?;
        let mut result = serde_json::Map::new();
        for (id, row) in rows {
            let mut selected = Value::Null;
            if row.get().starts_with('{') {
                let fields: BTreeMap<String, &RawValue> = serde_json::from_str(row.get())?;
                selected = json!({});
                for &name in names {
                    if let Some(value) = fields.get(name) {
                        selected[name] = decode(value)?;
                    }
                }
            }
            result.insert(id, selected);
        }
        Ok(Value::Object(result))
    }

    fn target_rows(raw: &RawValue) -> Result<Value> {
        select_rows(raw, &["key", "report_inputs"])
    }

    fn saved_layout(raw: &RawValue, reuse: bool) -> Result<Value> {
        if !raw.get().starts_with('{') {
            return Ok(Value::Null);
        }
        let fields: BTreeMap<String, &RawValue> = serde_json::from_str(raw.get())?;
        let mut layout = json!({});
        for field in [
            "schema",
            "layout_kind",
            "source",
            "mathlib",
            "compiler_plan_digest",
            "compiler_parent",
            "lanes",
        ] {
            if let Some(value) = fields.get(field) {
                layout[field] = decode(value)?;
            }
        }
        if reuse {
            if let Some(version) = fields.get("mathlib_version") {
                layout["mathlib_version"] = decode(version)?;
            }
        }
        if let Some(groups) = fields.get("groups") {
            let kind = layout["layout_kind"].as_str().unwrap_or_default();
            let names: &[&str] = if layout_check::owner_kind(kind.as_bytes()) {
                &["members"]
            } else {
                &["members", "fingerprint", "asset"]
            };
            layout["groups"] = select_rows(groups, names)?;
        }
        Ok(layout)
    }

    fn dispatch(input: &[u8]) -> Result<Value> {
        const INVALID: &str = "invalid report owner layout request";
        let parts: Vec<&RawValue> = serde_json::from_slice(input)?;
        let (operation, args) = parts.split_first().ok_or(INVALID)?;
        match (decode(operation)?.as_str(), args) {
            (Some("keys"), [targets]) => Ok(serde_json::to_value(keys(&target_rows(targets)?)?)?),
            (Some("build"), [plan, targets, workers, run, attempt]) => build(
                &mut decode(plan)?,
                &target_rows(targets)?,
                &decode(workers)?,
                &decode(run)?,
                &decode(attempt)?,
            ),
            (Some("check"), [layout, source, mathlib, targets]) => {
                layout_check::validate(
                    &saved_layout(layout, false)?,
                    &decode(source)?,
                    &decode(mathlib)?,
                    &target_rows(targets)?,
                    None,
                )?;
                Ok(Value::Bool(true))
            }
            (Some("reuse"), [layout, source, mathlib, targets, version]) => {
                layout_check::validate(
                    &saved_layout(layout, true)?,
                    &decode(source)?,
                    &decode(mathlib)?,
                    &target_rows(targets)?,
                    Some(&decode(version)?),
                )?;
                Ok(Value::Bool(true))
            }
            _ => Err(INVALID.into()),
        }
    }

    pub(crate) fn run() -> Result<()> {
        let mut input = Vec::new();
        io::stdin().lock().read_to_end(&mut input)?;
        let mut reply = serde_json::to_vec(&dispatch(&input)?)?;
        reply.push(b'\n');
        let mut out = io::stdout().lock();
        out.write_all(&reply)?;
        out.flush()?;
        Ok(())
    }
}
