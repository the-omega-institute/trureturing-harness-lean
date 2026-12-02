#![cfg(not(verus_keep_ghost))]

use crate::policy;
use crate::summary::{field, natural, require, timing, Result};
use serde_json::{Map, Value};
use std::collections::{BTreeMap, BTreeSet};

const PAGING: [&str; 2] = ["pswpin", "pswpout"];
const COUNTERS: [(&str, &[&str]); 4] = [
    ("paging", &PAGING),
    ("pressure_us", &["some", "full"]),
    ("oom", &["oom", "oom_kill"]),
    ("optional", &[]),
];

fn counters<'a>(data: &'a Value, key: &str, names: &[&str]) -> Result<&'a Map<String, Value>> {
    let values = field(data, key)?
        .as_object()
        .ok_or_else(|| format!("invalid cgroup {key}"))?;
    require(
        names.iter().all(|name| values.contains_key(*name))
            && values.values().all(|v| v.as_u64().is_some()),
        format!("invalid cgroup {key}"),
    )?;
    Ok(values)
}

fn zero(values: &Map<String, Value>) -> bool {
    values.values().all(|v| v.as_u64() == Some(0))
}

fn check_snapshot(data: &Value, initial: bool) -> Result<()> {
    let populated = natural(data, "populated")?;
    let memory = natural(data, "memory_peak")?;
    let swap = natural(data, "swap_peak")?;
    for (key, names) in COUNTERS {
        let values = counters(data, key, names)?;
        require(!initial || zero(values), "cgroup was already used")?;
    }
    require(populated == 0, "incomplete cgroup lifetime")?;
    if initial {
        require(memory == 0 && swap == 0, "cgroup has a previous charge")
    } else {
        require(memory > 0, "request produced no memory charge")
    }
}

fn lower_hex(s: &str) -> bool {
    s.bytes()
        .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

fn boot_id(s: &str) -> bool {
    let groups: Vec<_> = s.split('-').collect();
    groups.len() == 5
        && groups
            .iter()
            .zip([8, 4, 4, 4, 12])
            .all(|(part, n)| part.len() == n && lower_hex(part))
}

fn hierarchy(parent: &str, ancestors: &Value) -> bool {
    if parent.starts_with('/') || parent.split('/').any(|part| part == "..") {
        return false;
    }
    let mut parts: Vec<_> = parent
        .split('/')
        .filter(|p| !p.is_empty() && *p != ".")
        .collect();
    let Some(map) = ancestors.as_object() else {
        return false;
    };
    if map.len() != parts.len() + 1 || !map.contains_key(".") {
        return false;
    }
    while !parts.is_empty() {
        if !map.contains_key(&parts.join("/")) {
            return false;
        }
        parts.pop();
    }
    true
}

fn validate(row: &Value, data: &Value) -> Result<bool> {
    require(
        data["schema"] == 1 && data["status"] == 0,
        "incompatible or failed cgroup sample",
    )?;
    for key in ["pid", "uid", "inode"] {
        require(natural(data, key)? > 0, "invalid request identity")?;
    }
    let name = data["name"]
        .as_str()
        .and_then(|s| s.strip_prefix("report-"));
    require(
        name.is_some_and(|s| s.len() == 32 && lower_hex(s))
            && data["kernel"].as_str().is_some_and(|s| !s.is_empty())
            && data["observer"].as_str().is_some_and(|s| !s.is_empty())
            && data["boot"].as_str().is_some_and(boot_id)
            && data["parent"].is_string(),
        "missing cgroup identity",
    )?;
    let controls = field(data, "controls")?;
    require(
        controls["cgroup.type"] == "domain" && controls.get("memory.max").is_some(),
        "missing effective memory configuration",
    )?;
    require(
        hierarchy(data["parent"].as_str().unwrap(), &data["ancestors"]),
        "incomplete hierarchy",
    )?;
    let start = timing(data, "start_monotonic")?;
    let command = timing(data, "command_seconds")?;
    let lifetime = timing(data, "lifetime_seconds")?;
    require(
        start > 0.0 && command > 0.0 && lifetime >= command && command == timing(row, "seconds")?,
        "invalid request interval",
    )?;

    let before = field(data, "before")?;
    let after = field(data, "after")?;
    check_snapshot(before, true)?;
    check_snapshot(after, false)?;
    for (key, names) in COUNTERS {
        require(
            counters(before, key, names)?
                .keys()
                .eq(counters(after, key, names)?.keys()),
            format!("kernel counters changed: {key}"),
        )?;
    }
    let read_vm = |owner: &Value, key: &str| -> Result<[u64; 2]> {
        let count = counters(owner, key, &PAGING);
        require(
            count.as_ref().is_ok_and(|c| c.len() == PAGING.len()),
            "missing VM swap counters",
        )?;
        let value = field(owner, key)?;
        Ok([natural(value, PAGING[0])?, natural(value, PAGING[1])?])
    };
    let delta = read_vm(row, "swap_pages")?;
    let vm_start = read_vm(data, "vm_before")?;
    let vm_command = read_vm(data, "vm_command_end")?;
    let vm_end = read_vm(data, "vm_end")?;
    for i in 0..PAGING.len() {
        require(
            policy::counter_delta(vm_start[i], vm_command[i], vm_end[i], delta[i]),
            "inconsistent whole-VM counters",
        )?;
    }
    let counters_zero = ["paging", "optional", "oom"]
        .into_iter()
        .all(|key| after[key].as_object().is_some_and(zero));
    Ok(policy::attributed(
        vm_start == vm_end,
        vm_start[1] == vm_end[1],
        natural(after, "swap_peak")?,
        counters_zero,
    ))
}

pub fn validate_set(rows: &[Value]) -> Result<Vec<bool>> {
    require(
        rows.iter().all(|r| r.get("request_cgroup").is_some()),
        "incomplete request cgroup evidence",
    )?;
    require(
        rows.iter().all(|r| {
            r.get("run") == rows[0].get("run") && r.get("integration") == rows[0].get("integration")
        }),
        "mixed ARM runs",
    )?;
    let mut seen = BTreeSet::new();
    let mut per_runner = BTreeMap::new();
    let mut result = Vec::with_capacity(rows.len());
    for row in rows {
        let data = field(row, "request_cgroup")?;
        result.push(validate(row, data)?);
        let boot = data["boot"].as_str().unwrap();
        let name = data["name"].as_str().unwrap();
        require(seen.insert((boot, name)), "reused request cgroup")?;
        let runner = (natural(row, "scope")?, natural(row, "round")?);
        let mut config: Vec<_> = [
            "kernel",
            "boot",
            "uid",
            "parent",
            "observer",
            "controls",
            "ancestors",
        ]
        .into_iter()
        .map(|key| data[key].clone())
        .collect();
        for key in ["optional", "oom"] {
            config.push(Value::Array(
                counters(&data["before"], key, &[])?
                    .keys()
                    .map(|key| Value::String(key.clone()))
                    .collect(),
            ));
        }
        require(
            per_runner.entry(runner).or_insert_with(|| config.clone()) == &config,
            "inconsistent request accounting in one ARM job",
        )?;
    }
    Ok(result)
}
