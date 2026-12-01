use crate::{origin, policy, Plan, Result};
use serde::Deserialize;
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::{self, Write},
    path::Path,
    process::Command,
};

#[derive(Deserialize)]
struct Batch {
    wave: u64,
    #[serde(default)]
    deferred: bool,
    keys: Option<Vec<String>>,
}

#[derive(Deserialize)]
pub(super) struct Assignment {
    keys: Vec<String>,
}

pub(super) fn assigned_modules(plan: &Plan, row: Assignment) -> Result<BTreeSet<String>> {
    let mut selected = BTreeSet::new();
    for key in row.keys {
        let raw = plan
            .compiler_dag
            .units
            .get(&key)
            .ok_or_else(|| format!("unknown assigned unit {key}"))?;
        let unit: Value = serde_json::from_str(raw.get())?;
        if needs_product(&unit)? {
            selected.insert(unit["module"].as_str().ok_or("missing module")?.to_owned());
        }
    }
    Ok(selected)
}

fn module_part(part: &str) -> bool {
    let mut bytes = part.bytes();
    bytes
        .next()
        .is_some_and(|c| c == b'_' || c.is_ascii_alphabetic())
        && bytes.all(|c| c == b'_' || c == b'\'' || c.is_ascii_alphanumeric())
}

pub(super) fn needs_product(unit: &Value) -> Result<bool> {
    let module = unit["module"].as_str().ok_or("missing module")?;
    let mut parts = module.split('.');
    let root = parts.next().unwrap_or_default();
    let kind = unit["kind"].as_str().ok_or("missing unit kind")?;
    if kind == "compile" && unit.get("backend").is_none() {
        return Err("missing compile backend".into());
    }
    let backend = unit["backend"].as_str().unwrap_or_default();
    let facet = unit
        .get("facet")
        .map_or("olean", |value| value.as_str().unwrap_or_default());
    if !policy::local_compiler_product(
        kind.as_bytes(),
        backend.as_bytes(),
        facet.as_bytes(),
        root.as_bytes(),
    ) {
        return Ok(false);
    }
    let source = format!("{}.lean", module.replace('.', "/"));
    if !parts.all(module_part) || unit["source"] != source {
        return Err(format!("invalid product compiler source for {module}").into());
    }
    Ok(true)
}

fn matrix(peers: Vec<Value>, tail: &str) -> String {
    if peers.is_empty() && tail.is_empty() {
        return String::new();
    }
    json!({"peers": {"include": peers}, "tail": tail}).to_string()
}

pub(super) fn load<B: serde::de::DeserializeOwned>(
    path: &Path,
) -> Result<(origin::Origin, u64, Plan, BTreeMap<String, B>)> {
    let bytes = fs::read(path)?;
    let (origin, attempt) = origin::read_origin_for_bytes(path, &bytes)?;
    let checkout = Command::new("git")
        .args(["rev-parse", "--verify", "HEAD"])
        .output()?;
    if !checkout.status.success() || std::str::from_utf8(&checkout.stdout)?.trim_end() != origin.sha
    {
        return Err("current compiler artifact checkout differs from Omega plan".into());
    }
    let plan: Plan = serde_json::from_slice(&bytes)?;
    let batches = serde_json::from_slice(&fs::read(path.with_file_name("workers.json"))?)?;
    Ok((origin, attempt, plan, batches))
}

pub(super) fn split(path: &Path) -> Result<()> {
    let (_, _, plan, batches) = load::<Batch>(path)?;
    let mut independent = Vec::new();
    let mut products = Vec::new();
    let mut tail = String::new();
    for (name, batch) in batches {
        match policy::first_wave_tail(batch.wave, batch.deferred) {
            None => continue,
            Some(true) => {
                tail = name;
                continue;
            }
            Some(false) => {}
        }
        let mut any_product = false;
        for key in batch.keys.ok_or("missing assigned units")? {
            let raw = plan
                .compiler_dag
                .units
                .get(&key)
                .ok_or_else(|| format!("unknown assigned unit {key}"))?;
            any_product |= needs_product(&serde_json::from_str(raw.get())?)?;
        }
        let peers = if any_product {
            &mut products
        } else {
            &mut independent
        };
        peers.push(json!({"batch": name}));
    }
    let mut output = io::stdout().lock();
    writeln!(output, "wave0-independent={}", matrix(independent, ""))?;
    writeln!(output, "wave0-products={}", matrix(products, ""))?;
    writeln!(output, "wave0-tail={}", matrix(Vec::new(), &tail))?;
    Ok(())
}
