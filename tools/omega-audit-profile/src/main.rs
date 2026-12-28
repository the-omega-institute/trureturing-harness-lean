mod allocation;
mod policy;

use serde::Deserialize;
use serde_json::value::RawValue;
use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs,
    process::ExitCode,
};

#[derive(Deserialize)]
struct Plan {
    compiler_dag: Dag,
}

#[derive(Deserialize)]
struct Dag {
    units: BTreeMap<String, Box<RawValue>>,
}

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "lowercase")]
enum Unit {
    Audit(Audit),
    Compile,
    #[serde(other)]
    Other,
}

#[derive(Deserialize)]
struct Audit {
    module: String,
    backend: String,
    #[serde(default)]
    basis_only: bool,
    #[serde(default)]
    basis: Vec<String>,
    owners: Option<Vec<String>>,
    #[serde(default)]
    comparisons: Vec<String>,
}

struct Profile {
    load: usize,
    audit_stage: u8,
    tail_weight: usize,
    compiles_with_hosted: bool,
}

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

fn audit_load<'a>(audits: impl IntoIterator<Item = &'a Audit>) -> Result<(usize, u8)> {
    let mut imports: BTreeMap<(&str, &[String]), BTreeSet<&String>> = BTreeMap::new();
    for audit in audits {
        let basis = if audit.basis_only {
            std::slice::from_ref(&audit.module)
        } else {
            audit.basis.as_slice()
        };
        for backend in &audit.comparisons {
            imports.entry((backend, basis)).or_default().extend(
                audit
                    .owners
                    .as_ref()
                    .ok_or("missing owners for audit comparison")?,
            );
        }
    }

    let mut total = 0usize;
    let mut largest = 0;
    let mut hosted = 0;
    let mut paired = 0;
    let mut environments = Vec::new();
    for (&(backend, basis), owners) in &imports {
        let size = basis
            .len()
            .checked_add(owners.len())
            .ok_or("audit group too large")?;
        total = total.checked_add(size).ok_or("audit load too large")?;
        largest = largest.max(size);
        if backend == "hosted" {
            hosted = hosted.max(size);
            let shared = imports
                .get(&("strict", basis))
                .map_or(0, |strict| owners.intersection(strict).count());
            paired = paired.max(shared);
            environments.push((size, shared));
        }
    }

    let mixed = environments
        .iter()
        .enumerate()
        .any(|(host_slot, &(size, _))| {
            environments
                .iter()
                .enumerate()
                .any(|(pair_slot, &(_, shared))| {
                    host_slot != pair_slot && policy::mixed_large(size, shared)
                })
        });
    Ok((
        total.checked_add(largest).ok_or("audit load too large")?,
        policy::audit_stage(hosted, paired, mixed),
    ))
}

fn profile(keys: &[String], units: &BTreeMap<String, Box<RawValue>>) -> Result<Profile> {
    let mut audits = Vec::new();
    let mut compile = false;
    for key in keys {
        let row = units
            .get(key)
            .ok_or_else(|| format!("unknown unit {key}"))?;
        match serde_json::from_str(row.get())? {
            Unit::Audit(audit) => audits.push(audit),
            Unit::Compile => compile = true,
            Unit::Other => (),
        }
    }
    let (load, audit_stage) = audit_load(&audits)?;
    let mut tail_weight = 0;
    if audit_stage == 2 {
        let mut workspaces: BTreeMap<(&str, bool), Vec<&Audit>> = BTreeMap::new();
        for audit in &audits {
            let root = audit.module.split('.').next();
            let reg = matches!(root, Some("Reg" | "LeanInformationAuditInterface"));
            workspaces
                .entry((&audit.backend, reg))
                .or_default()
                .push(audit);
        }
        if workspaces.len() >= 2 {
            let mut weight = keys.len();
            let mut heavy = 0;
            for group in workspaces.values() {
                let (workspace_load, stage) = audit_load(group.iter().copied())?;
                weight = weight
                    .checked_add(workspace_load)
                    .ok_or("workspace load too large")?;
                heavy += usize::from(stage > 0);
            }
            if heavy >= 2 {
                tail_weight = weight;
            }
        }
    }
    Ok(Profile {
        load,
        audit_stage,
        tail_weight,
        compiles_with_hosted: audits.iter().any(|audit| {
            policy::compiles_with_hosted(
                compile,
                audit.basis_only,
                audit.basis.is_empty(),
                audit.comparisons.iter().any(|backend| backend == "hosted"),
            )
        }),
    })
}

fn run() -> Result<()> {
    let mut args = env::args_os().skip(1);
    if args.next().as_deref() != Some(std::ffi::OsStr::new("allocate")) {
        return Err("expected allocate PLAN REMAINING".into());
    }
    let path = args.next().ok_or("expected a plan path")?;
    let seconds = args.next().ok_or("expected the remaining allowance")?;
    if args.next().is_some() {
        return Err("expected allocate PLAN REMAINING".into());
    }
    let plan: Plan = serde_json::from_slice(&fs::read(path)?)?;
    allocation::run(
        plan.compiler_dag,
        seconds.to_str().ok_or("invalid allowance")?,
    )
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("Omega audit profile: {err}");
            ExitCode::from(2)
        }
    }
}
