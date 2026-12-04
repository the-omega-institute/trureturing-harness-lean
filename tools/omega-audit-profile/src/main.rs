mod allocation;
mod artifacts;
mod audit_restore;
mod charge;
mod collection;
mod compiler_context;
mod discovery;
mod environment;
mod origin;
mod pack;
mod plan_units;
mod policy;
mod prepare;
mod products;
mod publication;
mod python_json;
mod reports;
mod restore;
mod seal;
mod trace_json;
mod upload;

use serde::{Deserialize, Serialize};
use serde_json::value::RawValue;
use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs, io,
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

#[derive(Serialize)]
struct Profile {
    load: usize,
    audit_stage: u8,
    tail_weight: usize,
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
    for key in keys {
        let row = units
            .get(key)
            .ok_or_else(|| format!("unknown unit {key}"))?;
        match serde_json::from_str(row.get())? {
            Unit::Audit(audit) => audits.push(audit),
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
    })
}

fn run(mut args: impl Iterator<Item = std::ffi::OsString>) -> Result<()> {
    let first = args.next().ok_or("expected a plan path")?;
    if first == "prepare-allowance" {
        return prepare::run(&args.collect::<Vec<_>>());
    }
    if first == "final-balance" {
        return prepare::final_balance(&args.collect::<Vec<_>>());
    }
    if first == "charge" {
        return charge::run(&args.collect::<Vec<_>>());
    }
    if first == "allocate" {
        let path = args.next().ok_or("expected a plan path")?;
        let seconds = args.next().ok_or("expected the remaining allowance")?;
        if args.next().is_some() {
            return Err("expected allocate PLAN REMAINING".into());
        }
        let plan: Plan = serde_json::from_slice(&fs::read(path)?)?;
        return allocation::run(
            plan.compiler_dag,
            seconds.to_str().ok_or("invalid allowance")?,
        );
    }
    if args.next().is_some() {
        return Err("expected one plan path and an array of batches on stdin".into());
    }
    let plan: Plan = serde_json::from_slice(&fs::read(first)?)?;
    let batches: Vec<Vec<String>> = serde_json::from_reader(io::stdin().lock())?;
    let profiles = batches
        .iter()
        .map(|keys| profile(keys, &plan.compiler_dag.units))
        .collect::<Result<Vec<_>>>()?;
    serde_json::to_writer(io::stdout().lock(), &profiles)?;
    Ok(())
}

fn main() -> ExitCode {
    let mut args = env::args_os().skip(1).peekable();
    let (result, failure_code) = if args.next_if(|name| name == "restore-audit-cache").is_some() {
        if args.next().is_some() {
            (Err("expected restore-audit-cache".into()), 2)
        } else {
            (audit_restore::restore(), 1)
        }
    } else if args
        .next_if(|name| name == "collect-audit-upload")
        .is_some()
    {
        match args.collect::<Vec<_>>().as_slice() {
            [parts] => (upload::collect(parts.as_ref()), 1),
            _ => (Err("expected collect-audit-upload PARTS".into()), 2),
        }
    } else if args
        .next_if(|name| name == "prepare-audit-upload")
        .is_some()
    {
        if args.next().is_none() {
            (upload::prepare(), 1)
        } else {
            (Err("expected prepare-audit-upload".into()), 2)
        }
    } else if args
        .next_if(|name| name == "write-compiler-version")
        .is_some()
    {
        match args.collect::<Vec<_>>().as_slice() {
            [path] => (discovery::write_version(path.as_ref()), 1),
            _ => (Err("expected write-compiler-version MARKER".into()), 2),
        }
    } else if args
        .next_if(|name| name == "observe-compiler-publication")
        .is_some()
    {
        if args.next().is_none() {
            (discovery::observe(), 1)
        } else {
            (Err("unexpected compiler publication argument".into()), 2)
        }
    } else if args
        .next_if(|name| name == "compiler-index-evidence")
        .is_some()
    {
        match args.collect::<Vec<_>>().as_slice() {
            [version] => (
                version
                    .to_str()
                    .ok_or_else(|| "invalid publication version".into())
                    .and_then(publication::run),
                1,
            ),
            _ => (Err("expected compiler-index-evidence VERSION".into()), 2),
        }
    } else if args.next_if(|name| name == "compiler-version").is_some() {
        match args.collect::<Vec<_>>().as_slice() {
            [marker] => (environment::compiler_version(marker.as_ref()), 1),
            _ => (Err("expected compiler-version MARKER".into()), 2),
        }
    } else if args
        .next_if(|name| name == "restore-current-products")
        .is_some()
    {
        match args.collect::<Vec<_>>().as_slice() {
            [plan, directory, batch, prefix] => match (batch.to_str(), prefix.to_str()) {
                (Some(batch), Some(prefix)) => (
                    restore::run(plan.as_ref(), directory.as_ref(), batch, prefix),
                    1,
                ),
                _ => (Err("invalid Omega batch or product prefix".into()), 1),
            },
            _ => (
                Err("expected restore-current-products PLAN DIRECTORY BATCH PREFIX".into()),
                2,
            ),
        }
    } else if args
        .next_if(|name| name == "pack-current-products")
        .is_some()
    {
        match args.collect::<Vec<_>>().as_slice() {
            [plan, directory] => (pack::run(plan.as_ref(), directory.as_ref()), 1),
            _ => (
                Err("expected pack-current-products PLAN DIRECTORY".into()),
                2,
            ),
        }
    } else if args
        .next_if(|name| name == "split-current-products")
        .is_some()
    {
        match args.collect::<Vec<_>>().as_slice() {
            [plan] => (products::split(plan.as_ref()), 1),
            _ => (Err("expected split-current-products PLAN".into()), 2),
        }
    } else if args
        .next_if(|name| name == "worker-artifact-inputs")
        .is_some()
    {
        match args.collect::<Vec<_>>().as_slice() {
            [plan, selected] => match selected.to_str() {
                Some(selected) => (artifacts::inputs(plan.as_ref(), selected), 1),
                None => (Err("invalid Omega worker name".into()), 1),
            },
            _ => (Err("expected worker-artifact-inputs PLAN BATCH".into()), 2),
        }
    } else if args.next_if(|name| name == "worker-environment").is_some() {
        match args.collect::<Vec<_>>().as_slice() {
            [plan, assignment, seconds, targets] => (
                environment::run(
                    plan.as_ref(),
                    assignment.as_ref(),
                    seconds,
                    targets.as_ref(),
                ),
                1,
            ),
            _ => (
                Err("expected worker-environment PLAN ASSIGNMENT SECONDS TARGETS".into()),
                2,
            ),
        }
    } else if args.next_if(|name| name == "seal").is_some() {
        match args.collect::<Vec<_>>().as_slice() {
            [plan, batch, result] => (seal::run(plan.as_ref(), batch, result.as_ref()), 1),
            _ => (Err("expected seal PLAN BATCH RESULT".into()), 2),
        }
    } else if args
        .next_if(|name| name == "prerequisite-results")
        .is_some()
    {
        match args.collect::<Vec<_>>().as_slice() {
            [plan, batch, parts] => match batch.to_str() {
                Some(batch) => (
                    collection::run(plan.as_ref(), parts.as_ref(), Some(batch)),
                    1,
                ),
                None => (Err("invalid Omega worker name".into()), 1),
            },
            _ => (
                Err("expected prerequisite-results PLAN BATCH PARTS".into()),
                2,
            ),
        }
    } else if args.next_if(|name| name == "verify-results").is_some() {
        match args.collect::<Vec<_>>().as_slice() {
            [plan, parts] => (collection::run(plan.as_ref(), parts.as_ref(), None), 1),
            _ => (Err("expected verify-results PLAN PARTS".into()), 2),
        }
    } else if args.next_if(|name| name == "compiler-context").is_some() {
        match args.collect::<Vec<_>>().as_slice() {
            [root] => (compiler_context::run(root.as_ref()), 1),
            _ => (
                Err("expected compiler-context HOST with JSON inputs on stdin".into()),
                2,
            ),
        }
    } else if args.next_if(|name| name == "plan-unit-rows").is_some() {
        if args.next().is_some() {
            (
                Err("expected plan-unit-rows with a JSON plan on stdin".into()),
                2,
            )
        } else {
            (plan_units::run(), 1)
        }
    } else if args.next_if(|name| name == "collect-reports").is_some() {
        match args.collect::<Vec<_>>().as_slice() {
            [plan, parts, output] => (
                reports::run(plan.as_ref(), parts.as_ref(), output.as_ref()),
                1,
            ),
            _ => (Err("expected collect-reports PLAN PARTS OUTPUT".into()), 2),
        }
    } else {
        (run(args), 2)
    };
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("Omega audit profile: {err}");
            ExitCode::from(failure_code)
        }
    }
}
