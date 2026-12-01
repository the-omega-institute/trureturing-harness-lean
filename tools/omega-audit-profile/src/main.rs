mod policy;

use serde::{Deserialize, Serialize};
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
    units: BTreeMap<String, Unit>,
}

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "lowercase")]
enum Unit {
    Audit {
        module: String,
        #[serde(default)]
        basis_only: bool,
        #[serde(default)]
        basis: Vec<String>,
        owners: Vec<String>,
        #[serde(default)]
        comparisons: Vec<String>,
    },
    #[serde(other)]
    Other,
}

#[derive(Serialize)]
struct Profile {
    load: usize,
    audit_stage: u8,
}

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

fn profile(keys: &[String], units: &BTreeMap<String, Unit>) -> Result<Profile> {
    let mut imports: BTreeMap<(&str, &[String]), BTreeSet<&String>> = BTreeMap::new();
    for key in keys {
        let unit = units
            .get(key)
            .ok_or_else(|| format!("unknown unit {key}"))?;
        if let Unit::Audit {
            module,
            basis_only,
            basis,
            owners,
            comparisons,
        } = unit
        {
            let basis = if *basis_only {
                std::slice::from_ref(module)
            } else {
                basis.as_slice()
            };
            for backend in comparisons {
                imports.entry((backend, basis)).or_default().extend(owners);
            }
        }
    }

    let mut total = 0usize;
    let mut largest = 0;
    let mut hosted = 0;
    let mut paired = 0;
    for (&(backend, basis), owners) in &imports {
        let size = basis
            .len()
            .checked_add(owners.len())
            .ok_or("audit group too large")?;
        total = total.checked_add(size).ok_or("audit load too large")?;
        largest = largest.max(size);
        if backend == "hosted" {
            hosted = hosted.max(size);
            if let Some(strict) = imports.get(&("strict", basis)) {
                paired = paired.max(owners.intersection(strict).count());
            }
        }
    }
    Ok(Profile {
        load: total.checked_add(largest).ok_or("audit load too large")?,
        audit_stage: policy::audit_stage(hosted, paired),
    })
}

fn run() -> Result<()> {
    let mut args = env::args_os().skip(1);
    let path = args.next().ok_or("expected the frozen plan path")?;
    if args.next().is_some() {
        return Err("expected one plan path and an array of batches on stdin".into());
    }
    let plan: Plan = serde_json::from_slice(&fs::read(path)?)?;
    let batches: Vec<Vec<String>> = serde_json::from_reader(io::stdin().lock())?;
    let profiles = batches
        .iter()
        .map(|keys| profile(keys, &plan.compiler_dag.units))
        .collect::<Result<Vec<_>>>()?;
    serde_json::to_writer(io::stdout().lock(), &profiles)?;
    Ok(())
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
