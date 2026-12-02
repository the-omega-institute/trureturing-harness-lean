#![cfg(not(verus_keep_ghost))]

use crate::{cgroup, output, policy};
use serde_json::{json, Value};
use std::{
    collections::BTreeMap,
    env,
    ffi::OsString,
    fs, io,
    path::{Path, PathBuf},
};

pub type Result<T> = std::result::Result<T, String>;
const HISTORICAL: &str = "a2d75f29ea362eb61e56ac2d3fc2c39ba13e1953";
const SCOPES: [(u64, [u64; 4], usize); 3] = [
    (218, [30, 60, 90, 180], 11),
    (219, [30, 60, 90, 180], 11),
    (373, [45, 90, 150, 300], 19),
];
const SCENARIOS: [&str; 4] = ["local", "remote", "partial", "cold"];
const CONFIGS: [(&str, u64); 4] = [("historical", 1), ("lake", 1), ("direct", 1), ("direct", 2)];

pub fn require(condition: bool, error: impl Into<String>) -> Result<()> {
    if condition {
        Ok(())
    } else {
        Err(error.into())
    }
}

pub fn field<'a>(value: &'a Value, key: &str) -> Result<&'a Value> {
    value.get(key).ok_or_else(|| format!("missing {key}"))
}

pub fn natural(value: &Value, key: &str) -> Result<u64> {
    field(value, key)?
        .as_u64()
        .ok_or_else(|| format!("invalid {key}"))
}

pub fn timing(value: &Value, key: &str) -> Result<f64> {
    field(value, key)?
        .as_f64()
        .filter(|n| n.is_finite() && *n >= 0.0)
        .ok_or_else(|| format!("invalid {key}"))
}

fn read(path: &Path) -> Result<Value> {
    let bytes = fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    serde_json::from_slice(&bytes).map_err(|e| format!("{}: {e}", path.display()))
}

fn directories(path: &Path) -> Result<Vec<PathBuf>> {
    let entries = match fs::read_dir(path) {
        Ok(entries) => entries,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(Vec::new()),
        Err(e) => return Err(format!("{}: {e}", path.display())),
    };
    let mut paths = entries
        .map(|entry| entry.map(|e| e.path()))
        .collect::<io::Result<Vec<_>>>()
        .map_err(|e| e.to_string())?;
    paths.sort();
    Ok(paths)
}

fn load(evidence: &Path) -> Result<Vec<Value>> {
    let mut rows = Vec::new();
    for dir in directories(evidence)?.iter().filter(|p| p.is_dir()) {
        for path in directories(dir)? {
            if path.extension().is_some_and(|e| e == "json") {
                rows.push(read(&path)?);
            }
        }
    }
    Ok(rows)
}

fn equal_field(rows: &[&Value], key: &str) -> Result<bool> {
    let Some(first) = rows.first() else {
        return Ok(false);
    };
    let expected = field(first, key)?;
    for row in &rows[1..] {
        if field(row, key)? != expected {
            return Ok(false);
        }
    }
    Ok(true)
}

fn equivalent(group: &[&Value]) -> Result<()> {
    for round in 0..5 {
        let repetition: Vec<_> = group
            .iter()
            .copied()
            .filter(|r| r["round"] == round)
            .collect();
        for key in [
            "consumers",
            "verdicts",
            "snapshot",
            "run",
            "integration",
            "image",
            "input_scope_hash",
            "compiled_sha256",
            "semantic_origins_sha256",
            "source_inputs_sha256",
        ] {
            require(
                equal_field(&repetition, key)?,
                format!("inconsistent {key} in round {round}"),
            )?;
        }
        for old in [true, false] {
            let same_release: Vec<_> = repetition
                .iter()
                .copied()
                .filter(|r| (r["driver"] == "historical") == old)
                .collect();
            for row in &same_release {
                let pin = field(row, "pin")?;
                let issuer = field(pin, "source_sha")?;
                require(
                    (issuer == HISTORICAL) == old,
                    "wrong tools pin for comparison",
                )?;
            }
            for key in [
                "outputs",
                "verdicts",
                "pin",
                "production_origin",
                "added_report_preparation",
            ] {
                require(
                    equal_field(&same_release, key)?,
                    format!("inconsistent {key} for one tools release in round {round}"),
                )?;
            }
        }
        let reports: Vec<_> = repetition
            .iter()
            .map(|r| field(r, "outputs"))
            .collect::<Result<_>>()?;
        for suffix in ["", ".sha256", ".materials.zip", ".input.attestation"] {
            require(
                equal_field(&reports, suffix)?,
                format!("historical and candidate report content differs: {suffix}"),
            )?;
        }
    }
    Ok(())
}

fn complete_rounds(rows: &[&Value]) -> Result<()> {
    let mut mask = 0;
    for row in rows {
        let round = natural(row, "round")?;
        require(round < 5, "missing or duplicate round")?;
        mask = policy::add_round(mask, round as u8).ok_or("missing or duplicate round")?;
    }
    require(mask == 31, "missing or duplicate round")
}

fn median(rows: &[&Value], key: &str) -> Result<Value> {
    let value = |i: usize| timing(rows[i], key).map(|v| v.abs().to_bits());
    let middle = policy::median(value(0)?, value(1)?, value(2)?, value(3)?, value(4)?);
    for row in rows {
        if timing(row, key)?.abs().to_bits() == middle {
            return Ok(field(row, key)?.clone());
        }
    }
    Err(format!("no median for {key}"))
}

fn summarize_sample(rows: &[&Value], driver: &str, workers: u64) -> Result<Value> {
    complete_rounds(rows)?;
    let mut peak = 0;
    let mut memory = true;
    let mut swap_free = true;
    for row in rows {
        let rss = natural(row, "peak_tree_rss_bytes")?;
        peak = peak.max(rss);
        memory &= rss <= natural(row, "memory_limit_bytes")?;
        let swap = field(row, "swap_pages")?
            .as_object()
            .ok_or("invalid swap_pages")?;
        swap_free &= swap.values().all(|p| p.as_u64() == Some(0));
    }
    Ok(
        json!({"driver": driver, "workers": workers, "median_seconds": median(rows, "charged_seconds")?,
        "median_request_seconds": median(rows, "seconds")?, "peak_tree_rss_bytes": peak,
        "memory_within_limit": memory, "swap_free": swap_free}),
    )
}

fn select(candidates: &[Value], budget: u64) -> Result<Value> {
    let (one, two) = (&candidates[2], &candidates[3]);
    let allowed = |c: &Value| c["memory_within_limit"] == true && c["swap_free"] == true;
    let a = timing(one, "median_seconds")?;
    let b = timing(two, "median_seconds")?;
    Ok(
        match policy::select(
            allowed(one),
            allowed(two),
            a <= budget as f64,
            b <= budget as f64,
            a <= b * 1.05,
            b <= a * 1.05,
        ) {
            Some(1) => one.clone(),
            Some(2) => two.clone(),
            _ => Value::Null,
        },
    )
}

fn summary(rows: &[Value], request: bool) -> Result<(Value, bool)> {
    require(
        rows.len() == SCOPES.len() * SCENARIOS.len() * CONFIGS.len() * 5,
        "incomplete evidence set",
    )?;
    let attributed = if request {
        cgroup::validate_set(rows)?
    } else {
        Vec::new()
    };
    let mut series = Vec::new();
    let mut accepted = true;
    for (scope, budgets, partial_count) in SCOPES {
        let group: Vec<_> = rows.iter().filter(|r| r["scope"] == scope).collect();
        equivalent(&group)?;
        let partial: Vec<_> = group
            .iter()
            .copied()
            .filter(|r| r["scenario"] == "partial")
            .collect();
        require(
            equal_field(&partial, "extracted")?
                && partial[0]["extracted"]
                    .as_array()
                    .is_some_and(|v| v.len() == partial_count),
            "partial cache omitted a different set of modules between rounds",
        )?;
        for (scenario, budget) in SCENARIOS.into_iter().zip(budgets) {
            let mut candidates = Vec::new();
            let mut alternative = Vec::new();
            for (driver, workers) in CONFIGS {
                let sample: Vec<_> = rows
                    .iter()
                    .enumerate()
                    .filter(|(_, r)| {
                        r["scope"] == scope
                            && r["scenario"] == scenario
                            && r["driver"] == driver
                            && r["workers"] == workers
                    })
                    .collect();
                let sample_rows: Vec<_> = sample.iter().map(|(_, r)| *r).collect();
                let evaluation = summarize_sample(&sample_rows, driver, workers)?;
                if request {
                    let mut group = evaluation.clone();
                    group["swap_free"] = json!(sample.iter().all(|(i, _)| attributed[*i]));
                    alternative.push(group);
                }
                candidates.push(evaluation);
            }
            let choice = select(&candidates, budget)?;
            let mut record = json!({"scope": scope, "scenario": scenario, "budget": budget,
                "candidates": candidates, "selected": choice});
            if request {
                let choice = select(&alternative, budget)?;
                accepted &= !choice.is_null();
                record["request_cgroup"] = json!({"candidates": alternative, "selected": choice});
            } else {
                accepted &= !choice.is_null();
            }
            series.push(record);
        }
    }
    Ok((json!(series), accepted))
}

fn run(args: impl Iterator<Item = OsString>) -> Result<()> {
    let mut args = args.peekable();
    if args.peek().is_some_and(|s| s == "--help") {
        println!("trureturing-scoped-benchmark-summary summary --evidence DIR --output FILE [--request-cgroup]");
        return Ok(());
    }
    require(
        args.next().is_some_and(|s| s == "summary"),
        "expected summary command",
    )?;
    let mut request = false;
    let mut paths = BTreeMap::new();
    while let Some(flag) = args.next() {
        match flag.to_str() {
            Some("--request-cgroup") => request = true,
            Some("--evidence" | "--output") => {
                let path = args
                    .next()
                    .ok_or_else(|| format!("missing value for {flag:?}"))?;
                require(
                    paths.insert(flag, PathBuf::from(path)).is_none(),
                    "duplicate argument",
                )?;
            }
            _ => return Err(format!("unrecognized argument {flag:?}")),
        }
    }
    let path = |arg: &str| {
        paths
            .get(&OsString::from(arg))
            .map(PathBuf::as_path)
            .ok_or_else(|| format!("missing argument {arg}"))
    };
    let rows = load(path("--evidence")?)?;
    let (summary, accepted) = summary(&rows, request)?;
    let archive = output::render(&summary, false);
    fs::write(path("--output")?, archive).map_err(|e| e.to_string())?;
    print!("{}", output::render(&summary, true));
    require(
        accepted,
        "one or more ARM medians missed the acceptance budget",
    )
}

pub(crate) fn entry() -> std::process::ExitCode {
    match run(env::args_os().skip(1)) {
        Ok(()) => std::process::ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("ValueError: {error}");
            std::process::ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn summary_validates_samples_without_a_candidate_checkout() {
        let args = [
            "summary",
            "--evidence",
            "nonexistent-sample-directory",
            "--output",
            "unused-summary.json",
        ];
        assert_eq!(
            super::run(args.into_iter().map(Into::into)),
            Err("incomplete evidence set".to_string())
        );
    }
}
