use crate::policy;
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::io;
use std::mem;

#[derive(Deserialize)]
struct Scope {
    targets: Vec<String>,
    paths: Option<Vec<String>>,
    definitions: Option<BTreeMap<String, Vec<String>>>,
}

type ReportBatch<'a> = (Vec<&'a str>, Vec<&'a str>);

fn target_size(target: &str) -> usize {
    target.chars().count() + 1
}

fn plan(scope: &Scope, limit: usize) -> Result<Vec<ReportBatch<'_>>, Box<dyn Error>> {
    if scope.targets.is_empty() {
        return Ok(Vec::new());
    }
    if scope
        .targets
        .iter()
        .map(|root| target_size(root))
        .sum::<usize>()
        <= limit
    {
        let paths = scope
            .paths
            .as_ref()
            .ok_or("missing paths in report scope")?;
        return Ok(vec![(
            scope.targets.iter().map(String::as_str).collect(),
            paths.iter().map(String::as_str).collect(),
        )]);
    }

    let definitions = scope
        .definitions
        .as_ref()
        .ok_or("missing report definitions")?;
    let owned: BTreeSet<_> = definitions.values().flatten().collect();
    let documents = definitions
        .iter()
        .map(|(path, roots)| (Some(path.as_str()), roots.as_slice()));
    let standalone = scope
        .targets
        .iter()
        .filter(|root| !owned.contains(root))
        .map(|root| (None, std::slice::from_ref(root)));
    let mut batches = Vec::new();
    let mut targets = BTreeSet::new();
    let mut paths = Vec::new();
    let mut used = 0;
    for (path, roots) in documents.chain(standalone) {
        let group: BTreeSet<&str> = roots.iter().map(String::as_str).collect();
        let extra = group
            .difference(&targets)
            .map(|root| target_size(root))
            .sum();
        if policy::split_before_group(!targets.is_empty(), used, extra, limit) {
            batches.push((
                mem::take(&mut targets).into_iter().collect(),
                mem::take(&mut paths),
            ));
            used = group.iter().map(|root| target_size(root)).sum();
        } else {
            used += extra;
        }
        targets.extend(group);
        if let Some(path) = path {
            paths.push(path);
        }
    }
    if !targets.is_empty() {
        batches.push((targets.into_iter().collect(), paths));
    }
    Ok(batches)
}

pub fn print(limit: usize) -> Result<(), Box<dyn Error>> {
    let scope: Scope = serde_json::from_reader(io::stdin().lock())?;
    serde_json::to_writer(io::stdout().lock(), &plan(&scope, limit)?)?;
    println!();
    Ok(())
}
