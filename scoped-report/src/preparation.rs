use crate::policy::{PreparationMember, preparation_mask};
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::io;

#[derive(Deserialize)]
struct Scope {
    roots: Vec<String>,
    dependencies: Vec<Dependency>,
}

#[derive(Deserialize)]
struct Dependency {
    module: String,
    imports: Vec<String>,
}

const ENROLLMENT: &str = "LeanInformationAudit.TemplateEnrollment";
const AUDIT_CONTRACTS: [&str; 2] = [
    "LeanInformationAuditInterface.Contract.Catalog",
    "LeanInformationAuditInterface.Contract.Registration",
];

pub fn print_targets() -> Result<(), Box<dyn Error>> {
    let scope: Scope = serde_json::from_reader(io::stdin().lock())?;
    let mut members: BTreeMap<&str, PreparationMember> = BTreeMap::new();
    let mut imports = BTreeSet::new();
    for row in &scope.dependencies {
        members.entry(&row.module).or_default().dependency = true;
        imports.extend(row.imports.iter().map(String::as_str));
    }
    if scope.roots.is_empty() {
        return Err("scoped preparation requires explicit roots".into());
    }
    for root in &scope.roots {
        members
            .get_mut(root.as_str())
            .ok_or("requested root is absent from the checked scope")?
            .requested = true;
    }
    if AUDIT_CONTRACTS
        .iter()
        .any(|name| members.contains_key(name))
    {
        members.entry(ENROLLMENT).or_default().runtime = true;
    }
    for (name, member) in &mut members {
        member.imported = imports.contains(name);
    }
    let (names, observations): (Vec<_>, Vec<_>) = members.into_iter().unzip();
    let targets: Vec<_> = names
        .into_iter()
        .zip(preparation_mask(&observations))
        .filter(|(_, needed)| *needed)
        .map(|(name, _)| format!("+{name}"))
        .collect();
    serde_json::to_writer(io::stdout().lock(), &targets)?;
    Ok(())
}
