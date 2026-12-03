//! Admit the final DAG results and assemble the official axiom report.
use crate::{policy, python_json::Json, Result};
use sha2::{Digest, Sha256};
use std::{
    collections::{btree_map::Entry, BTreeMap, BTreeSet},
    fs,
    io::{self, Write},
    path::{Path, PathBuf},
};

const IDENTITY_FIELDS: [&str; 5] = ["key", "asset", "fingerprint", "members", "artifact_kind"];

fn read_json(path: &Path) -> Result<Json> {
    decode(path, &read(path)?)
}

fn read(path: &Path) -> Result<Vec<u8>> {
    fs::read(path).map_err(|err| format!("{}: {err}", path.display()).into())
}

fn decode(path: &Path, data: &[u8]) -> Result<Json> {
    Json::decode(data).map_err(|err| format!("invalid JSON in {}: {err}", path.display()).into())
}

fn strings(value: &Json) -> Result<BTreeSet<&str>> {
    value.items()?.iter().map(Json::string).collect()
}

fn unexpected_glob_error(error: &io::Error) -> bool {
    !matches!(
        error.kind(),
        io::ErrorKind::NotFound | io::ErrorKind::NotADirectory | io::ErrorKind::PermissionDenied
    )
}

// Match the legacy */result.json, including linked group directories.
fn result_paths(parts: &Path) -> Result<Vec<PathBuf>> {
    let children = match fs::read_dir(parts) {
        Ok(children) => children,
        Err(error) if !unexpected_glob_error(&error) => return Ok(Vec::new()),
        Err(error) => return Err(format!("{}: {error}", parts.display()).into()),
    };
    let mut results = Vec::new();
    for child in children {
        let path = child?.path().join("result.json");
        match fs::symlink_metadata(&path) {
            Ok(_) => results.push(path),
            Err(error) if !unexpected_glob_error(&error) => {}
            Err(error) => return Err(format!("{}: {error}", path.display()).into()),
        }
    }
    results.sort_unstable();
    Ok(results)
}

fn checkpoint(key: &str, unit: &Json, receipts: &BTreeMap<String, Json>) -> Result<String> {
    if unit.get("context").is_none() {
        return Ok(key.to_owned());
    }
    let mut parents = unit
        .field("deps")?
        .items()?
        .iter()
        .map(Json::string)
        .collect::<Result<Vec<_>>>()?;
    parents.sort_unstable();
    let mut dependencies = Vec::with_capacity(parents.len());
    for parent in parents {
        let row = receipts
            .get(parent)
            .filter(|row| row.truthy())
            .ok_or_else(|| format!("compiler checkpoint lacks prerequisite receipt: {parent}"))?;
        dependencies.push(Json::Array(vec![
            Json::String(parent.to_owned()),
            row.field("cache_id")?.clone(),
            row.field("sha256")?.clone(),
        ]));
    }
    let identity = Json::Array(vec![
        Json::String("lean-compiler-checkpoint-v3".into()),
        Json::String(key.to_owned()),
        Json::Array(dependencies),
    ]);
    Ok(sha256(identity.encode(true).as_bytes()))
}

fn sha256(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

#[derive(Clone, Copy)]
struct Audit<'a> {
    module: &'a str,
    basis_only: bool,
}

#[derive(Default)]
struct Reports {
    modes: BTreeMap<String, Json>,
    declarations: BTreeMap<(String, String), Json>,
}

impl Reports {
    fn admit(&mut self, audit: Audit<'_>, row: &Json, path: &Path) -> Result<()> {
        let data = read(path)?;
        let bytes_match = row.get("bytes") == Some(&Json::Integer(data.len().to_string()));
        let digest = row.get("sha256").and_then(Json::as_str).unwrap_or_default();
        if !policy::official_report_digest(bytes_match, digest.as_bytes(), sha256(&data).as_bytes())
        {
            return Err(format!("audit report digest mismatch for {}", audit.module).into());
        }
        let report = decode(path, &data)?;
        let names = strings(report.field("consumerModules")?)?;
        let excluded = report.field("mathlibOnly")?;
        let backend = report
            .get("backend")
            .and_then(Json::as_str)
            .unwrap_or_default();
        if !policy::official_report_members(
            backend.as_bytes(),
            audit.basis_only,
            names.len(),
            names.contains(audit.module),
            excluded
                .fields()?
                .iter()
                .all(|(key, _)| names.contains(key.as_str())),
        ) {
            return Err(format!("incomplete audit report for {}", audit.module).into());
        }
        for name in names {
            let reason = excluded.get(name).unwrap_or(&Json::Null);
            let first = self
                .modes
                .entry(name.to_owned())
                .or_insert_with(|| reason.clone());
            if first != reason {
                return Err(format!("inconsistent backend selection for {name}").into());
            }
        }
        for declaration in report.field("declarations")?.items()? {
            let identity = (
                declaration.field("name")?.string()?.to_owned(),
                declaration.field("module")?.string()?.to_owned(),
            );
            match self.declarations.entry(identity) {
                Entry::Vacant(slot) => {
                    slot.insert(declaration.clone());
                }
                Entry::Occupied(slot) if slot.get() == declaration => {}
                Entry::Occupied(slot) => {
                    return Err(format!(
                        "inconsistent official axiom measurement for {:?}",
                        slot.key()
                    )
                    .into());
                }
            }
        }
        Ok(())
    }

    fn publish(self, output: &Path) -> Result<()> {
        let modules = self.modes.keys().cloned().map(Json::String).collect();
        let exclusions = self
            .modes
            .into_iter()
            .filter(|(_, mode)| !matches!(mode, Json::Null))
            .collect();
        let report = Json::Object(vec![
            ("backend".into(), Json::String("mathlib".into())),
            ("consumerModules".into(), Json::Array(modules)),
            (
                "declarations".into(),
                Json::Array(self.declarations.into_values().collect()),
            ),
            ("mathlibOnly".into(), Json::Object(exclusions)),
        ]);
        let parent = output
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        fs::create_dir_all(parent)?;
        let mut staged = tempfile::NamedTempFile::new_in(parent)?;
        staged.write_all(report.encode(false).as_bytes())?;
        staged.write_all(b"\n")?;
        staged.persist(output)?;
        Ok(())
    }
}

pub(super) fn run(plan: &Path, parts: &Path, output: &Path) -> Result<()> {
    let plan = read_json(plan)?;
    let units = plan.field("compiler_dag")?.field("units")?.fields()?;
    let by_key: BTreeMap<_, _> = units
        .iter()
        .map(|(key, unit)| (key.as_str(), unit))
        .collect();
    let mut expected = BTreeMap::new();
    for (key, unit) in units {
        if unit.field("kind")?.string()? == "audit" {
            expected.insert(
                key.as_str(),
                Audit {
                    module: unit.field("module")?.string()?,
                    basis_only: unit.get("basis_only").is_some_and(Json::truthy),
                },
            );
        }
    }
    let clients: BTreeSet<_> = expected
        .values()
        .filter(|audit| !audit.basis_only)
        .map(|audit| audit.module)
        .collect();
    if clients != strings(plan.field("report_modules")?)?
        || !strings(plan.field("selected")?)?.is_subset(&clients)
    {
        return Err("audit units do not cover the planned consumer closure".into());
    }

    let mut receipts = BTreeMap::new();
    let mut reports = Reports::default();
    let mut remaining = units.len();
    for result in result_paths(parts)? {
        for (key, row) in read_json(&result)?.into_fields()? {
            let Some(unit) = by_key
                .get(key.as_str())
                .filter(|_| !receipts.contains_key(&key))
            else {
                return Err(format!("duplicate or unknown Omega unit {key}").into());
            };
            let matching = IDENTITY_FIELDS
                .iter()
                .all(|field| unit.get(field) == Some(row.get(field).unwrap_or(&Json::Null)));
            remaining = policy::accept_official_identity(remaining, matching)
                .ok_or_else(|| format!("receipt differs from planned Omega unit {key}"))?;
            if let Some(&audit) = expected.get(key.as_str()) {
                let path = result.with_file_name("audits").join(format!("{key}.json"));
                reports.admit(audit, &row, &path)?;
            }
            receipts.insert(key, row);
        }
    }
    if remaining != 0 || !reports.modes.keys().map(String::as_str).eq(clients) {
        return Err("missing Omega unit receipts or module audit reports".into());
    }
    for (key, unit) in units {
        let row = &receipts[key];
        let kind = unit.field("kind")?.string()?;
        let outcome = row.get("outcome").and_then(Json::as_str);
        let positive_integer = row.get("bytes").is_some_and(Json::positive_integer);
        let digest = row.get("sha256").and_then(Json::as_str).unwrap_or_default();
        let invalid = || format!("invalid outcome or prerequisite receipt for {key}");
        // Short-circuit before reading prerequisites, as in the legacy collector.
        if !policy::official_receipt_metadata(
            kind.as_bytes(),
            outcome.map(str::as_bytes),
            positive_integer,
            digest.as_bytes(),
        ) {
            return Err(invalid().into());
        }
        if !policy::official_cache_id(
            row.get("cache_id")
                .and_then(Json::as_str)
                .map(str::as_bytes),
            checkpoint(key, unit, &receipts)?.as_bytes(),
        ) {
            return Err(invalid().into());
        }
    }
    if !expected.is_empty() {
        reports.publish(output)?;
    }
    let mut stdout = io::stdout().lock();
    writeln!(
        stdout,
        "Verified {} unit receipts and {} module reports",
        receipts.len(),
        expected.len()
    )?;
    stdout.flush()?;
    Ok(())
}
