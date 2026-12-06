//! Select protected report rows using the current source scope and the restore manifest.
use crate::policy;
use flate2::read::MultiGzDecoder;
use serde::Deserialize;
use serde_json::{Map, Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::fs::File;
use std::io::{BufReader, ErrorKind};
use std::path::Path;

type Result<T> = std::result::Result<T, Box<dyn Error>>;
type Rows = BTreeMap<String, Value>;

#[derive(Deserialize)]
struct Scope {
    roots: Vec<String>,
    dependencies: Vec<Dependency>,
    modules: Vec<Member>,
}

#[derive(Deserialize)]
struct Dependency {
    module: String,
    imports: Vec<String>,
}

#[derive(Deserialize)]
struct Member {
    module: String,
    source_path: String,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct Utility {
    module_path: String,
    input_modules: Vec<String>,
}

fn file(path: &Path) -> Result<Value> {
    Ok(crate::json_input::read(BufReader::new(File::open(path)?))?)
}

fn valid_module(name: &str) -> bool {
    name.split('.').all(|part| {
        let mut chars = part.bytes();
        chars
            .next()
            .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
            && chars.all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == 39)
    })
}

fn valid_digest(digest: &str) -> bool {
    digest.len() == 64
        && digest
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

fn addresses(value: &Value, error: &'static str) -> Result<BTreeMap<String, String>> {
    value
        .as_object()
        .ok_or(error)?
        .iter()
        .map(|(name, raw)| {
            let digest = raw.as_str().ok_or(error)?;
            if !valid_module(name) || !valid_digest(digest) {
                return Err(error.into());
            }
            Ok((name.clone(), digest.to_owned()))
        })
        .collect()
}

fn load(build: &Path, name: &str, key: &str) -> Result<Option<Rows>> {
    let path = build
        .join("lean-inspector/report-facts")
        .join(format!("{name}.json.gz"));
    let input = match File::open(path) {
        Ok(file) => file,
        Err(error) if error.kind() == ErrorKind::NotFound => return Ok(None),
        Err(error) => return Err(error.into()),
    };
    let bundle = crate::json_input::read(BufReader::new(MultiGzDecoder::new(input)))?;
    if !policy::use_addressed_facts(
        bundle["schema"] == "lean-report-root-facts-v1",
        bundle["module"].as_str().unwrap_or_default().as_bytes(),
        name.as_bytes(),
        bundle["input"].as_str().unwrap_or_default().as_bytes(),
        key.as_bytes(),
    ) {
        return Ok(None);
    }
    let rows: Rows =
        serde_json::from_value(bundle.get("facts").ok_or("missing report facts")?.clone())?;
    if !rows.contains_key(name) {
        return Err(format!("missing report root facts: {name}").into());
    }
    Ok(Some(rows))
}

const FIELDS: [&str; 7] = [
    "name",
    "name_key",
    "kind",
    "include_in_statement",
    "axioms",
    "statement_id",
    "type_sha256",
];

fn expand(fact: Value) -> Result<Value> {
    let mut row = fact["header"]
        .as_object()
        .ok_or("missing fact header")?
        .clone();
    let axioms = fact["axioms"].as_array().ok_or("missing fact axioms")?;
    let mut declarations = Vec::new();
    for decl in fact["declarations"]
        .as_array()
        .ok_or("missing fact declarations")?
    {
        let fields = decl
            .as_array()
            .filter(|r| r.len() == FIELDS.len())
            .ok_or("invalid compact declaration")?;
        let index = fields[4]
            .as_u64()
            .and_then(|i| usize::try_from(i).ok())
            .ok_or("invalid axiom index")?;
        let mut entry: Map<String, Value> = FIELDS
            .into_iter()
            .map(str::to_owned)
            .zip(fields.iter().cloned())
            .collect();
        entry.insert(
            "axioms".to_owned(),
            axioms.get(index).ok_or("invalid axiom index")?.clone(),
        );
        declarations.push(Value::Object(entry));
    }
    row.insert("declarations".to_owned(), Value::Array(declarations));
    Ok(json!({"row":row,"origin":fact.get("origin").ok_or("missing fact origin")?}))
}

pub fn select(manifest: &Path, scope: &Path, utilities: &Path, build: &Path) -> Result<Value> {
    let selection = file(manifest)?;
    if selection["schema"] != "lean-report-fact-selection-v1" || !selection["keys"].is_object() {
        return Err("invalid restored report fact selection".into());
    }
    let keys = addresses(&selection["keys"], "invalid restored report fact address")?;
    let scope: Scope = serde_json::from_value(file(scope)?)?;
    let inputs: Vec<Utility> = serde_json::from_value(file(utilities)?)?;
    let imports: BTreeMap<_, _> = scope
        .dependencies
        .into_iter()
        .map(|d| (d.module, d.imports))
        .collect();
    let owners: BTreeMap<_, _> = scope
        .modules
        .into_iter()
        .map(|m| (m.source_path, m.module))
        .collect();
    let members: BTreeSet<_> = owners.values().collect();
    let mut roots: BTreeSet<_> = scope.roots.into_iter().collect();
    for utility in &inputs {
        if owners
            .get(&utility.module_path)
            .is_some_and(|name| roots.contains(name))
        {
            roots.extend(utility.input_modules.iter().cloned());
        }
    }
    let mut pending: Vec<_> = roots.iter().cloned().collect();
    for utility in &inputs {
        if owners
            .get(&utility.module_path)
            .is_some_and(|name| roots.contains(name))
        {
            pending.extend(utility.input_modules.iter().cloned());
        }
    }
    let mut visited = BTreeSet::new();
    let mut hits = BTreeSet::new();
    let mut facts = Rows::new();
    while let Some(name) = pending.pop() {
        let Some(parents) = imports.get(&name) else {
            continue;
        };
        if !visited.insert(name.clone()) {
            continue;
        }
        if let Some(key) = keys.get(&name) {
            if let Some(rows) = load(build, &name, key)? {
                hits.insert(name);
                for (module, row) in rows {
                    let origin = row["origin"]["report_sha256"]
                        .as_str()
                        .ok_or("missing report origin digest")?;
                    if let Some(previous) = facts.get(&module) {
                        if previous["origin"]["report_sha256"] != origin {
                            return Err(format!("cached report inputs disagree on {module}").into());
                        }
                    } else {
                        facts.insert(module, row);
                    }
                }
                continue;
            }
        }
        pending.extend(parents.iter().cloned());
    }
    let rows: Rows = facts
        .into_iter()
        .filter(|(name, _)| members.contains(name))
        .map(|(name, fact)| Ok((name, expand(fact)?)))
        .collect::<Result<_>>()?;
    Ok(json!({"hits":hits,"roots":roots,"modules":rows}))
}
