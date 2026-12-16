use crate::{canonical, policy};
use serde::Deserialize;
use serde_json::{Value, json, value::RawValue};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::error::Error;
use std::fs::{self, File};
use std::io;
use std::path::Path;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    scope: Value,
    config_inputs: BTreeSet<String>,
    utilities: Vec<Value>,
    execution: Execution,
    platform: BTreeMap<String, String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Execution {
    toolchain: String,
    tools: Vec<String>,
    platform: Vec<String>,
    environment: Vec<String>,
}

fn digest(root: &Path, relative: &str) -> Result<String, Box<dyn Error>> {
    if relative.trim() != relative
        || relative.contains(['\\', '?'])
        || !relative.bytes().all(|c| (32..=126).contains(&c))
    {
        return Err("invalid registered input path".into());
    }
    let mut path = root.to_owned();
    for part in relative.split('/') {
        if matches!(part, "" | "." | "..") {
            return Err("invalid registered input path".into());
        }
        path.push(part);
        if path.symlink_metadata()?.is_symlink() {
            return Err("registered input must not traverse a symlink".into());
        }
    }
    if !path.is_file() {
        return Err("registered input must be a regular file".into());
    }
    let mut hash = Sha256::new();
    io::copy(&mut File::open(path)?, &mut hash)?;
    Ok(format!("{:x}", hash.finalize()))
}

pub fn capture(root: &Path) -> Result<(), Box<dyn Error>> {
    let request: Request = serde_json::from_reader(io::stdin().lock())?;
    let paths = |key: &str| -> Result<BTreeSet<&str>, &'static str> {
        request.scope[key]
            .as_array()
            .ok_or("missing scope members")?
            .iter()
            .map(|row| row["source_path"].as_str().ok_or("missing source path"))
            .collect()
    };
    let members = paths("modules")?;
    let mut selected = paths("dependencies")?;
    selected.extend(request.config_inputs.iter().map(String::as_str));
    let mut files = BTreeMap::new();
    for path in selected {
        files.insert(path, digest(root, path)?);
    }
    let mut utilities = Vec::new();
    for entry in &request.utilities {
        let path = entry["modulePath"]
            .as_str()
            .ok_or("missing utility module path")?;
        if members.contains(path) {
            utilities.push(entry);
        }
    }
    utilities.sort_by_key(|entry| entry["modulePath"].as_str());
    let execution = request.execution;
    let mut environment = BTreeMap::new();
    for key in execution.environment {
        if !matches!(
            key.as_str(),
            "LEAN_PATH" | "LEAN_SRC_PATH" | "LEAN_SYSROOT" | "ELAN_TOOLCHAIN" | "LEAN_OPTS"
        ) {
            return Err("unregistered report environment".into());
        }
        let value = match env::var(&key) {
            Ok(s) => s,
            Err(env::VarError::NotPresent) => String::new(),
            Err(e) => return Err(e.into()),
        };
        environment.insert(key, value);
    }
    let platform = execution
        .platform
        .into_iter()
        .map(|name| {
            let value = request
                .platform
                .get(&name)
                .ok_or("missing platform observation")?;
            Ok((name, value))
        })
        .collect::<Result<BTreeMap<_, _>, &'static str>>()?;
    let input = json!({
        "schema":"stratalint-scoped-lean-report-v2",
        "report_format":"stratalint-raw-lean-report-v4",
        "scope":request.scope,
        "files":files,
        "utilities":utilities,
        "execution":{"toolchain":execution.toolchain,"tools":execution.tools,
                     "platform":platform,"environment":environment},
    });
    serde_json::to_writer(io::stdout().lock(), &input)?;
    Ok(())
}

fn module(name: &str) -> bool {
    name.split('.').all(|part| {
        let mut chars = part.bytes();
        chars
            .next()
            .is_some_and(|c| c.is_ascii_alphabetic() || c == b'_')
            && chars.all(|c| c.is_ascii_alphanumeric() || c == b'_' || c == b'\'')
    })
}

fn selected_rows() -> Result<BTreeMap<String, String>, Box<dyn Error>> {
    let mut rows = BTreeMap::new();
    let Some(path) = env::var_os("STRATALINT_REPORT_FACT_SELECTION").filter(|s| !s.is_empty())
    else {
        return Ok(rows);
    };
    let raw = RawValue::from_string(fs::read_to_string(path)?)?;
    // Detect duplicate fields before looking at the schema or any trusted row.
    let record: Value = serde_json::from_slice(&canonical::input(&raw)?)?;
    if record
        .get("schema")
        .ok_or("invalid protected report selection")?
        != "lean-report-fact-selection-v1"
    {
        return Ok(rows);
    }
    if let Some(selected) = record.get("rows") {
        let reason = "invalid protected report selection rows";
        for (name, value) in selected.as_object().ok_or(reason)? {
            let digest = value.as_str().ok_or(reason)?;
            if !module(name) || !policy::lower_hex(digest.as_bytes(), 64) {
                return Err(reason.into());
            }
            rows.insert(name.clone(), digest.to_owned());
        }
    }
    Ok(rows)
}

pub fn protected_rows() -> Result<(), Box<dyn Error>> {
    serde_json::to_writer(io::stdout().lock(), &selected_rows()?)?;
    Ok(())
}
