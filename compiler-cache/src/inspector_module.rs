//! Bind the verified Inspector result to one batch row before replacing its pending ZIP.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost,verus_spec(result => ensures
   result == (expected == present && (!expected || bound))
))]
fn evidence_matches(expected: bool, present: bool, bound: bool) -> bool {
    expected == present && (!expected || bound)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use crate::{
        inspector_child::optional,
        inspector_rows,
        inspector_zip::Writer,
        report_shard_verify::runtime::{
            MATERIALS, ORIGIN, RAW, check_materials, digest, io_message, origin_projection,
            read_json,
        },
    };
    use serde_json::{Value, json};
    use std::{collections::BTreeSet, fs, io::Write, path::Path};
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    pub(crate) fn read(path: &Path) -> Result<Value> {
        read_json(&fs::read(path).map_err(|e| io_message(&e, path))?)
    }

    pub(crate) fn dependencies(allowed: &BTreeSet<String>, utility: &Path) -> Result<()> {
        let mut file = utility.as_os_str().to_owned();
        file.push(".sources.json");
        let list = read(Path::new(&file))?;
        // The original tests set(paths), accepting both repeats and any order.
        let paths: BTreeSet<String> = match list {
            Value::Array(items) => items
                .iter()
                .map(|x| {
                    x.as_str()
                        .map(str::to_owned)
                        .ok_or("native dependency sources must be sorted and unique strings")
                })
                .collect::<std::result::Result<_, _>>()?,
            Value::Object(items) => items.into_iter().map(|(k, _)| k).collect(),
            Value::String(text) => text.chars().map(|c| c.to_string()).collect(),
            _ => return Err("invalid native dependency sources".into()),
        };
        let missing: Vec<_> = paths.difference(allowed).map(String::as_str).collect();
        if !missing.is_empty() {
            return Err(format!(
                "unregistered native dependency sources: {}",
                missing.join(", ")
            )
            .into());
        }
        Ok(())
    }

    pub(crate) fn projection(root: &Path, name: &str) -> Result<Value> {
        if name.is_empty() || name.contains('/') || matches!(name, "." | "..") {
            return Err("invalid native batch module".into());
        }
        crate::report_shard_verify::runtime::projection(
            &root
                .join(".lake/build/lean-inspector/judge-inputs")
                .join(format!("{name}.json")),
            name,
        )
    }

    fn binding(row: &Value, record: &Value) -> Result<()> {
        if row["source_path"] != *record.get("source_path").ok_or("'source_path'")? {
            return Err("native module source path mismatch".into());
        }
        let first = record["utilities"].as_array().ok_or("'utilities'")?.first();
        let evidence = row.get("utility_refutation");
        let bound = match first {
            None => false,
            Some(item) => inspector_rows::utility_matches(item, &row["utility_refutation"])
                .map_err(|key| format!("'{key}'"))?,
        };
        if !super::evidence_matches(first.is_some(), evidence.is_some(), bound) {
            return Err(if first.is_some() {
                "native utility binding mismatch"
            } else {
                "unexpected utility evidence"
            }
            .into());
        }
        Ok(())
    }
    pub(crate) fn append(variable: &str, event: String) -> Result<()> {
        if let Some(path) = optional(variable) {
            let mut file = fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(&path)
                .map_err(|e| io_message(&e, &path))?;
            writeln!(file, "{event}")?;
            crate::observer_io::close_file(file)?;
        }
        Ok(())
    }

    pub(crate) fn work(operation: &str, name: &str) -> Result<()> {
        append(
            "STRATALINT_INSPECTOR_MODULE_WORK",
            format!(
                "{{\"operation\": \"{operation}\", \"module\": {}}}",
                serde_json::to_string(name)?
            ),
        )
    }

    pub(crate) fn package(directory: &Path, output: &Path) -> Result<()> {
        let artifact = directory.join("module.zip");
        let mut archive = Writer::new(&artifact)?;
        for member in [RAW, MATERIALS, ORIGIN] {
            archive.store(member, &directory.join(member))?;
        }
        archive.finish()?;
        fs::rename(&artifact, output)
            .map_err(|e| format!("{} -> '{}'", io_message(&e, &artifact), output.display()))?;
        Ok(())
    }

    pub(crate) fn validate_report(
        dir: &Path,
        name: &str,
        utility: &Path,
        root: &Path,
        owner: &Path,
    ) -> Result<()> {
        let raw = fs::read(dir.join(RAW))?;
        let (row, _) = inspector_rows::validated_row(&raw)?;
        check_materials(&dir.join(MATERIALS), name, &row)?;
        if row["module"] != name {
            return Err("native module binding mismatch".into());
        }
        // The typed template evidence was checked in validated_row. Recheck
        // the physical input owner before reading the utility a second time.
        if root.canonicalize()? != owner {
            return Err("declared-template input owner mismatch".into());
        }
        binding(&row, &read(utility)?)?;
        origin_projection(&raw, &fs::read(dir.join(ORIGIN))?, &row)?;
        Ok(())
    }
    pub(crate) fn write_origin(
        dir: &Path,
        name: &str,
        origin: &Value,
        projection: &Value,
    ) -> Result<()> {
        let mut record = origin.clone();
        record["module"] = json!(name);
        record["report_sha256"] = json!(digest(&dir.join(RAW))?);
        record["input_projection"] = projection.clone();
        fs::write(
            dir.join(ORIGIN),
            inspector_rows::canonical_bytes(&mut record, &[])?,
        )?;
        Ok(())
    }
}
