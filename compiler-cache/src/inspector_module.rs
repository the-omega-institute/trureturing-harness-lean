//! Lake native.py module. Lake continues to own invalidation and .pending.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (source && expected == present && (!expected || bound))
))]
fn row_binding(source: bool, expected: bool, present: bool, bound: bool) -> bool {
    source && expected == present && (!expected || bound)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (expected == found && found == verified)
))]
fn material_coverage(expected: usize, found: usize, verified: usize) -> bool {
    expected == found && found == verified
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::inspector_child::{Request, digest};
    use crate::inspector_prepare::runtime::{
        canonical, io_message, optional, phase_with, read_json,
    };
    use crate::inspector_zip::Writer;
    use crate::report_selection::runtime::InspectorSelection;
    use serde_json::{Value, json};
    use std::{
        collections::{BTreeMap, BTreeSet},
        ffi::OsString,
        fs::{self, File},
        io::Write,
        os::unix::fs::DirBuilderExt,
        path::Path,
        process::ExitCode,
    };

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    pub(crate) const RAW: &str = "raw-lean-report.json";
    pub(crate) const MATERIALS: &str = "raw-lean-report.json.materials.zip";
    pub(crate) const ORIGIN: &str = "raw-lean-report.json.provenance.json";

    pub(crate) fn read(path: &Path) -> Result<Value> {
        read_json(&fs::read(path).map_err(|e| io_message(&e, path))?)
    }

    pub(crate) fn dependencies(inputs: &mut InspectorSelection, utility: &Path) -> Result<()> {
        let allowed: BTreeSet<_> = inputs.dependencies()?.into_iter().collect();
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
        let missing: Vec<_> = paths.difference(&allowed).map(String::as_str).collect();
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
        let v = read(
            &root
                .join(".lake/build/lean-inspector/judge-inputs")
                .join(format!("{name}.json")),
        )?;
        if !crate::inspector_rows::runtime::projection(&v, &json!(name)) {
            if !has_keys(&v, &["schema", "module", "inputs"]) {
                return Err("judge input projection has unexpected fields".into());
            }
            if v["schema"] != "stratalint-judge-input-projection-v1"
                || v["module"] != name
                || !v["inputs"].is_array()
            {
                return Err(format!("contract.discovery:invalid_projection:{name}").into());
            }
            if v["inputs"]
                .as_array()
                .unwrap()
                .iter()
                .any(|item| !has_keys(item, &["type", "owner", "name"]))
            {
                return Err("judge input projection entry has unexpected fields".into());
            }
            return Err(format!("contract.discovery:invalid_projection_entry:{name}").into());
        }
        Ok(v)
    }

    fn has_keys(value: &Value, keys: &[&str]) -> bool {
        value
            .as_object()
            .is_some_and(|o| o.len() == keys.len() && keys.iter().all(|k| o.contains_key(*k)))
    }

    pub(crate) fn binding(row: &Value, record: &Value) -> Result<()> {
        let same = Some(&row["source_path"]) == record.get("source_path");
        let obligations = record.get("utilities").ok_or("'utilities'")?;
        let expected = match obligations {
            Value::Array(a) => !a.is_empty(),
            Value::Object(m) => !m.is_empty(),
            Value::String(s) => !s.is_empty(),
            Value::Null => false,
            Value::Bool(b) => *b,
            Value::Number(n) => n.as_f64() != Some(0.0),
        };
        let evidence = row.get("utility_refutation");
        let bound = expected
            && [
                ("claimGid", "claim_gid"),
                ("claimSourcePath", "claim_source_path"),
                ("claimSourceSha256", "claim_source_sha256"),
                ("resultGid", "result_gid"),
            ]
            .iter()
            .all(|&(raw, key)| {
                obligations[0]
                    .get(raw)
                    .is_some_and(|v| &row["utility_refutation"][key] == v)
            });
        if !row_binding(same, expected, evidence.is_some(), bound) {
            return Err(if !same {
                "native module source path mismatch"
            } else if expected {
                "native utility binding mismatch"
            } else {
                "unexpected utility evidence"
            }
            .into());
        }
        Ok(())
    }

    pub(crate) fn verify_materials(path: &Path, row: &Value) -> Result<()> {
        use rawzip::{CompressionMethod, ZipArchive};
        let source = row["source_path"].as_str().ok_or("invalid source path")?;
        let mut references: BTreeMap<String, Vec<&Value>> = BTreeMap::new();
        for declaration in row["declarations"]
            .as_array()
            .ok_or("invalid declarations")?
        {
            let address = declaration["type_sha256"]
                .as_str()
                .and_then(|s| s.strip_prefix("sha256:"))
                .ok_or("invalid address")?;
            references
                .entry(format!("sha256/{address}"))
                .or_default()
                .push(declaration);
        }
        let archive = ZipArchive::from_file(File::open(path)?, &mut vec![0; 65536])?;
        let mut buffer = vec![0; 65536];
        let mut entries = archive.entries(&mut buffer);
        let mut used = BTreeSet::new();
        let mut count = 0;
        while let Some(entry) = entries.next_entry()? {
            count += 1;
            let name = std::str::from_utf8(entry.file_path().as_bytes())?.to_owned();
            let declarations = references
                .get(&name)
                .ok_or("duplicate, missing, or unreferenced material")?;
            if !used.insert(name) || entry.flags().is_encrypted() {
                return Err("duplicate or encrypted material".into());
            }
            for declaration in declarations {
                let material = archive.get_entry(entry.wayfinder())?;
                let reader = material.reader();
                let mut verified = match entry.compression_method() {
                    CompressionMethod::DEFLATE => {
                        material.verifying_reader(flate2::read::DeflateDecoder::new(reader))
                    }
                    _ => return Err("invalid statement material compression".into()),
                };
                crate::inspector_material::validate(&mut verified, source, declaration)?;
            }
        }
        if !material_coverage(references.len(), count, used.len()) {
            return Err("duplicate, missing, or unreferenced material".into());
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
            crate::inspector_materials::runtime::close_file(file)?;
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

    pub(crate) fn validate_report(dir: &Path, name: &str, utility: &Path) -> Result<usize> {
        let report = dir.join(RAW);
        let raw = fs::read(&report)?;
        let (row, _) = crate::inspector_rows::validated_row(&raw)?;
        verify_materials(&dir.join(MATERIALS), &row)?;
        if row["module"] != name {
            return Err("native module binding mismatch".into());
        }
        binding(&row, &read(utility)?)?;
        let origin = fs::read(dir.join(ORIGIN))?;
        crate::inspector_rows::validate_origin(&raw, &origin, &row)?;
        Ok(row["declarations"]
            .as_array()
            .ok_or("invalid declarations")?
            .len())
    }

    pub(crate) fn origin(inputs: &mut InspectorSelection, executable: &Path) -> Result<Value> {
        let fingerprint = inputs.fingerprint()?;
        let inspector = digest(executable)?;
        Ok(json!({"producer_sources_sha256":fingerprint,"inspector_executable_sha256":inspector}))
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
        fs::write(dir.join(ORIGIN), canonical(&record))?;
        Ok(())
    }

    fn module(args: &[OsString], log: Option<&Path>) -> Result<()> {
        let [root, name, source, utility, executable, output] = args else {
            return Err("expected six native module arguments".into());
        };
        let (root, source, utility, executable, output) = (
            Path::new(root),
            Path::new(source),
            Path::new(utility),
            Path::new(executable),
            Path::new(output),
        );
        let name = name.to_str().ok_or("invalid module name")?;
        let mut inputs = InspectorSelection::new(root)?;
        let record = read(utility)?;
        dependencies(&mut inputs, utility)?;
        let projection = projection(root, name)?;
        let parent = output.parent().unwrap_or(Path::new("."));
        fs::create_dir_all(parent).map_err(|e| io_message(&e, parent))?;
        let dir = std::path::absolute(parent.join(format!(".module.{}", uuid::Uuid::new_v4())))?;
        fs::DirBuilder::new().mode(0o700).create(&dir)?;
        let result = (|| -> Result<usize> {
            let utilities = record.get("utilities").ok_or("'utilities'")?;
            let input = dir.join("utility.json");
            fs::write(&input, canonical(utilities))?;
            let spool = dir.join("spool");
            fs::create_dir(&spool)?;
            let spool_report = dir.join("spool.json");
            let arguments = [
                "--output".into(),
                spool_report.display().to_string(),
                "--material-spool".into(),
                spool.display().to_string(),
                "--utility-input".into(),
                input.display().to_string(),
                name.to_owned(),
                record["source_path"]
                    .as_str()
                    .ok_or("'source_path'")?
                    .to_owned(),
                format!("sha256:{}", digest(source)?),
            ];
            Request {
                root,
                executable,
                arguments: &arguments,
                utilities,
                origin: None,
                request_file: None,
            }
            .run(log, "native-inspect")?;
            let context = format!(", \"module\": {}", serde_json::to_string(name)?);
            let report = dir.join(RAW);
            phase_with(log, "native-materials", &context, || {
                crate::inspector_compact::runtime::compact(&spool_report, &spool, &report)?;
                write_origin(&dir, name, &origin(&mut inputs, executable)?, &projection)
            })?;
            let count = phase_with(log, "native-validation", &context, || {
                validate_report(&dir, name, utility)
            })?;
            phase_with(log, "native-package", &context, || package(&dir, output))?;
            Ok(count)
        })();
        fs::remove_dir_all(&dir)?;
        let count = result?;
        // These writes occur after publication. Their failure cannot undo it.
        if projection["inputs"]
            .as_array()
            .is_some_and(|v| !v.is_empty())
        {
            println!("LEAN_INSPECTOR_ASSESS module={name}");
            work("assess", name)?;
        }
        work("extract", name)?;
        append(
            "STRATALINT_INSPECTOR_ACTIVITY",
            "{\"kind\": \"extract\", \"count\": 1}".into(),
        )?;
        println!("LEAN_INSPECTOR_EXTRACT module={name} declarations={count}");
        Ok(())
    }

    pub(crate) fn run(args: &[OsString]) -> ExitCode {
        let log = optional("STRATALINT_INSPECTOR_PHASES");
        match phase_with(log.as_deref(), "native-module", "", || {
            module(args, log.as_deref())
        }) {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("lean-inspector-native: {error}");
                ExitCode::FAILURE
            }
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn utility_evidence_binds_only_the_first_obligation_and_four_fields() {
            let mut record = json!({"source_path":"A.lean","utilities":[]});
            let mut row = json!({"source_path":"A.lean"});
            assert!(binding(&row, &record).is_ok());
            row["utility_refutation"] = json!({"claim_gid":"1","claim_source_path":"B.lean",
                "claim_source_sha256":"hash","result_gid":"2","is_closed_negation":false});
            assert!(binding(&row, &record).is_err());
            record["utilities"] = json!([{"claimGid":"1","claimSourcePath":"B.lean",
                "claimSourceSha256":"hash","resultGid":"2"},{}]);
            assert!(binding(&row, &record).is_ok());
            row["utility_refutation"]["result_gid"] = json!("3");
            assert!(binding(&row, &record).is_err());
        }

        #[test]
        fn material_validation_reopens_archive_and_checks_all_references() -> Result<()> {
            let path = std::env::temp_dir().join(format!("inspector-{}.zip", uuid::Uuid::new_v4()));
            let mut declaration = json!({"name_key":"k","kind":"def"});
            let (address, statement, size) = crate::inspector_material::identities(
                &mut b"Nat".as_slice(),
                "A.lean",
                &declaration,
            )?;
            declaration["type_sha256"] = json!(address);
            declaration["statement_id"] = json!(statement);
            let mut zip = Writer::new(&path)?;
            zip.deflate(
                &format!("sha256/{}", &address[7..]),
                size,
                &mut b"Nat".as_slice(),
            )?;
            zip.finish()?;
            let mut row = json!({"source_path":"A.lean","declarations":[declaration]});
            verify_materials(&path, &row)?;
            row["declarations"][0]["statement_id"] = json!("bad");
            assert!(verify_materials(&path, &row).is_err());
            row["declarations"] = json!([]);
            assert!(verify_materials(&path, &row).is_err());
            fs::remove_file(path)?;
            Ok(())
        }
    }
}
