//! Produce one raw or judged partition, preserving the original per-row commit.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (completed < requested && expected_name)
))]
fn next_row(completed: usize, requested: usize, expected_name: bool) -> bool {
    completed < requested && expected_name
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (completed == requested && !leftover)
))]
fn complete(completed: usize, requested: usize, leftover: bool) -> bool {
    completed == requested && !leftover
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures valid == (fields == 6)))]
fn complete_request(fields: usize) -> bool {
    fields == 6
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::{complete, complete_request, next_row};
    use crate::inspector_child::{Request, optional, phase_with};
    use crate::inspector_compact::runtime::{compact, regular};
    use crate::inspector_module::runtime::{self as module, projection};
    use crate::inspector_rows::canonical_bytes;
    use crate::inspector_spool::runtime::Row;
    use crate::report_selection::runtime::batch_inputs;
    use crate::report_shard_verify::runtime::{digest, executable_digest, io_message};
    use serde_json::{Value, json};
    use std::{
        fs,
        io::Write,
        os::unix::fs::DirBuilderExt,
        path::{Path, PathBuf},
    };
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    const INCOMPLETE: &str = "incomplete native inspection batch";

    pub(crate) fn unpack(fields: &[String]) -> Result<&[String; 6]> {
        if !complete_request(fields.len()) {
            if fields.len() < 6 {
                return Err(format!(
                    "not enough values to unpack (expected 6, got {})",
                    fields.len()
                )
                .into());
            }
            return Err("too many values to unpack (expected 6)".into());
        }
        Ok(fields.try_into()?)
    }

    struct Chunk<'a> {
        root: &'a Path,
        directory: &'a Path,
        spool: PathBuf,
        origin: Value,
        owner: PathBuf,
        log: Option<PathBuf>,
    }
    impl Chunk<'_> {
        fn publish(&self, row: Row<'_>, request: &[String; 6]) -> Result<usize> {
            let name = &request[1];
            let dir = self.directory.join(name);
            fs::create_dir(&dir)?;
            let spool = dir.join("spool");
            fs::create_dir(&spool)?;
            let declarations = row.value["declarations"]
                .as_array()
                .ok_or("'declarations'")?;
            let count = declarations.len();
            for decl in declarations {
                let relative = decl["material_file"].as_str().ok_or("'material_file'")?;
                let source = regular(&self.spool, relative)?;
                fs::rename(source, spool.join(relative))?;
            }
            let log = self.log.as_deref();
            let context = format!(", \"module\": {}", serde_json::to_string(name)?);
            phase_with(log, "native-materials", &context, || {
                compact(row.value, row.lists, &spool, &dir)?;
                module::write_origin(&dir, name, &self.origin, &projection(self.root, name)?)
            })?;
            phase_with(log, "native-validation", &context, || {
                module::validate_report(&dir, name, Path::new(&request[3]), self.root, &self.owner)
            })?;
            phase_with(log, "native-package", &context, || {
                let output = Path::new(&request[5]);
                let parent = output.parent().unwrap_or(Path::new("."));
                fs::create_dir_all(parent).map_err(|e| io_message(&e, parent))?;
                module::package(&dir, output)
            })?;
            fs::remove_dir_all(&dir)?;
            Ok(count)
        }

        fn run(
            &self,
            requests: &[Vec<String>],
            check: bool,
            index: Option<&Path>,
            inventory: &std::collections::BTreeSet<String>,
        ) -> Result<()> {
            let mut args = Vec::new();
            if let Some(path) = index {
                args.extend(["--generated-index".to_owned(), path.display().to_string()]);
            }
            if check {
                args.push("--check-batch-constants".to_owned());
            }
            let report = self.directory.join("spool.json");
            let utility = self.directory.join("utility.json");
            args.extend([
                "--output".to_owned(),
                report.display().to_string(),
                "--material-spool".to_owned(),
                self.spool.display().to_string(),
                "--utility-input".to_owned(),
                utility.display().to_string(),
            ]);
            let mut utilities = Vec::new();
            for request in requests {
                // A previous row's utility read can fail before the next
                // malformed row. A later group cannot undo an earlier commit.
                let request = unpack(request)?;
                let record = module::read(Path::new(&request[3]))?;
                utilities.extend_from_slice(record["utilities"].as_array().ok_or("'utilities'")?);
                args.extend([
                    request[1].clone(),
                    record["source_path"]
                        .as_str()
                        .ok_or("'source_path'")?
                        .to_owned(),
                    format!("sha256:{}", digest(Path::new(&request[2]))?),
                ]);
                module::dependencies(inventory, Path::new(&request[3]))?;
            }
            let mut utilities = Value::Array(utilities);
            fs::write(&utility, canonical_bytes(&mut utilities, &[])?)?;
            let arguments = self.directory.join("arguments.json");
            fs::write(&arguments, serde_json::to_vec(&args)?)?;
            Request {
                root: self.root,
                executable: Path::new(&requests[0][4]),
                arguments: &args,
                utilities: &utilities,
                origin: &self.origin,
                request_file: &arguments,
            }
            .run(
                self.log.as_deref(),
                if check {
                    "native-constant-check"
                } else {
                    "native-inspect"
                },
            )?;
            if check {
                return Ok(());
            }
            let mut completed = 0;
            let mut count = 0;
            crate::inspector_spool::runtime::rows(&report, |row| {
                let matches = requests
                    .get(completed)
                    .is_some_and(|req| row.value["module"] == req[1]);
                if !next_row(completed, requests.len(), matches) {
                    return Err(INCOMPLETE.into());
                }
                count += self.publish(row, unpack(&requests[completed])?)?;
                completed += 1;
                Ok(())
            })?;
            if completed != requests.len() {
                return Err(INCOMPLETE.into());
            }
            if !complete(
                completed,
                requests.len(),
                fs::read_dir(&self.spool)?.next().transpose()?.is_some(),
            ) {
                return Err("unreferenced batch materials".into());
            }
            let mut work = Vec::new();
            for request in requests {
                let name = &request[1];
                writeln!(std::io::stdout(), "LEAN_INSPECTOR_EXTRACT module={name}")?;
                if projection(self.root, name)?["inputs"]
                    .as_array()
                    .is_some_and(|inputs| !inputs.is_empty())
                {
                    writeln!(std::io::stdout(), "LEAN_INSPECTOR_ASSESS module={name}")?;
                    module::work("assess", name)?;
                }
                work.push(format!(
                    "{{\"operation\": \"extract\", \"module\": {}}}",
                    serde_json::to_string(name)?
                ));
            }
            module::append("STRATALINT_INSPECTOR_MODULE_WORK", work.join("\n"))?;
            module::append(
                "STRATALINT_INSPECTOR_ACTIVITY",
                format!("{{\"kind\": \"extract\", \"count\": {completed}}}"),
            )?;
            writeln!(
                std::io::stdout(),
                "LEAN_INSPECTOR_EXTRACT modules={completed} declarations={count}"
            )?;
            Ok(())
        }
    }

    pub(crate) fn inspect(
        requests: &[Vec<String>],
        check_constants: bool,
        generated_index: Option<&Path>,
        inventory: &mut Option<std::collections::BTreeSet<String>>,
    ) -> Result<()> {
        let first = requests.first().ok_or(INCOMPLETE)?;
        let root = Path::new(&first[0]);
        let inputs = batch_inputs(root)?;
        let inventory = inventory.get_or_insert(inputs.dependencies);
        inspect_inputs(
            requests,
            check_constants,
            generated_index,
            &inputs.root,
            &inputs.fingerprint,
            inventory,
        )
    }

    pub(crate) fn inspect_inputs(
        requests: &[Vec<String>],
        check_constants: bool,
        generated_index: Option<&Path>,
        owner: &Path,
        fingerprint: &str,
        inventory: &std::collections::BTreeSet<String>,
    ) -> Result<()> {
        let first = requests.first().ok_or(INCOMPLETE)?;
        let root = Path::new(&first[0]);
        let origin = json!({
            "producer_sources_sha256":fingerprint,
            "inspector_executable_sha256":executable_digest(Path::new(&first[4]))?
        });
        let scratch = optional("STRATALINT_NATIVE_WINDOW_SCRATCH")
            .unwrap_or_else(|| root.join(".lake/build/lean-inspector"));
        let directory =
            std::path::absolute(scratch.join(format!(".inspection.{}", uuid::Uuid::new_v4())))?;
        fs::DirBuilder::new()
            .mode(0o700)
            .create(&directory)
            .map_err(|e| io_message(&e, &directory))?;
        let chunk = Chunk {
            root,
            directory: &directory,
            spool: directory.join("spool"),
            origin,
            owner: owner.to_owned(),
            log: optional("STRATALINT_INSPECTOR_PHASES"),
        };
        let result = (|| {
            fs::create_dir(&chunk.spool)?;
            chunk.run(requests, check_constants, generated_index, inventory)
        })();
        fs::remove_dir_all(directory)?;
        result
    }
}
