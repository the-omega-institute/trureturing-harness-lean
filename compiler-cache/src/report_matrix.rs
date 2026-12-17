//! Report publication from explicit or live release observations.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (1 <= workers && workers <= 256)
))]
fn matrix_limit(workers: u64) -> bool {
    workers > 0 && workers <= 256
}

#[cfg_attr(verus_keep_ghost, verus_spec(reuse => ensures
    reuse == (matches && (confirmed || partial))
))]
fn reusable(matches: bool, confirmed: bool, partial: bool) -> bool {
    matches && (confirmed || partial)
}

#[cfg_attr(verus_keep_ghost, verus_spec(emit => ensures
    emit == (!finished && !resumed)
))]
fn new_layout(finished: bool, resumed: bool) -> bool {
    !finished && !resumed
}

#[cfg_attr(verus_keep_ghost, verus_spec(scan => ensures
    scan == (!finished && !checkpoint)
))]
fn historical_scan(finished: bool, checkpoint: bool) -> bool {
    !finished && !checkpoint
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (same_source && lanes <= 20 && lanes <= shards)
))]
fn job_plan(same_source: bool, lanes: usize, shards: usize) -> bool {
    same_source && lanes <= 20 && lanes <= shards
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use crate::module_promotion::runtime::{validate_base, validate_layout};
    use crate::publication_policy::lowercase_hex;
    use crate::shard_plan::runtime::bind_report;
    use crate::staged_compiler::runtime::{fingerprint, matches_plan};
    use serde::Deserialize;
    use serde_json::{Value, json};
    use std::{collections::BTreeMap, error::Error, ffi::OsStr, fs, process::ExitCode};
    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    type Rows = BTreeMap<String, Value>;
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Request {
        source: String,
        mathlib: String,
        mathlib_version: String,
        capacity: u64,
        workers: u64,
        compiler_index: Value,
        targets: Rows,
        #[serde(default)]
        base: Value,
        #[serde(default)]
        checkpoint: Value,
        #[serde(default)]
        confirmed: Rows,
        #[serde(default)]
        partials: Rows,
    }

    fn eligible(row: &Value, shard: &Value, confirmed: bool, partial: bool) -> bool {
        reusable(matches_plan(row, shard, true), confirmed, partial)
            && row["version"].is_string()
            && row["bytes"].as_u64().is_some_and(|n| n > 0)
            && row["sha256"]
                .as_str()
                .is_some_and(|s| lowercase_hex(s.as_bytes(), 64))
    }

    fn compose(req: Request, live: bool) -> Result<Value> {
        let Request {
            source,
            mathlib,
            mathlib_version,
            capacity,
            workers,
            compiler_index,
            mut targets,
            base,
            checkpoint,
            mut confirmed,
            mut partials,
        } = req;
        if !matrix_limit(workers) || capacity == 0 || !lowercase_hex(source.as_bytes(), 40) {
            return Err("invalid report source or planning limits".into());
        }
        validate_base(&base, "report")?;
        let version = format!("lean-modules-{source}-report");
        let finished = base["source"] == source
            && base["targets"]
                .as_object()
                .is_some_and(|prior| prior.keys().eq(targets.keys()));
        let resumed = !checkpoint.is_null() && !finished;
        let mut inputs = Vec::new();
        for (name, row) in &targets {
            if !row["report_inputs"].is_array() || !row["key"].is_string() {
                return Err("report keys are required for every target".into());
            }
            inputs.push(json!([name, row["key"]]));
        }
        let previous = if base.is_null() {
            json!({})
        } else {
            base["shards"].clone()
        };
        let mut request = json!({"source":source,"kind":"report","mathlib":mathlib,"mathlib_version":mathlib_version,
            "compiler_index":compiler_index,"capacity":capacity,"workers":workers,"targets":targets,"previous":previous});
        if resumed {
            validate_layout(&checkpoint, &request, &version)?;
            if checkpoint.get("base_version") != Some(&base["version"]) {
                return Err("original report base not restored".into());
            }
            request["capacity"] = checkpoint["capacity"].clone();
            request["groups"] = checkpoint["groups"].clone();
        }
        let mut allocation = bind_report(request.clone())?;
        if live {
            use crate::module_promotion::runtime::{confirmed_rows, recover_rows};
            let planned = allocation["shards"]
                .as_object()
                .ok_or("missing planned shards")?;
            let mut candidates = Rows::new();
            for (name, shard) in planned {
                let old = if resumed {
                    checkpoint["partials"].get(name)
                } else {
                    None
                }
                .unwrap_or(&previous[name]);
                if matches_plan(old, shard, true) {
                    candidates.insert(name.clone(), old.clone());
                }
            }
            confirmed = confirmed_rows(&candidates, true)?;
            let mut missing = Rows::new();
            for (name, shard) in planned {
                if !confirmed
                    .get(name)
                    .is_some_and(|r| eligible(r, shard, true, false))
                {
                    missing.insert(name.clone(), shard.clone());
                }
            }
            if !missing.is_empty() {
                let recovery = json!({"schema":"lean-module-shards-v1","version":version,"kind":"report",
                    "source":source,"mathlib":mathlib,"shards":missing,"base_version":base["version"],
                    "source_only":!historical_scan(finished,resumed)});
                partials = serde_json::from_value(recover_rows(&recovery)?)?;
            }
        }
        let mut inherited = Rows::new();
        let mut groups = Rows::new();
        let mut saved = Rows::new();

        for (name, shard) in allocation["shards"]
            .as_object()
            .ok_or("missing planned shards")?
        {
            let members = &shard["members"];
            groups.insert(name.clone(), members.clone());
            for member in members.as_array().ok_or("missing members")? {
                let target = targets
                    .get_mut(member.as_str().ok_or("invalid member")?)
                    .ok_or("unknown member")?;
                target["shard"] = json!(name);
            }
            let old = if resumed {
                checkpoint["partials"].get(name)
            } else {
                None
            }
            .unwrap_or(&previous[name]);
            let selected = confirmed
                .get(name)
                .filter(|row| eligible(row, shard, *row == old, false))
                .or_else(|| {
                    partials
                        .get(name)
                        .filter(|row| eligible(row, shard, false, true))
                });
            if let Some(row) = selected {
                inherited.insert(name.clone(), row.clone());
                if previous[name] != *row {
                    saved.insert(name.clone(), row.clone());
                }
            }
        }
        if !inherited.is_empty() {
            request["confirmed"] = json!(inherited.keys().collect::<Vec<_>>());
            allocation = bind_report(request.clone())?;
        }
        let layout = if new_layout(finished, resumed) {
            let digest = fingerprint(&json!([
                ["lean-module-shards-v1", "report"],
                mathlib,
                inputs
            ]))?;
            json!({"version":version,"kind":"report","mathlib_version":mathlib_version,"base_version":base["version"],
               "capacity":request["capacity"],"partials":saved,"groups":groups,"fingerprint":digest})
        } else {
            Value::Null
        };
        let plan = json!({"schema":"lean-module-shards-v1","source":source,"version":version,"kind":"report","mathlib":mathlib,
            "mathlib_version":mathlib_version,"base_version":base["version"],"compiler_version":allocation["compiler_version"],
            "source_only":true,"capacity":request["capacity"],"targets":targets,"shards":allocation["shards"],
            "inherited":inherited,"lanes":allocation["lanes"]});
        Ok(json!({"plan":plan,"layout":layout}))
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Checkout {
        mathlib: String,
        mathlib_version: String,
        targets: Rows,
        base_version: Option<String>,
        capacity: u64,
        workers: u64,
    }
    fn observed(input: Checkout) -> Result<Value> {
        use crate::compiler_keys::runtime::checkout_reports;
        use crate::module_promotion::runtime::{baseline, publication_inputs};
        use std::process::Command;
        let Checkout {
            targets,
            base_version,
            mathlib,
            mathlib_version,
            workers,
            capacity,
        } = input;
        if !matrix_limit(workers) || capacity == 0 {
            return Err("invalid report planning limits".into());
        }
        let head = Command::new("git")
            .args(["rev-parse", "--verify", "HEAD"])
            .output()?;
        let source = std::str::from_utf8(&head.stdout)?.trim().to_owned();
        if !head.status.success() || !lowercase_hex(source.as_bytes(), 40) {
            return Err("invalid checkout HEAD".into());
        }
        let mut projected = checkout_reports(&serde_json::to_vec(&json!({"targets":targets}))?)?;
        let mut targets: Rows = serde_json::from_value(projected["targets"].take())?;
        targets.retain(|_, row| row.get("report_inputs").is_some());
        let compiler = baseline(&["compiler".into(), format!("lean-modules-{source}").into()])?
            .ok_or("missing published compiler index for checkout")?;
        let mut args = vec!["report".into()];
        let explicit = base_version.is_some();
        if let Some(version) = base_version {
            args.push(version.into())
        }
        let base = match baseline(&args)? {
            Some(bytes) => serde_json::from_slice(&bytes)?,
            None if explicit => return Err("missing requested report baseline".into()),
            None => Value::Null,
        };
        let mut recovered =
            publication_inputs(json!({"kind":"report","source":source,"mathlib":mathlib,
            "mathlib_version":mathlib_version,"capacity":capacity,"targets":targets,"base":base}))?;
        compose(
            Request {
                source,
                mathlib,
                mathlib_version,
                capacity,
                workers,
                compiler_index: serde_json::from_slice(&compiler)?,
                targets,
                base: recovered["base"].take(),
                checkpoint: recovered["layout"].take(),
                confirmed: Rows::new(),
                partials: Rows::new(),
            },
            true,
        )
    }

    pub fn observe(path: &OsStr) -> ExitCode {
        output(
            fs::read(path)
                .map_err(Into::into)
                .and_then(|data| observed(serde_json::from_slice(&data)?)),
        )
    }

    pub fn publish(path: &OsStr) -> ExitCode {
        let result = (|| -> Result<String> {
            let observed = observed(serde_json::from_slice(&fs::read(path)?)?)?;
            let plan = &observed["plan"];
            crate::module_promotion::runtime::publish_report_layout(plan, &observed["layout"])?;
            crate::staged_compiler::runtime::wire_json(plan)
        })();
        match result {
            Ok(plan) => {
                println!("{plan}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("publish report plan: {e}");
                ExitCode::FAILURE
            }
        }
    }

    fn checkout_plan() -> Result<Value> {
        use crate::module_promotion::runtime::{
            publish_report_layout, report_source, verify_checkout,
        };
        use std::{env, io::Write, path::PathBuf};
        let capacity = crate::module_publication::runtime::report_capacity()?;
        let source = report_source()?;
        let dir = PathBuf::from(env::var_os("RUNNER_TEMP").ok_or("missing runner temp")?);
        if !dir.is_absolute() || !dir.is_dir() {
            return Err("expected an absolute runner temp directory".into());
        }
        let (mathlib, mathlib_version) =
            crate::module_page::runtime::mathlib()?.ok_or("missing mathlib manifest")?;
        let targets = crate::compiler_keys::runtime::checkout_targets()?.0["targets"].take();
        let result = observed(Checkout {
            mathlib,
            mathlib_version,
            targets: serde_json::from_value(targets)?,
            base_version: None,
            capacity,
            workers: 20,
        })?;
        let plan = &result["plan"];
        let lanes = plan["lanes"]
            .as_array()
            .ok_or("missing report lanes")?
            .len();
        let shards = plan["shards"]
            .as_object()
            .ok_or("missing report shards")?
            .len();
        if !job_plan(plan["source"] == source, lanes, shards) {
            return Err("report plan differs from checkout or worker limit".into());
        }
        let bytes = crate::staged_compiler::runtime::wire_json(plan)?;
        let partial = dir.join(format!("module-plan.{}.partial", std::process::id()));
        let mut file = fs::OpenOptions::new()
            .create_new(true)
            .write(true)
            .open(&partial)?;
        let persist = (|| -> Result<()> {
            writeln!(file, "{bytes}")?;
            file.sync_all()?;
            drop(file);
            verify_checkout(&source)?;
            publish_report_layout(plan, &result["layout"])?;
            verify_checkout(&source)?;
            fs::rename(&partial, dir.join("module-plan.json"))?;
            Ok(())
        })();
        if persist.is_err() {
            let _ = fs::remove_file(&partial);
        }
        persist?;
        if let Some(output) = env::var_os("GITHUB_OUTPUT").filter(|s| !s.is_empty()) {
            let mut file = fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(output)?;
            let matrix = (0..lanes).collect::<Vec<_>>();
            writeln!(
                file,
                "matrix={{\"lane\": {matrix:?}}}\nhas_work={}",
                lanes > 0
            )?;
        }
        Ok(json!({"shards":shards,"lanes":lanes}))
    }

    pub fn job() -> ExitCode {
        output(checkout_plan())
    }

    pub fn run(path: &OsStr) -> ExitCode {
        output(
            fs::read(path)
                .map_err(Into::into)
                .and_then(|data| compose(serde_json::from_slice(&data)?, false)),
        )
    }

    fn output(result: Result<Value>) -> ExitCode {
        match result {
            Ok(result) => {
                println!("{result}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("report publication: {e}");
                ExitCode::FAILURE
            }
        }
    }
}
