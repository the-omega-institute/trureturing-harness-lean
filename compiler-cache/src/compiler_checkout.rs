//! Cold compiler planning from a protected, checked-out publication source.
use crate::publication_policy::equal_bytes;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (source@==selected@ && same_environment && !historical)
))]
fn current(source: &[u8], selected: &[u8], same_environment: bool, historical: bool) -> bool {
    same_environment && !historical && equal_bytes(source, selected)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (workers>0 && lanes<=workers && lanes<=shards)
))]
fn valid_lanes(lanes: usize, workers: usize, shards: usize) -> bool {
    workers > 0 && lanes <= workers && lanes <= shards
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (!baseline && count>0)
))]
fn needs_history(baseline: bool, count: usize) -> bool {
    !baseline && count > 0
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::module_promotion::runtime::{baseline, publication_source, verify_checkout};
    use serde_json::{Value, json};
    use std::{env, fs, io::Write, path::PathBuf, process::ExitCode};
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    fn checkout() -> Result<Value> {
        let (capacity, workers) = crate::module_publication::runtime::compiler_limits()?;
        let source = publication_source(false)?;
        let dir = PathBuf::from(env::var_os("RUNNER_TEMP").ok_or("missing runner temp")?);
        if !dir.is_absolute() || !dir.is_dir() {
            return Err("expected an absolute runner temp directory".into());
        }
        let (mathlib, version) =
            crate::module_page::runtime::mathlib()?.ok_or("missing mathlib manifest")?;
        let (mut keys, interface) = crate::compiler_keys::runtime::checkout_targets(&[])?;
        let base = match baseline(&["compiler".into()])? {
            Some(bytes) => serde_json::from_slice(&bytes)?,
            None => Value::Null,
        };
        // A successful empty lookup is part of the saved plan. A failed
        // lookup must leave the plan independent of all historical rows.
        let legacy = if needs_history(
            !base.is_null(),
            keys["targets"].as_object().ok_or("missing targets")?.len(),
        ) {
            let observed =
                crate::legacy_keys::runtime::derive(&keys, &interface).and_then(|mut req| {
                    req["modules"] = keys["modules"].clone();
                    req["source"] = json!(source);
                    crate::legacy_discovery::runtime::discover(req)
                });
            observed.unwrap_or_else(|error| {
                eprintln!("Compiler checkpoints unavailable; continuing with Lake: {error}");
                Value::Null
            })
        } else {
            Value::Null
        };
        let modules = keys["modules"].take();
        drop(keys["graph"].take());
        drop(keys["external"].take());
        let mut request = crate::compiler_layout::runtime::layout(json!({
            "source":source,"mathlib":mathlib,"mathlib_version":version,"capacity":capacity,
            "targets":keys["targets"].take(),"base":base,"legacy":legacy
        }))?;
        if request["plan"]["historical_index"] == true {
            return Err("historical compiler index requires its original planner".into());
        }
        // Selection can invalidate an inherited shard after reading its imports.
        // The writer must see that filtered plan, not the original allocation.
        let selection = crate::compiler_selection::runtime::selection(
            request["plan"].take(),
            request["base"].clone(),
            &modules,
        )?;
        let plan = selection["plan"].clone();
        let schedule = crate::compiler_schedule::runtime::scheduled(selection, &modules, workers)?;
        let recovered =
            crate::compiler_recovery::runtime::recover(json!({"plan":plan,"schedule":schedule}))?;
        let snapshot = crate::compiler_workers::runtime::capture(
            json!({"plan":plan,"schedule":recovered,"modules":modules}),
        )?;
        if !current(
            source.as_bytes(),
            plan["source"]
                .as_str()
                .ok_or("missing planned source")?
                .as_bytes(),
            snapshot["environment"] == keys["environment"],
            plan["historical_index"] == true,
        ) {
            return Err("compiler source or environment changed".into());
        }
        request["workers"] = json!(workers);
        request["plan"] = plan;
        request["schedule"] = snapshot;
        let (result, layout) = crate::compiler_writer::runtime::compose(request)?;
        let lanes = result["lanes"]
            .as_array()
            .ok_or("missing compiler lanes")?
            .len();
        let shards = result["shards"]
            .as_object()
            .ok_or("missing compiler shards")?
            .len();
        if !valid_lanes(lanes, workers, shards) {
            return Err("invalid compiler lane count".into());
        }
        let partial = dir.join(format!("module-plan.{}.partial", std::process::id()));
        let mut file = fs::OpenOptions::new()
            .create_new(true)
            .write(true)
            .open(&partial)?;
        let store = (|| -> Result<()> {
            let data = crate::compiler_writer::runtime::persist(&result, layout.as_deref(), true)?
                .ok_or("missing compiler plan")?;
            file.write_all(&data)?;
            writeln!(file)?;
            file.sync_all()?;
            drop(file);
            verify_checkout(&source)?;
            fs::rename(&partial, dir.join("module-plan.json"))?;
            Ok(())
        })();
        if store.is_err() {
            let _ = fs::remove_file(partial);
        }
        store?;
        if let Some(output) = env::var_os("GITHUB_OUTPUT").filter(|s| !s.is_empty()) {
            let mut file = fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(output)?;
            writeln!(file, "matrix={{\"lane\": []}}\nhas_work={}", lanes > 0)?;
        }
        Ok(json!({"lanes":lanes,"shards":shards}))
    }
    pub fn job() -> ExitCode {
        match checkout() {
            Ok(result) => {
                println!("{result}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("compiler checkout: {e}");
                ExitCode::FAILURE
            }
        }
    }
}
