//! Select the protected module planner and publish the compiler plan for the checked-out source.
use crate::publication_policy::equal_bytes;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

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

enum Planner {
    Compiler,
    Report,
    Refuse,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result is Compiler) == (kind@ == "compiler".spec_bytes()),
    (result is Report) == (kind@ == "report".spec_bytes() && report_checkout),
    (result is Refuse) == (kind@ != "compiler".spec_bytes() &&
        (kind@ != "report".spec_bytes() || !report_checkout)),
))]
fn planner(kind: &[u8], report_checkout: bool) -> Planner {
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal_strlit("compiler");
        reveal_strlit("report");
        vstd::string::is_ascii_spec_bytes("compiler");
        vstd::string::is_ascii_spec_bytes("report");
    }
    if equal_bytes(kind, "compiler".as_bytes()) {
        Planner::Compiler
    } else if report_checkout && equal_bytes(kind, "report".as_bytes()) {
        Planner::Report
    } else {
        Planner::Refuse
    }
}

enum CompilerPlan<S, T, E> {
    Saved(S, T),
    Checkout(S),
    Unsupported,
    Failed(E),
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    match observed {
        Err(error) => result == CompilerPlan::<S, T, E>::Failed(error),
        Ok((source, Some(saved))) => result == CompilerPlan::<S, T, E>::Saved(source, saved),
        Ok((source, None)) => if supported {
            result == CompilerPlan::<S, T, E>::Checkout(source)
        } else { result is Unsupported },
    },
))]
fn compiler_plan<S, T, E>(
    observed: Result<(S, Option<T>), E>,
    supported: bool,
) -> CompilerPlan<S, T, E> {
    match observed {
        Err(error) => CompilerPlan::Failed(error),
        Ok((source, Some(saved))) => CompilerPlan::Saved(source, saved),
        Ok((source, None)) if supported => CompilerPlan::Checkout(source),
        Ok((_, None)) => CompilerPlan::Unsupported,
    }
}

// The host appends one LF and preserves every other byte, including spaces.
#[cfg_attr(verus_keep_ghost, verus_spec(end => ensures
    end <= bytes.len(),
    end > 0 ==> bytes@[end - 1] != 10 && bytes@[end - 1] != 13,
    forall|i: int| end <= i < bytes.len() ==> #[trigger] bytes@[i] == 10 || bytes@[i] == 13,
))]
fn saved_end(bytes: &[u8]) -> usize {
    let mut end = bytes.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant end <= bytes.len(),
            forall|i: int| end <= i < bytes.len() ==> #[trigger] bytes@[i] == 10 || bytes@[i] == 13,
        decreases end,
    ))]
    while end > 0 {
        if !matches!(bytes[end - 1], 10 | 13) {
            return end;
        }
        end -= 1;
    }
    end
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::module_promotion::runtime::{
        baseline, compiler_outputs, publication_source, saved_compiler_plan, verify_checkout,
    };
    use serde_json::{Value, json};
    use std::{env, fs, io::Write, path::PathBuf, process::ExitCode};
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    fn plan_directory() -> Result<PathBuf> {
        let dir = PathBuf::from(env::var_os("RUNNER_TEMP").ok_or("missing runner temp")?);
        if !dir.is_absolute() || !dir.is_dir() {
            return Err("expected an absolute runner temp directory".into());
        }
        Ok(dir)
    }

    fn checkout(missed: Option<String>) -> Result<Value> {
        let (capacity, workers) = crate::module_publication::runtime::compiler_limits()?;
        let source = match missed {
            Some(source) => {
                verify_checkout(&source)?;
                source
            }
            None => publication_source(false)?,
        };
        let dir = plan_directory()?;
        let (mathlib, version) =
            crate::module_page::runtime::mathlib()?.ok_or("missing mathlib manifest")?;
        let (mut keys, interface) = crate::compiler_keys::runtime::checkout_targets()?;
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
        let mut request = crate::compiler_layout::runtime::layout(
            &source,
            &mathlib,
            &version,
            capacity,
            keys["targets"].take(),
            base,
            legacy,
        )?;
        // Selection can invalidate an inherited shard after reading its imports.
        // The writer must see that filtered plan, not the original allocation.
        let selection = crate::compiler_selection::runtime::selection(
            request["plan"].take(),
            request["base"].clone(),
            &modules,
        )?;
        let plan = selection["plan"].clone();
        let schedule = crate::compiler_schedule::runtime::scheduled(selection, &modules, workers)?;
        let recovered = crate::compiler_recovery::runtime::recover(&plan, schedule)?;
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
        publish(&dir, &source, lanes, || {
            crate::compiler_writer::runtime::persist(&result, layout.as_deref())
        })?;
        Ok(json!({"lanes":lanes,"shards":shards}))
    }

    fn publish(
        dir: &std::path::Path,
        source: &str,
        lanes: usize,
        produce: impl FnOnce() -> Result<Vec<u8>>,
    ) -> Result<()> {
        let partial = dir.join(format!("module-plan.{}.partial", std::process::id()));
        let mut file = fs::OpenOptions::new()
            .create_new(true)
            .write(true)
            .open(&partial)?;
        let store = (|| -> Result<()> {
            let data = produce()?;
            file.write_all(&data)?;
            writeln!(file)?;
            file.sync_all()?;
            drop(file);
            verify_checkout(source)?;
            fs::rename(&partial, dir.join("module-plan.json"))?;
            Ok(())
        })();
        if store.is_err() {
            let _ = fs::remove_file(partial);
        }
        store?;
        compiler_outputs(lanes)
    }

    fn select_plan() -> Result<ExitCode> {
        let kind = env::var("INPUT_KIND")?;
        let report = env::var("LEAN_REPORT_PLAN_CHECKOUT").as_deref() == Ok("true");
        match planner(kind.as_bytes(), report) {
            Planner::Report => return Ok(crate::report_matrix::runtime::job()),
            Planner::Refuse => return Err("expected compiler or selected report checkout".into()),
            Planner::Compiler => {}
        }
        let observed = saved_compiler_plan();
        let supported = matches!(&observed, Ok((_, None)))
            && crate::module_publication::runtime::checkout_supported(&kind, "module-plan");
        match compiler_plan(observed, supported) {
            CompilerPlan::Failed(error) => Err(error),
            CompilerPlan::Unsupported => {
                Err("compiler checkout planning unavailable after replay miss".into())
            }
            CompilerPlan::Checkout(source) => Ok(compiler_job(Some(source))),
            CompilerPlan::Saved(source, plan) => {
                let mut bytes = plan.data;
                bytes.truncate(saved_end(&bytes));
                publish(&plan_directory()?, &source, plan.lanes, || Ok(bytes))?;
                writeln!(
                    std::io::stdout().lock(),
                    "{{\"shards\":{},\"lanes\":{}}}",
                    plan.shards,
                    plan.lanes
                )?;
                Ok(ExitCode::SUCCESS)
            }
        }
    }

    pub fn plan_action() -> ExitCode {
        select_plan().unwrap_or_else(|error| {
            eprintln!("module plan: {error}");
            ExitCode::FAILURE
        })
    }

    pub fn job() -> ExitCode {
        compiler_job(None)
    }

    fn compiler_job(missed: Option<String>) -> ExitCode {
        match checkout(missed) {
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
