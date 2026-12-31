//! Build one shared compiler dispatch and project it onto each worker's inputs.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (id > 0 && id <= 9007199254740991 && (units || shards) && !(units && shards))
))]
fn valid_job(id: u64, units: bool, shards: bool) -> bool {
    id > 0 && id <= 9_007_199_254_740_991 && units != shards
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (!known || same)
))]
fn compatible_receipt(known: bool, same: bool) -> bool {
    !known || same
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (jobs > 0 && jobs <= 256 && jobs == distinct)
))]
fn manifest(jobs: usize, distinct: usize) -> bool {
    jobs > 0 && jobs <= 256 && jobs == distinct
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (jobs > 0 && jobs <= 256 && jobs == distinct && jobs == bundled && selected && exclusive)
))]
fn dispatch(jobs: usize, distinct: usize, bundled: usize, selected: bool, exclusive: bool) -> bool {
    manifest(jobs, distinct) && jobs == bundled && selected && exclusive
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (source && phase && count > 0 && count == distinct && count == known)
))]
fn assignment(source: bool, phase: bool, count: usize, distinct: usize, known: usize) -> bool {
    source && phase && count > 0 && count == distinct && count == known
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (requested == found && requested == unique)
))]
fn scoped_receipts(requested: usize, found: usize, unique: usize) -> bool {
    requested == found && requested == unique
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::publication_policy::lowercase_hex;
    use serde::Deserialize;
    use serde_json::{Value, json};
    use std::{
        collections::{BTreeMap, BTreeSet},
        env,
        ffi::OsStr,
        fs,
        process::ExitCode,
    };

    #[derive(Deserialize)]
    struct Job {
        batch: u64,
        phase: String,
    }

    #[derive(Deserialize)]
    struct Bundle {
        batches: BTreeMap<String, Value>,
        receipts: BTreeMap<String, Value>,
    }

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    pub(crate) type Group = (u64, String, Vec<Value>, BTreeMap<String, Value>);

    fn validate_values(phase: &str, values: &[Value]) -> Result<()> {
        let mut seen = BTreeSet::new();
        for value in values {
            let valid = if phase == "units" {
                value
                    .as_str()
                    .is_some_and(|s| lowercase_hex(s.as_bytes(), 64))
            } else {
                value.as_u64().is_some_and(|n| n <= 9_007_199_254_740_991)
            };
            if !valid || !seen.insert(value.to_string()) {
                return Err("invalid compiler matrix assignment".into());
            }
        }
        if values.is_empty() {
            return Err("empty compiler matrix assignment".into());
        }
        Ok(())
    }

    pub(crate) fn validate_dispatch(batch: u64, phase: &str, assignment: &[Value]) -> Result<()> {
        if phase == "matrix" {
            let mut ids = BTreeSet::new();
            for job in assignment {
                let id = job["batch"].as_u64().ok_or("missing compiler batch")?;
                if !valid_job(id, job["phase"] == "units", job["phase"] == "shards") {
                    return Err("invalid compiler matrix job".into());
                }
                ids.insert(id);
            }
            if !manifest(assignment.len(), ids.len()) || assignment[0]["batch"] != batch {
                return Err("invalid compiler dispatch matrix".into());
            }
        } else {
            if !valid_job(batch, phase == "units", phase == "shards") {
                return Err("invalid compiler dispatch batch".into());
            }
            validate_values(phase, assignment)?;
        }
        Ok(())
    }

    pub(crate) fn compose(groups: &[Group], output: &OsStr) -> Result<Value> {
        let mut jobs = Vec::new();
        let mut batches = BTreeMap::new();
        let mut shared = BTreeMap::<&str, &Value>::new();
        for (id, phase, values, receipts) in groups {
            if !valid_job(*id, phase == "units", phase == "shards")
                || batches.contains_key(&id.to_string())
            {
                return Err("invalid compiler matrix batch numbers or phase".into());
            }
            validate_values(phase, values)?;
            let mut keys = Vec::new();
            for (key, row) in receipts {
                if !lowercase_hex(key.as_bytes(), 64) || !row.is_object() {
                    return Err("invalid matrix prerequisite receipts".into());
                }
                let previous = shared.get(key.as_str()).copied();
                if !compatible_receipt(previous.is_some(), previous == Some(row)) {
                    return Err(format!("conflicting compiler receipts for {key}").into());
                }
                keys.push(key);
                shared.entry(key.as_str()).or_insert(row);
            }
            jobs.push(json!({"batch":id,"phase":phase}));
            batches.insert(
                id.to_string(),
                json!({"phase":phase,"assignment":values,"receipts":keys}),
            );
        }
        if !manifest(jobs.len(), batches.len()) {
            return Err("a compiler matrix requires 1 to 256 distinct batches".into());
        }
        let data = crate::staged_compiler::runtime::wire_json(
            &json!({"batches":batches,"receipts":shared}),
        )?;
        fs::write(output, data)?;
        Ok(Value::Array(jobs))
    }

    pub fn build(input: &OsStr, output: &OsStr) -> ExitCode {
        print_result((|| {
            compose(
                &serde_json::from_slice::<Vec<Group>>(&fs::read(input)?)?,
                output,
            )
        })())
    }

    fn select(plan: &OsStr, bundle: &OsStr, receipts: &OsStr) -> Result<Value> {
        let jobs: Vec<Job> = serde_json::from_str(&env::var("COMPILER_ASSIGNMENT")?)?;
        let id = env::var("COMPILER_BATCH")?;
        let phase = env::var("COMPILER_BATCH_PHASE")?;
        let exclusive = ["COMPILER_RECEIPTS", "COMPILER_RECEIPT_DIGEST"]
            .iter()
            .all(|key| env::var_os(key).is_none_or(|v| v.is_empty()));
        let mut ids = BTreeSet::new();
        let mut selected = false;
        for job in &jobs {
            if !valid_job(job.batch, job.phase == "units", job.phase == "shards") {
                return Err("invalid compiler matrix dispatch".into());
            }
            let key = job.batch.to_string();
            selected |= key == id && job.phase == phase;
            ids.insert(key);
        }
        let bundle: Bundle = serde_json::from_slice(&fs::read(bundle)?)?;
        if !dispatch(
            jobs.len(),
            ids.len(),
            bundle.batches.len(),
            selected,
            exclusive,
        ) || !ids.iter().eq(bundle.batches.keys())
        {
            return Err("invalid compiler matrix dispatch".into());
        }
        let batch = &bundle.batches[&id];
        let plan: Value = serde_json::from_slice(&fs::read(plan)?)?;
        let source = env::var("COMPILER_SOURCE")?;
        let values = batch["assignment"]
            .as_array()
            .ok_or("missing matrix assignment")?;
        let mut distinct = BTreeSet::new();
        let mut known = 0;
        for value in values {
            if phase == "units" {
                if let Some(key) = value
                    .as_str()
                    .filter(|key| lowercase_hex(key.as_bytes(), 64))
                {
                    distinct.insert(key.to_owned());
                    if plan["compiler_dag"]["units"].get(key).is_some() {
                        known += 1;
                    }
                }
            } else if let Some(lane) = value.as_u64() {
                distinct.insert(lane.to_string());
                if plan["lanes"]
                    .as_array()
                    .is_some_and(|lanes| lane < lanes.len() as u64)
                {
                    known += 1;
                }
            }
        }
        if !assignment(
            plan["kind"] == "compiler"
                && lowercase_hex(source.as_bytes(), 40)
                && plan["source"] == source,
            batch["phase"] == phase,
            values.len(),
            distinct.len(),
            known,
        ) {
            return Err("compiler matrix assignment differs from pinned plan".into());
        }
        let required = batch["receipts"]
            .as_array()
            .ok_or("invalid matrix prerequisite receipts")?;
        let mut rows = BTreeMap::new();
        let mut found = 0;
        for key in required {
            let Some(key) = key.as_str().filter(|k| lowercase_hex(k.as_bytes(), 64)) else {
                return Err("invalid matrix prerequisite receipts".into());
            };
            if let Some(row) = bundle.receipts.get(key) {
                rows.insert(key, row);
                found += 1;
            }
        }
        if !scoped_receipts(required.len(), found, rows.len()) {
            return Err("invalid matrix prerequisite receipts".into());
        }
        fs::write(receipts, serde_json::to_vec(&rows)?)?;
        Ok(json!({"phase":phase,"assignment":values}))
    }

    pub fn run(plan: &OsStr, bundle: &OsStr, receipts: &OsStr) -> ExitCode {
        print_result(select(plan, bundle, receipts))
    }

    fn print_result(result: Result<Value>) -> ExitCode {
        match result {
            Ok(result) => {
                println!("{result}");
                ExitCode::SUCCESS
            }
            Err(err) => {
                eprintln!("compiler matrix: {err}");
                ExitCode::FAILURE
            }
        }
    }
}
