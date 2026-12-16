//! Project one protected compiler dispatch onto a worker's inputs.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (jobs > 0 && jobs <= 256 && jobs == distinct && jobs == bundled && selected && exclusive)
))]
fn dispatch(jobs: usize, distinct: usize, bundled: usize, selected: bool, exclusive: bool) -> bool {
    jobs > 0 && jobs <= 256 && jobs == distinct && jobs == bundled && selected && exclusive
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
            if !(1..=9_007_199_254_740_991).contains(&job.batch)
                || !matches!(job.phase.as_str(), "units" | "shards")
            {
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
        match select(plan, bundle, receipts) {
            Ok(result) => {
                println!("{result}");
                ExitCode::SUCCESS
            }
            Err(err) => {
                eprintln!("select compiler matrix: {err}");
                ExitCode::FAILURE
            }
        }
    }
}
