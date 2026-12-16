//! Match compiler dispatches and resolve outcomes for one outstanding run.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (workflow && title && bot && dispatched && dev && repository && head)
))]
fn matches_run(
    workflow: bool,
    title: bool,
    bot: bool,
    dispatched: bool,
    dev: bool,
    repository: bool,
    head: bool,
) -> bool {
    workflow && title && bot && dispatched && dev && repository && head
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (expected == actual && first && unique)
))]
fn belongs(expected: u64, actual: u64, first: bool, unique: bool) -> bool {
    expected == actual && first && unique
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (finished || terminal)
))]
fn resolved(finished: bool, terminal: bool) -> bool {
    finished || terminal
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use serde::Deserialize;
    use serde_json::{Value, json};
    use std::{
        collections::{BTreeMap, BTreeSet},
        ffi::OsStr,
        fs,
        process::ExitCode,
    };

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    #[derive(Deserialize)]
    struct Dispatch {
        workflow_id: u64,
        repo: String,
        title: String,
    }

    impl Dispatch {
        fn matches(&self, row: &Value) -> bool {
            matches_run(
                row["workflow_id"] == self.workflow_id,
                row["display_title"] == self.title,
                row["actor"]["login"] == "github-actions[bot]",
                row["event"] == "workflow_dispatch",
                row["head_branch"] == "dev",
                row["repository"]["full_name"] == self.repo,
                row["head_repository"]["full_name"] == self.repo,
            )
        }
    }

    fn first(row: &Value) -> bool {
        row.get("run_attempt").is_none_or(|attempt| attempt == 1)
    }

    fn conclusion(row: &Value) -> Result<&str> {
        row["conclusion"]
            .as_str()
            .ok_or_else(|| "missing compiler conclusion".into())
    }

    #[derive(Deserialize)]
    struct Poll {
        identifier: u64,
        matrix: bool,
        batches: Vec<u64>,
        row: Value,
        #[serde(default)]
        exact: bool,
        jobs: Option<Vec<Value>>,
    }

    fn results(dispatch: &Dispatch, poll: Poll) -> Result<Value> {
        let Poll {
            identifier,
            matrix,
            batches,
            row,
            exact,
            jobs,
        } = poll;
        let distinct = batches.iter().collect::<BTreeSet<_>>();
        if identifier == 0
            || batches.is_empty()
            || batches.len() > 256
            || (!matrix && batches.len() != 1)
            || batches.len() != distinct.len()
            || batches.contains(&0)
        {
            return Err("invalid compiler poll".into());
        }
        let terminal = row["status"] == "completed";
        if !matrix && !terminal && !row.is_null() {
            return Ok(json!({"results":[]}));
        }
        let matched = dispatch.matches(&row);
        if !matched && !exact {
            return Ok(json!({"fetch":"run"}));
        }
        if !belongs(
            identifier,
            row["id"].as_u64().unwrap_or(0),
            !matrix || first(&row),
            true,
        ) || (!matched && terminal)
        {
            return Err(format!("untrusted compiler workflow run {identifier}").into());
        }
        if !matched || (!terminal && row["status"] != "in_progress") {
            return Ok(json!({"results":[]}));
        }
        if !matrix {
            return Ok(json!({"results":[[batches[0],conclusion(&row)?]]}));
        }
        let Some(jobs) = jobs else {
            return Ok(json!({"fetch":"jobs"}));
        };
        let mut indexed = BTreeMap::new();
        for job in &jobs {
            let name = job["name"].as_str().ok_or("missing job name")?;
            if !name.starts_with("compiler batch ") {
                continue;
            }
            if !belongs(
                identifier,
                job["run_id"].as_u64().unwrap_or(0),
                first(job),
                indexed.insert(name, job).is_none(),
            ) {
                return Err(format!(
                    "ambiguous or untrusted job {name} in compiler run {identifier}"
                )
                .into());
            }
        }
        let mut outcomes = Vec::new();
        for batch in batches {
            let name = format!("compiler batch {batch}");
            let completed = indexed
                .get(name.as_str())
                .filter(|job| job["status"] == "completed");
            if resolved(completed.is_some(), terminal) {
                let status = match completed {
                    Some(job) => conclusion(job)?.to_owned(),
                    None => format!("missing completed job in {} matrix", conclusion(&row)?),
                };
                outcomes.push((batch, status));
            }
        }
        Ok(json!({"results":outcomes}))
    }

    fn execute(path: &OsStr, select: bool) -> Result<Value> {
        let mut request: Value = serde_json::from_slice(&fs::read(path)?)?;
        let dispatch: Dispatch = serde_json::from_value(request["dispatch"].take())?;
        if dispatch.workflow_id == 0 || dispatch.repo.is_empty() || dispatch.title.is_empty() {
            return Err("invalid compiler dispatch".into());
        }
        if select {
            let rows = request["rows"].as_array().ok_or("missing compiler runs")?;
            let ids: Vec<_> = rows
                .iter()
                .filter(|row| dispatch.matches(row))
                .map(|row| {
                    row["id"]
                        .as_u64()
                        .filter(|&id| id > 0)
                        .ok_or("missing compiler run id")
                })
                .collect::<std::result::Result<_, _>>()?;
            Ok(json!(ids))
        } else {
            results(&dispatch, serde_json::from_value(request)?)
        }
    }

    pub fn run(path: &OsStr, select: bool) -> ExitCode {
        match execute(path, select) {
            Ok(value) => {
                println!("{value}");
                ExitCode::SUCCESS
            }
            Err(error) => {
                eprintln!("{error}");
                ExitCode::FAILURE
            }
        }
    }
}
