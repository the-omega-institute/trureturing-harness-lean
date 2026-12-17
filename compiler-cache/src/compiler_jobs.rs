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

#[cfg_attr(verus_keep_ghost, verus_spec(delay => ensures
    (delay > 0) == (matches == 0 && observed < 5),
    delay <= 40,
    matches == 0 && observed == 0 ==> delay == 1,
    matches == 0 && observed == 1 ==> delay == 4,
    matches == 0 && observed == 2 ==> delay == 10,
    matches == 0 && observed == 3 ==> delay == 20,
    matches == 0 && observed == 4 ==> delay == 40
))]
fn lookup_delay(observed: u64, matches: usize) -> u64 {
    if matches != 0 || observed >= 5 {
        0
    } else if observed == 0 {
        1
    } else if observed == 1 {
        4
    } else if observed == 2 {
        10
    } else if observed == 3 {
        20
    } else {
        40
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (1 <= observed && observed <= 5 && matches == 1 && identifier > 0)
))]
fn confirmed_child(observed: u64, matches: usize, identifier: u64) -> bool {
    observed > 0 && observed <= 5 && matches == 1 && identifier > 0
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

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (unique && live && artifact > 0 && expected > 0 && owner == expected)
))]
fn result_artifact(unique: bool, live: bool, artifact: u64, expected: u64, owner: u64) -> bool {
    unique && live && artifact > 0 && expected > 0 && owner == expected
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (unique && !encrypted && consistent && central@ == name@ && local@ == name@)
))]
fn result_member(
    central: &[u8],
    local: &[u8],
    name: &[u8],
    unique: bool,
    encrypted: bool,
    consistent: bool,
) -> bool {
    unique
        && !encrypted
        && consistent
        && crate::publication_policy::equal_bytes(central, name)
        && crate::publication_policy::equal_bytes(local, name)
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

    fn resolve(dispatch: &Dispatch, observed: u64, ids: &[u64]) -> Result<Value> {
        if observed > 5 || (observed == 0 && !ids.is_empty()) {
            return Err("invalid compiler run observation".into());
        }
        // An uncertain POST can only be followed by reads. Never choose the first
        // of several matching rows, even if two pages report the same identifier.
        let delay = lookup_delay(observed, ids.len());
        if delay != 0 {
            return Ok(json!({"delay":delay, "poll":observed+1}));
        }
        let id = ids.first().copied().unwrap_or(0);
        if confirmed_child(observed, ids.len(), id) {
            return Ok(json!({"identifier":id}));
        }
        if !ids.is_empty() {
            return Err(format!("multiple workflow runs match dispatch {}", dispatch.title).into());
        }
        Ok(json!({"error":format!("cannot identify the child run for {}",dispatch.title)}))
    }

    fn execute(path: &OsStr, command: &OsStr) -> Result<Value> {
        let mut request: Value = serde_json::from_slice(&fs::read(path)?)?;
        let dispatch: Dispatch = serde_json::from_value(request["dispatch"].take())?;
        if dispatch.workflow_id == 0 || dispatch.repo.is_empty() || dispatch.title.is_empty() {
            return Err("invalid compiler dispatch".into());
        }
        if command == "select-compiler-runs" || command == "resolve-compiler-dispatch" {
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
            if command == "select-compiler-runs" {
                return Ok(json!(ids));
            }
            let observed = request["poll"]
                .as_u64()
                .ok_or("missing compiler poll number")?;
            if observed == 0 && !rows.is_empty() {
                return Err("unexpected initial compiler listing".into());
            }
            resolve(&dispatch, observed, &ids)
        } else {
            results(&dispatch, serde_json::from_value(request)?)
        }
    }

    #[derive(Deserialize)]
    struct ArtifactRequest {
        identifier: u64,
        attempt: u64,
        batch: u64,
        artifacts: Vec<Value>,
    }

    fn read_archive(raw: &[u8], digest: &str) -> Result<Value> {
        use rawzip::{CompressionMethod, ZipArchive};
        use sha2::{Digest, Sha256};
        use std::io::Read;

        let observed = format!("sha256:{:x}", Sha256::digest(raw));
        if !crate::publication_policy::equal_bytes(observed.as_bytes(), digest.as_bytes()) {
            return Err("child result archive digest differs".into());
        }
        let archive = ZipArchive::from_slice(raw)?;
        let mut entries = archive.entries();
        let entry = entries.next_entry()?.ok_or("empty child result archive")?;
        let member = archive.get_entry(entry.wayfinder())?;
        let local = member.local_header();
        let method = entry.compression_method();
        if !result_member(
            entry.file_path().as_bytes(),
            local.file_path().as_bytes(),
            b"result.json",
            entries.next_entry()?.is_none(),
            entry.flags().is_encrypted() || local.flags().is_encrypted(),
            method == local.compression_method(),
        ) {
            return Err("unexpected child result archive contents".into());
        }
        let reader: Box<dyn Read + '_> = match method {
            CompressionMethod::STORE => Box::new(member.data()),
            CompressionMethod::DEFLATE => {
                Box::new(flate2::bufread::DeflateDecoder::new(member.data()))
            }
            _ => return Err("unsupported child result compression".into()),
        };
        // Parse to EOF so the reader checks both size and CRC before returning any JSON.
        Ok(serde_json::from_reader(member.verifying_reader(reader))?)
    }

    fn artifact(path: &OsStr, archive: Option<&OsStr>) -> Result<Value> {
        let request: ArtifactRequest = serde_json::from_slice(&fs::read(path)?)?;
        let name = format!("compiler-result-{}-{}", request.attempt, request.batch);
        let mut matches = request.artifacts.iter().filter(|row| row["name"] == name);
        let Some(row) = matches.next() else {
            // Absence is retryable only while listing the child's artifacts.
            return if archive.is_none() {
                Ok(Value::Null)
            } else {
                Err("missing child result artifact".into())
            };
        };
        let id = row["id"].as_u64().unwrap_or(0);
        let owner = row
            .get("workflow_run")
            .map_or(request.identifier, |run| run["id"].as_u64().unwrap_or(0));
        if !result_artifact(
            matches.next().is_none(),
            row["expired"] == false,
            id,
            request.identifier,
            owner,
        ) {
            return Err(format!(
                "child {} has no unique live result artifact",
                request.identifier
            )
            .into());
        }
        match archive {
            None => Ok(json!(id)),
            Some(zip) => read_archive(
                &fs::read(zip)?,
                row["digest"]
                    .as_str()
                    .ok_or("missing child result digest")?,
            ),
        }
    }

    pub fn artifact_command(path: &OsStr, archive: Option<&OsStr>) -> ExitCode {
        write_result(artifact(path, archive))
    }

    pub fn run(path: &OsStr, command: &OsStr) -> ExitCode {
        write_result(execute(path, command))
    }

    fn write_result(result: Result<Value>) -> ExitCode {
        match result {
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
