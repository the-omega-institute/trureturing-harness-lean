//! Publish the admitted Report plan under a fresh immutable assignment name.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(next => ensures
    (next is Some) == (batch < u64::MAX),
    next matches Some(n) ==> n > 0 && n == batch + 1,
))]
fn next_batch(batch: u64) -> Option<u64> {
    batch.checked_add(1)
}

enum UploadAction {
    ReadOutput,
    Retry(u8, u64),
    Reject,
}

#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    (action is ReadOutput) == success,
    (action is Retry) == (!success && 1 <= attempt < 3),
    action matches UploadAction::Retry(next, wait) ==>
        next == attempt + 1 && 2 <= next <= 3
        && wait == (if attempt == 1 { 10u64 } else { 20u64 }),
    (action is Reject) == (!success && (attempt < 1 || attempt >= 3)),
))]
fn upload_action(success: bool, attempt: u8) -> UploadAction {
    if success {
        return UploadAction::ReadOutput;
    }
    match attempt {
        1 => UploadAction::Retry(2, 10),
        2 => UploadAction::Retry(3, 20),
        _ => UploadAction::Reject,
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn decimal_prefix(bytes: Seq<u8>, end: nat) -> int
        decreases end
    {
        if end == 0 { 0 } else {
            10 * decimal_prefix(bytes, (end - 1) as nat) + bytes[end as int - 1] as int - 48
        }
    }

    spec fn valid_id(bytes: Seq<u8>) -> bool {
        bytes.len() > 0 && 49 <= bytes[0] <= 57
            && (forall|j: int| 0 < j < bytes.len() ==> 48 <= #[trigger] bytes[j] <= 57)
            && (forall|j: int| 0 < j <= bytes.len() ==>
                #[trigger] decimal_prefix(bytes, j as nat) <= u64::MAX as int)
    }
}

// The value must have the canonical spelling of a positive u64.
#[cfg_attr(verus_keep_ghost, verus_spec(id => ensures
    (id is Some) == valid_id(bytes@),
    id matches Some(n) ==> n > 0 && n as int == decimal_prefix(bytes@, bytes.len() as nat),
))]
fn positive_id(bytes: &[u8]) -> Option<u64> {
    if bytes.len() == 0 || bytes[0] < 49u8 || bytes[0] > 57u8 {
        return None;
    }
    let mut n = (bytes[0] - 48u8) as u64;
    let mut i = 1;
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal_with_fuel(decimal_prefix, 2);
        assert(decimal_prefix(bytes@, 0) == 0);
        assert(decimal_prefix(bytes@, 1) == n as int);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 1 <= i <= bytes.len(), 49 <= bytes@[0] <= 57,
            n > 0, n as int == decimal_prefix(bytes@, i as nat),
            forall|j: int| 0 < j < i ==> 48 <= #[trigger] bytes@[j] <= 57,
            forall|j: int| 0 < j <= i ==>
                #[trigger] decimal_prefix(bytes@, j as nat) <= u64::MAX as int,
        decreases bytes.len() - i,
    ))]
    while i < bytes.len() {
        let byte = bytes[i];
        if byte < 48u8 || byte > 57u8 {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(!(forall|j: int| 0 < j < bytes.len() ==>
                    48 <= #[trigger] bytes@[j] <= 57));
            }
            return None;
        }
        let next = (n as u128) * 10 + (byte - 48u8) as u128;
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal_with_fuel(decimal_prefix, 2);
            assert((i + 1) - 1 == i);
            assert(decimal_prefix(bytes@, (i + 1) as nat) == next as int);
        }
        if next > u64::MAX as u128 {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(!(forall|j: int| 0 < j <= bytes.len() ==>
                    #[trigger] decimal_prefix(bytes@, j as nat) <= u64::MAX as int));
            }
            return None;
        }
        n = next as u64;
        i += 1;
    }
    Some(n)
}

#[cfg_attr(verus_keep_ghost, verus_spec(id => ensures
    (id is Some) == (opening.len() > 0 && opening@ == closing@ && opening@ != value@
        && valid_id(value@)),
    id matches Some(n) ==> n > 0 && n as int == decimal_prefix(value@, value.len() as nat),
))]
fn delimited_id(opening: &[u8], value: &[u8], closing: &[u8]) -> Option<u64> {
    use crate::inspector_rows::equal_bytes;

    if opening.len() == 0 || !equal_bytes(opening, closing) || equal_bytes(opening, value) {
        return None;
    }
    positive_id(value)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use runtime::upload;

#[cfg(not(verus_keep_ghost))]
mod runtime {
    use super::{delimited_id, next_batch, upload_action, UploadAction};
    use crate::{assignment::write_name, observer_io::wire_json};
    use serde_json::{json, value::RawValue, Value};
    use std::{
        env, fs,
        io::{self, Write},
        os::fd::AsFd,
        path::Path,
        process::{Command, ExitStatus, Stdio},
        thread,
        time::Duration,
    };

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    /// Stage the execution already admitted by the protected publisher command.
    pub(crate) fn upload(
        phase: &str,
        attempt: u64,
        batch: u64,
        execution: (&Value, Option<&RawValue>),
    ) -> Result<(u64, u64)> {
        let runner = env::var_os("RUNNER_TEMP")
            .filter(|path| !path.is_empty())
            .ok_or("missing RUNNER_TEMP")?;
        let workspace = env::var_os("GITHUB_WORKSPACE")
            .filter(|path| !path.is_empty())
            .ok_or("missing GITHUB_WORKSPACE")?;
        stage(
            phase,
            attempt,
            batch,
            execution,
            (Path::new(&runner), Path::new(&workspace)),
            |command| {
                let diagnostics = io::stderr().as_fd().try_clone_to_owned()?;
                command.stdin(Stdio::null()).stdout(diagnostics).status()
            },
            thread::sleep,
        )
    }

    fn stage(
        phase: &str,
        publisher_attempt: u64,
        mut batch: u64,
        execution: (&Value, Option<&RawValue>),
        (runner, workspace): (&Path, &Path),
        mut run: impl FnMut(&mut Command) -> io::Result<ExitStatus>,
        mut sleep: impl FnMut(Duration),
    ) -> Result<(u64, u64)> {
        let (execution, original) = execution;
        let source = execution["layout"]["source"]
            .as_str()
            .ok_or("missing Report assignment source")?;
        let observation = execution["observation"]
            .as_array()
            .ok_or("missing Report assignment observation")?;
        let directory = runner.join("report-progress");
        let action = workspace.join("report-workflow-uploader/dist/upload/index.js");
        let plan = if let Some(original) = original {
            #[derive(serde::Serialize)]
            #[serde(untagged)]
            enum Field<'a> {
                Layout(&'a RawValue),
                Other(&'a Value),
            }
            let mut fields = std::collections::BTreeMap::new();
            for (name, value) in execution.as_object().ok_or("invalid Report assignment")? {
                fields.insert(
                    name,
                    if name == "layout" {
                        Field::Layout(original)
                    } else {
                        Field::Other(value)
                    },
                );
            }
            wire_json(&fields)?
        } else {
            wire_json(execution)?
        };
        let mut attempt = 1;
        loop {
            batch = next_batch(batch).ok_or("Report assignment batch overflow")?;
            let request = json!([phase, publisher_attempt, batch, source, observation]);
            let mut name = Vec::new();
            write_name(serde_json::to_vec(&request)?.as_slice(), &mut name)?;
            let name = std::str::from_utf8(&name)?;
            let name = name.strip_suffix('\n').unwrap_or(name);
            if name.is_empty() || name.contains('\n') || name.contains('\r') {
                return Err("invalid Report assignment name".into());
            }

            fs::create_dir_all(&directory)?;
            let mut staged = tempfile::NamedTempFile::new_in(&directory)?;
            writeln!(staged, "{plan}")?;
            staged.persist(directory.join("report-plan.json"))?;

            // An unsuccessful action can leave output behind. Each attempt gets
            // a new empty file outside the directory being uploaded.
            let output = tempfile::NamedTempFile::new_in(runner)?;
            let status = run(Command::new("node")
                .arg(&action)
                .env("GITHUB_OUTPUT", output.path())
                .env("INPUT_NAME", name)
                .env("INPUT_PATH", &directory)
                .env("INPUT_IF-NO-FILES-FOUND", "error")
                .env("INPUT_RETENTION-DAYS", "1")
                .env("INPUT_COMPRESSION-LEVEL", "3")
                .env("INPUT_OVERWRITE", "false")
                .env("INPUT_INCLUDE-HIDDEN-FILES", "false"))?;
            match upload_action(status.success(), attempt) {
                UploadAction::ReadOutput => {
                    let data = fs::read_to_string(output.path())?;
                    let id = artifact_output(&data)
                        .ok_or("upload action returned no valid Report work artifact ID")?;
                    return Ok((batch, id));
                }
                UploadAction::Retry(next, seconds) => {
                    eprintln!("Report assignment upload for {name} failed ({status}). Retrying in {seconds}s.");
                    attempt = next;
                    sleep(Duration::from_secs(seconds));
                }
                UploadAction::Reject => {
                    return Err(
                        format!("Report assignment upload for {name} failed ({status})").into(),
                    );
                }
            }
        }
    }

    // Consume complete records so an artifact-id in another output's value
    // cannot confirm an upload. The pinned action uses multiline records.
    fn artifact_output(data: &str) -> Option<u64> {
        let mut lines = data.lines();
        let mut id = None;
        while let Some(line) = lines.next() {
            if line.is_empty() {
                continue;
            }
            if let Some((name, delimiter)) = line
                .split_once("<<")
                .filter(|(name, _)| !name.contains('='))
            {
                if name.is_empty() || delimiter.is_empty() {
                    return None;
                }
                if name == "artifact-id" {
                    if id.is_some() {
                        return None;
                    }
                    id = Some(delimited_id(
                        delimiter.as_bytes(),
                        lines.next()?.as_bytes(),
                        lines.next()?.as_bytes(),
                    )?);
                } else {
                    while lines.next()? != delimiter {}
                }
            } else {
                let (name, _) = line.split_once('=')?;
                if name.is_empty() || name == "artifact-id" {
                    return None;
                }
            }
        }
        id
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use std::{ffi::OsStr, os::unix::process::ExitStatusExt};

        const SOURCE: &str = "0123456789abcdef0123456789abcdef01234567";

        fn execution() -> Value {
            json!({
                "parent": {"run": 42, "attempt": 1},
                "layout": {"source": SOURCE},
                "observation": [7, 4, 11, 3],
                "lanes": [{"modules": ["D5.A"], "owners": ["é🌊"]}],
            })
        }

        fn output_path(command: &Command) -> &Path {
            command
                .get_envs()
                .find_map(|(key, value)| (key == "GITHUB_OUTPUT").then_some(value))
                .flatten()
                .map(Path::new)
                .unwrap()
        }

        #[test]
        fn retries_with_fresh_batches_and_reads_only_the_successful_output() {
            let runner = tempfile::tempdir().unwrap();
            let workspace = Path::new("/workspace");
            let directory = runner.path().join("report-progress");
            let mut calls = 0;
            let mut waits = Vec::new();
            let result = stage(
                "current", 2, 4, (&execution(), None), (runner.path(), workspace),
                |cmd| {
                    calls += 1;
                    let batch = 4 + calls;
                    let name = format!(
                        "report-work-current-2-{batch}-source-{SOURCE}-ready-7-cached-4-modules-11-shards-3"
                    );
                    assert_eq!(cmd.get_program(), "node");
                    assert!(cmd.get_args().eq([OsStr::new(
                        "/workspace/report-workflow-uploader/dist/upload/index.js"
                    )]));
                    let env: std::collections::BTreeMap<_, _> = cmd.get_envs().collect();
                    for (key, value) in [
                        ("INPUT_NAME", name.as_ref()),
                        ("INPUT_PATH", directory.as_os_str()),
                        ("INPUT_IF-NO-FILES-FOUND", OsStr::new("error")),
                        ("INPUT_RETENTION-DAYS", OsStr::new("1")),
                        ("INPUT_COMPRESSION-LEVEL", OsStr::new("3")),
                        ("INPUT_OVERWRITE", OsStr::new("false")),
                        ("INPUT_INCLUDE-HIDDEN-FILES", OsStr::new("false")),
                    ] {
                        assert_eq!(env.get(OsStr::new(key)), Some(&Some(value)));
                    }
                    let plan = fs::read_to_string(directory.join("report-plan.json"))?;
                    assert_eq!(plan, format!(concat!(
                        r#"{{"lanes":[{{"modules":["D5.A"],"owners":["\u00e9\ud83c\udf0a"]}}],"layout":{{"source":"{}"}},"observation":[7,4,11,3],"parent":{{"attempt":1,"run":42}}}}"#,
                        "\n",
                    ), SOURCE));
                    let output = output_path(cmd);
                    assert_eq!(output.parent(), Some(runner.path()));
                    assert!(fs::read(output)?.is_empty());
                    let (id, exit) = if calls == 3 { (123, 0) } else { (999, 1) };
                    fs::write(output, format!("artifact-id<<ghadelimiter_mock\n{id}\nghadelimiter_mock\n"))?;
                    Ok(ExitStatus::from_raw(exit << 8))
                },
                |wait| waits.push(wait.as_secs()),
            ).unwrap();
            assert_eq!(result, (7, 123));
            assert_eq!(calls, 3);
            assert_eq!(waits, [10, 20]);
        }

        #[test]
        fn stops_on_start_failure_unconfirmed_success_or_exhaustion() {
            for (exit, calls, waits) in [
                (None, 1, &[][..]),
                (Some(0), 1, &[][..]),
                (Some(1), 3, &[10, 20][..]),
            ] {
                let runner = tempfile::tempdir().unwrap();
                let mut actual_calls = 0;
                let mut actual_waits = Vec::new();
                let result = stage(
                    "backlog",
                    1,
                    0,
                    (&execution(), None),
                    (runner.path(), Path::new("/workspace")),
                    |cmd| {
                        actual_calls += 1;
                        fs::write(output_path(cmd), "artifact-id<<d\n0\nd\n")?;
                        exit.map(|code| ExitStatus::from_raw(code << 8))
                            .ok_or_else(|| io::Error::other("node could not start"))
                    },
                    |wait| actual_waits.push(wait.as_secs()),
                );
                assert!(result.is_err());
                assert_eq!(actual_calls, calls);
                assert_eq!(actual_waits, waits);
            }
        }

        #[test]
        fn invalid_assignment_does_not_write_or_invoke_the_action() {
            let mut invalid_source = execution();
            invalid_source["layout"]["source"] = json!(SOURCE.to_uppercase());
            let mut invalid_counts = execution();
            invalid_counts["observation"] = json!([7, 4, 11, -1]);
            let mut missing_counts = execution();
            missing_counts["observation"] = Value::Null;
            for (phase, attempt, batch, plan) in [
                ("current", 1, u64::MAX, execution()),
                ("other", 1, 0, execution()),
                ("current", 0, 0, execution()),
                ("current", 1, 0, invalid_source),
                ("current", 1, 0, invalid_counts),
                ("current", 1, 0, missing_counts),
            ] {
                let runner = tempfile::tempdir().unwrap();
                let result = stage(
                    phase,
                    attempt,
                    batch,
                    (&plan, None),
                    (runner.path(), Path::new("/workspace")),
                    |_| panic!("invalid assignment reached the uploader"),
                    |_| panic!("invalid assignment reached retry"),
                );
                assert!(result.is_err());
                assert!(!runner.path().join("report-progress").exists());
            }
        }

        #[test]
        fn artifact_id_requires_a_complete_unambiguous_multiline_record() {
            assert_eq!(
                artifact_output(concat!(
                    "other<<outer\r\nartifact-id<<d\r\n456\r\nd\r\nouter\r\n",
                    "artifact-id<<d\r\n18446744073709551615\r\nd\r\nartifact-url=x\r\n",
                )),
                Some(u64::MAX)
            );
            for invalid in [
                "",
                "artifact-id=1\n",
                "artifact-id<<\n1\n\n",
                "artifact-id<<d\n1\n",
                "artifact-id<<d\n1\nwrong\n",
                "artifact-id<<d\n1\n2\nd\n",
                "artifact-id<<d\n0\nd\n",
                "artifact-id<<d\n01\nd\n",
                "artifact-id<<d\n+1\nd\n",
                "artifact-id<<d\n 1\nd\n",
                "artifact-id<<d\n١\nd\n",
                "artifact-id<<1\n1\n1\n",
                "artifact-id<<d\n18446744073709551616\nd\n",
                "other<<o\nartifact-id<<d\n1\nd\no\n",
                "artifact-id<<d\n1\nd\nartifact-id<<e\n2\ne\n",
            ] {
                assert_eq!(artifact_output(invalid), None, "{invalid:?}");
            }
        }
    }
}
