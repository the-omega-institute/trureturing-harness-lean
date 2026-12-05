//! Cold verification checkpoint admission. The packaged Lake observer supplies
//! the historical layout, archive codec, and locked filesystem operations.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verifier::external)]
fn observer() -> &'static str {
    include_str!("checkpoint.py")
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures allowed == (
    protected && integration && scenario && writes && (push || dispatch)
)))]
pub fn authorize(
    protected: bool,
    integration: bool,
    scenario: bool,
    writes: bool,
    push: bool,
    dispatch: bool,
) -> bool {
    protected && integration && scenario && writes && (push || dispatch)
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures allowed == (
    positive && owner && binding && nonempty && ((same_run && earlier) || (!same_run && dispatch))
)))]
pub fn predecessor(
    positive: bool,
    owner: bool,
    binding: bool,
    nonempty: bool,
    same_run: bool,
    earlier: bool,
    dispatch: bool,
) -> bool {
    positive && owner && binding && nonempty && ((same_run && earlier) || (!same_run && dispatch))
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures allowed == (
    authorized && index_matches && requested == verified && (restoring || requested > 0)
)))]
pub fn commit(
    authorized: bool,
    index_matches: bool,
    requested: usize,
    verified: usize,
    restoring: bool,
) -> bool {
    authorized && index_matches && requested == verified && (restoring || requested > 0)
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::{authorize, commit, observer, predecessor};
    use serde_json::{Value, json};
    use std::collections::{BTreeMap, BTreeSet};
    use std::ffi::OsString;
    use std::io::{BufRead, BufReader, Write};
    use std::process::{Command, ExitCode, Stdio};
    use std::{env, fs::OpenOptions};

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    fn env(name: &str) -> String {
        env::var(name).unwrap_or_default()
    }

    fn branch_suffix(value: &str, prefix: &str) -> bool {
        value.strip_prefix(prefix).is_some_and(|suffix| {
            !suffix.is_empty()
                && suffix
                    .bytes()
                    .all(|c| c.is_ascii_alphanumeric() || b"._/-".contains(&c))
        })
    }

    fn hex(value: &str, len: usize) -> bool {
        value.len() == len
            && value
                .bytes()
                .all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))
    }

    fn decimal(value: &str) -> bool {
        !value.starts_with('0') && !value.is_empty() && value.bytes().all(|c| c.is_ascii_digit())
    }

    fn earlier(previous: &str, current: &str) -> bool {
        let current = current.trim_start_matches('0');
        previous.len() < current.len() || (previous.len() == current.len() && previous < current)
    }

    fn manual() -> bool {
        let reference = env("STRATALINT_CACHE_SOURCE_REF");
        let source = env("STRATALINT_CACHE_SOURCE_COMMIT");
        env("GITHUB_EVENT_NAME") == "workflow_dispatch"
            && env("STRATALINT_CACHE_SOURCE_VALIDATED") == "true"
            && (reference == "refs/heads/dev"
                || branch_suffix(&reference, "refs/heads/integration-"))
            && reference == env("GITHUB_REF")
            && hex(&source, 40)
            && source != "0".repeat(40)
            && source == env("STRATALINT_CACHE_CHECKED_OUT_SHA")
    }

    fn receive(reader: &mut impl BufRead) -> Result<Value> {
        loop {
            let mut line = String::new();
            if reader.read_line(&mut line)? == 0 {
                return Err("checkpoint observer closed".into());
            }
            let value: Value = serde_json::from_str(&line)?;
            if let Some(log) = value.get("log").and_then(Value::as_str) {
                print!("{log}");
                std::io::stdout().flush()?;
            } else {
                return Ok(value);
            }
        }
    }

    fn send(writer: &mut impl Write, value: &Value) -> Result<()> {
        serde_json::to_writer(&mut *writer, value)?;
        writeln!(writer)?;
        writer.flush()?;
        Ok(())
    }

    fn entries(record: &Value, restoring: bool) -> Result<BTreeMap<String, String>> {
        let mut selected: BTreeMap<String, String> =
            serde_json::from_value(record["entries"].clone())?;
        if selected.values().any(|value| !hex(value, 64)) {
            return Err("invalid checkpoint digest".into());
        }
        if restoring {
            selected.remove("report");
        }
        Ok(selected)
    }

    fn matches(record: &Value, binding: &Value, owner: &Value) -> bool {
        record["state"] == "resume" && &record["binding"] == binding && &record["owner"] == owner
    }

    fn sequence(
        reader: &mut impl BufRead,
        writer: &mut impl Write,
        restoring: bool,
    ) -> Result<usize> {
        let reference = env("GITHUB_REF");
        let scenario = env("STRATALINT_SHARD_VERIFICATION");
        let manual = manual();
        let dispatch = manual
            && env("GITHUB_WORKFLOW_REF")
                == format!(
                    "{}/.github/workflows/ci-publication-verify.yml@{}",
                    env("GITHUB_REPOSITORY"),
                    reference
                );
        let allowed = authorize(
            env("GITHUB_REF_PROTECTED") == "true",
            reference
                .strip_prefix("refs/heads/integration-ci-")
                .and_then(|s| s.strip_suffix("-tests"))
                .is_some_and(|s| {
                    !s.is_empty()
                        && s.bytes()
                            .all(|c| c.is_ascii_alphanumeric() || b"._/-".contains(&c))
                }),
            matches!(scenario.as_str(), "release-none" | "release-partial"),
            env("STRATALINT_CACHE_WRITES") == "true",
            env("GITHUB_EVENT_NAME") == "push",
            dispatch,
        );
        if !allowed {
            return Err(
                "checkpoint artifacts require a protected cold Release verification run".into(),
            );
        }
        let request = receive(reader)?;
        let identity = &request["binding"];
        let owner = &request["owner"];
        let run = env("GITHUB_RUN_ID");
        let attempt = env("GITHUB_RUN_ATTEMPT");
        if identity["verification"] != json!({"scenario": scenario, "run": run})
            || owner["run"] != run
            || owner["attempt"] != attempt
            || owner["ref"] != reference
            || owner["commit"] != identity["source_commit"]
        {
            return Err("checkpoint source observation mismatch".into());
        }
        let prior = &request["previous"];
        if !prior.is_null() {
            let previous_run = request["previous_run"]
                .as_str()
                .ok_or("missing previous run")?;
            let previous_attempt = request["previous_attempt"]
                .as_str()
                .ok_or("missing previous attempt")?;
            let mut prior_binding = identity.clone();
            prior_binding["verification"]["run"] = json!(previous_run);
            let mut prior_owner = owner.clone();
            prior_owner["run"] = json!(previous_run);
            prior_owner["attempt"] = json!(previous_attempt);
            if !predecessor(
                decimal(previous_run) && decimal(previous_attempt),
                prior["owner"] == prior_owner,
                prior["state"] == "resume" && prior["binding"] == prior_binding,
                !entries(prior, false)?.is_empty(),
                previous_run == run,
                earlier(previous_attempt, &attempt),
                manual,
            ) {
                return Err("cold Release checkpoint has a different run or attempt".into());
            }
        } else if restoring || request["has_previous"] == true {
            return Err("cold Release checkpoint has a different run or attempt".into());
        }
        let selection = if restoring {
            entries(prior, true)?
        } else {
            BTreeMap::new()
        };
        send(writer, &json!({"command": "stage", "entries": selection}))?;
        let staged = receive(reader)?;
        let record = if restoring { prior } else { &staged["record"] };
        let expected = entries(record, restoring)?;
        let verified: BTreeMap<String, String> =
            serde_json::from_value(staged["verified"].clone())?;
        // Count only exact expected keys with authenticated compressed bytes.
        let count = expected
            .iter()
            .filter(|(key, digest)| verified.get(*key) == Some(*digest))
            .count();
        let matching = if restoring {
            expected == selection
        } else {
            matches(record, identity, owner)
        };
        if !commit(
            allowed,
            matching && verified.len() == expected.len(),
            expected.len(),
            count,
            restoring,
        ) {
            return Err(if restoring {
                "cold Release checkpoint artifact is missing verified shard material"
            } else {
                "cold Release checkpoint contains no verified shard material"
            }
            .into());
        }
        send(writer, &json!({"command": "commit"}))?;
        let done = receive(reader)?;
        if done["committed"] != true {
            return Err("checkpoint commit failed".into());
        }
        Ok(expected.values().collect::<BTreeSet<_>>().len())
    }

    pub fn run(args: &[OsString]) -> ExitCode {
        let result = (|| -> Result<usize> {
            let restoring = args.first().is_some_and(|arg| arg == "checkpoint-restore");
            let binary = env::current_exe()?;
            let mut child = Command::new("python3")
                .args(["-I", "-B", "-c", observer()])
                .arg(binary)
                .args(args)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .spawn()?;
            let mut reader = BufReader::new(child.stdout.take().unwrap());
            let mut writer = child.stdin.take().unwrap();
            let result = sequence(&mut reader, &mut writer, restoring);
            // Closing the command stream tells the observer to unwind its locks
            // and private extraction stage following any rejected observation.
            drop(writer);
            drop(reader);
            let status = child.wait()?;
            let count = result?;
            if !status.success() {
                return Err("checkpoint observer failed".into());
            }
            let output = format!("available={count}\n");
            if let Some(path) = env::var_os("GITHUB_OUTPUT").filter(|path| !path.is_empty()) {
                OpenOptions::new()
                    .create(true)
                    .append(true)
                    .open(path)?
                    .write_all(output.as_bytes())?;
            }
            print!("{output}");
            Ok(count)
        })();
        match result {
            Ok(_) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("{error}");
                ExitCode::FAILURE
            }
        }
    }
}
