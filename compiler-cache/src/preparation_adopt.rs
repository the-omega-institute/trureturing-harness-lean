//! Verify the binding between a preparation, its original workflow and its consumer.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result ==
    (same_run && same_attempt && dispatched && same_workflow && same_sha && same_branch)))]
fn producer_matches(
    same_run: bool,
    same_attempt: bool,
    dispatched: bool,
    same_workflow: bool,
    same_sha: bool,
    same_branch: bool,
) -> bool {
    same_run && same_attempt && dispatched && same_workflow && same_sha && same_branch
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result ==
    (same_id && same_name && live && same_run && same_sha)))]
fn artifact_matches(
    same_id: bool,
    same_name: bool,
    live: bool,
    same_run: bool,
    same_sha: bool,
) -> bool {
    same_id && same_name && live && same_run && same_sha
}

#[cfg_attr(verus_keep_ghost, verifier::external)]
fn transport() -> &'static str {
    include_str!("preparation_adopt.py")
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::{artifact_matches, producer_matches, transport};
    use crate::pr_preparation::{
        PrState, pr_state,
        runtime::{check_source, same_id},
        source_attempt,
    };
    use crate::publication_policy::commit_id;
    use serde_json::{Value, json};
    use std::env;
    use std::error::Error;
    use std::ffi::OsString;
    use std::io::{BufRead, BufReader, Write};
    use std::process::{Command, Stdio};

    type Outcome<T> = Result<T, Box<dyn Error>>;
    const WORKFLOW: &str = ".github/workflows/lean-cache-publish.yml";

    fn require(condition: bool, message: &'static str) -> Outcome<()> {
        if condition {
            Ok(())
        } else {
            Err(message.into())
        }
    }

    fn text<'a>(value: &'a Value, key: &str) -> &'a str {
        value[key].as_str().unwrap_or("")
    }

    fn positive_id(value: &str) -> bool {
        matches!(value.as_bytes().first(), Some(b'1'..=b'9'))
            && value.bytes().all(|x| x.is_ascii_digit())
    }

    fn platform_part(value: &str) -> bool {
        !value.is_empty()
            && value
                .bytes()
                .all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == b'_')
    }

    fn native_identity(value: &Value) -> bool {
        let Some((rev, platform)) = text(value, "partition").split_once('/') else {
            return false;
        };
        let Some((os, arch)) = platform.split_once('-') else {
            return false;
        };
        let Some(key) = text(value, "elan_key").strip_prefix("elan-pinned-") else {
            return false;
        };
        let parts: Vec<_> = key.split('-').collect();
        matches!(parts.as_slice(),[o,a,hash] if platform_part(o) && platform_part(a) && hash.len()==64
            && hash.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)))
            && commit_id(rev.as_bytes())
            && platform_part(os)
            && platform_part(arch)
    }

    fn identity(value: &Value, context: &Value) -> Outcome<()> {
        let keys = ["source", "runtime", "partition", "elan_key"];
        require(
            value
                .as_object()
                .is_some_and(|v| v.len() == 4 && keys.iter().all(|k| v.contains_key(*k))),
            "invalid preparation identity fields",
        )?;
        let source = &value["source"];
        check_source(source)?;
        require(
            ["repository", "pr", "head", "target_ref"]
                .iter()
                .all(|k| source[*k] == context[*k]),
            "preparation PR/head/target mismatch",
        )?;
        require(
            native_identity(value),
            "invalid preparation native identity",
        )?;
        let rt = &value["runtime"];
        let keys = [
            "ref",
            "sha",
            "workflow_ref",
            "workflow_sha",
            "run",
            "attempt",
        ];
        let workflow = format!(
            "{}/{}@{}",
            text(source, "repository"),
            WORKFLOW,
            text(source, "target_ref")
        );
        require(
            rt.as_object()
                .is_some_and(|v| v.len() == 6 && keys.iter().all(|k| v.contains_key(*k)))
                && rt["ref"] == source["target_ref"]
                && rt["sha"] == rt["workflow_sha"]
                && commit_id(text(rt, "sha").as_bytes())
                && positive_id(text(rt, "run"))
                && positive_id(text(rt, "attempt"))
                && rt["workflow_ref"] == workflow,
            "invalid producer runtime identity",
        )
    }

    fn admit(facts: &Value) -> Outcome<&'static str> {
        let source = &facts["source"];
        let rt = &facts["runtime"];
        let branch = text(source, "target_ref")
            .strip_prefix("refs/heads/")
            .unwrap_or("");
        match text(facts, "operation") {
            "identity" => identity(&facts["value"], &facts["context"])?,
            "producer" => {
                let run = &facts["producer"];
                require(
                    producer_matches(
                        same_id(&run["id"], text(rt, "run")),
                        same_id(&run["run_attempt"], text(rt, "attempt")),
                        run["event"] == "workflow_dispatch",
                        run["path"] == WORKFLOW,
                        run["head_sha"] == rt["sha"],
                        run["head_branch"] == branch,
                    ),
                    "preparation producer attempt identity differs",
                )?;
            }
            "artifact" => {
                let detail = &facts["detail"];
                let namespace = if facts["sharded"] == true {
                    "lean-pr-preparation-shards-v1"
                } else {
                    "lean-pr-preparation"
                };
                let name = format!(
                    "{namespace}-{}-{}",
                    text(source, "pr"),
                    text(source, "head")
                );
                require(
                    artifact_matches(
                        detail["id"].is_u64() && detail["id"] == facts["artifact"]["id"],
                        detail["name"] == name,
                        detail["expired"] == false,
                        same_id(&detail["workflow_run"]["id"], text(rt, "run")),
                        detail["workflow_run"]["head_sha"] == rt["sha"],
                    ),
                    "artifact is expired or does not bind the producer run",
                )?;
                if facts["producer"]["status"] != "completed"
                    || facts["producer"]["conclusion"] != "success"
                {
                    return Ok("not-ready");
                }
            }
            "pr" => {
                let pr = &facts["pr"];
                require(
                    source["repository"] == env::var("GITHUB_REPOSITORY")?,
                    "foreign source repository",
                )?;
                require(
                    pr["number"].is_u64() && same_id(&pr["number"], text(source, "pr")),
                    "source PR identity differs",
                )?;
                let state = pr_state(
                    pr["state"] == "open",
                    pr["merged"] == true,
                    facts["merged"] == true,
                    true,
                    pr["head"]["sha"] == source["head"],
                    pr["base"]["ref"] == branch,
                    pr["base"]["repo"]["full_name"] == source["repository"],
                );
                require(
                    matches!(state, PrState::Eligible),
                    "PR head or target changed, or PR is no longer open",
                )?;
            }
            "source-attempt" => {
                let src = &facts["attempt"];
                require(
                    source_attempt(
                        same_id(&src["id"], text(source, "source_run")),
                        same_id(&src["run_attempt"], text(source, "source_attempt")),
                        src["event"] == "pull_request",
                        src["head_sha"] == source["head"],
                        src["path"] == WORKFLOW,
                    ),
                    "source run does not bind the PR head and workflow",
                )?;
            }
            _ => return Err("unknown preparation observation".into()),
        }
        Ok("accepted")
    }

    pub fn run(args: &[OsString]) -> Outcome<bool> {
        let mut child = Command::new("python3")
            .args(["-I", "-B", "-c", transport()])
            .arg(env::current_exe()?)
            .args(args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let mut input = child.stdin.take().unwrap();
        let output = child.stdout.take().unwrap();
        let exchange = (|| -> Outcome<()> {
            for line in BufReader::new(output).lines() {
                let frame: Value = serde_json::from_str(&line?)?;
                if let Some(log) = frame["log"].as_str() {
                    print!("{log}");
                    std::io::stdout().flush()?;
                    continue;
                }
                let facts = frame
                    .get("observation")
                    .ok_or("invalid preparation observation")?;
                let reply = match admit(facts) {
                    Ok(status) => json!({"status":status}),
                    Err(error) => json!({"error":error.to_string()}),
                };
                crate::observer_io::send(&mut input, &reply)?;
            }
            Ok(())
        })();
        drop(input);
        let completed = child.wait()?;
        exchange?;
        Ok(completed.success())
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::{artifact_matches, producer_matches};

    #[test]
    fn an_artifact_and_its_producer_must_match_each_observation() {
        for index in 0..=6 {
            let [run, attempt, event, workflow, sha, branch] = std::array::from_fn(|i| i != index);
            assert_eq!(
                producer_matches(run, attempt, event, workflow, sha, branch),
                index == 6
            );
        }
        for index in 0..=5 {
            let [id, name, live, run, sha] = std::array::from_fn(|i| i != index);
            assert_eq!(artifact_matches(id, name, live, run, sha), index == 5);
        }
    }
}
