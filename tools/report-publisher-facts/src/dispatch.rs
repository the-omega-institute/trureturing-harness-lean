//! Admit the protected dispatch before source checkout and again before the worker runs.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> (repository && branch && protected && dispatch && actor && trigger && workflow),
))]
fn trusted(
    repository: bool,
    branch: bool,
    protected: bool,
    dispatch: bool,
    actor: bool,
    trigger: bool,
    workflow: bool,
) -> bool {
    repository && branch && protected && dispatch && actor && trigger && workflow
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> (run > 0 && attempt > 0 && phase && batch > 0 && lane < 64),
))]
fn assignment_id(run: u64, attempt: u64, phase: bool, batch: u64, lane: u64) -> bool {
    run > 0 && attempt > 0 && phase && batch > 0 && lane < 64
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::run;

#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::{archives::worker_owner, assignment, dispatch_read::get, policy::report_hex};
    use serde_json::{json, Value};
    use std::{env, error::Error, fs::OpenOptions, io::Write};
    use time::{format_description::well_known::Rfc3339, OffsetDateTime};

    type Result<T> = std::result::Result<T, Box<dyn Error>>;

    fn number(key: &str) -> Result<u64> {
        let raw = env::var(key)?;
        let n = raw.parse::<u64>()?;
        if raw != n.to_string() {
            return Err("invalid report worker identity".into());
        }
        Ok(n)
    }

    fn timestamp_us(value: &Value) -> Result<i64> {
        let text = value.as_str().ok_or("missing report timestamp")?;
        let time = OffsetDateTime::parse(text, &Rfc3339)?;
        Ok(time.unix_timestamp_nanos().div_euclid(1_000).try_into()?)
    }

    fn jobs(pages: &Value) -> Result<Value> {
        let mut rows = Vec::new();
        for page in pages.as_array().ok_or("missing report job pages")? {
            for job in page["jobs"].as_array().ok_or("missing report jobs")? {
                let start = match &job["started_at"] {
                    Value::Null => None,
                    v => Some(timestamp_us(v)?),
                };
                rows.push(json!([
                    job["name"],
                    job["run_id"],
                    job["run_attempt"],
                    job["status"],
                    start
                ]));
            }
        }
        Ok(Value::Array(rows))
    }

    pub(crate) fn run() -> Result<()> {
        const BOT: &str = "github-actions[bot]";
        const REPO: &str = "the-omega-institute/trureturing";
        let expected =
            format!("{REPO}/.github/workflows/report-release-publish.yml@refs/heads/dev");
        let matches = |key: &str, value: &str| env::var(key).as_deref() == Ok(value);
        if !super::trusted(
            matches("GITHUB_REPOSITORY", REPO),
            matches("GITHUB_REF", "refs/heads/dev"),
            matches("GITHUB_REF_PROTECTED", "true"),
            matches("GITHUB_EVENT_NAME", "workflow_dispatch"),
            matches("GITHUB_ACTOR", BOT),
            matches("GITHUB_TRIGGERING_ACTOR", BOT),
            matches("GITHUB_WORKFLOW_REF", &expected),
        ) {
            return Err("expected a protected report worker dispatch".into());
        }
        let run = number("OWNER_RUN")?;
        let attempt = number("OWNER_ATTEMPT")?;
        let phase = env::var("PHASE")?;
        let batch = number("BATCH")?;
        if !super::assignment_id(
            run,
            attempt,
            matches!(phase.as_str(), "current" | "backlog"),
            batch,
            number("LANE")?,
        ) {
            return Err("invalid report worker identity".into());
        }

        // Each read requires the preceding admission. A partial result never selects a revision.
        let source = env::var("SOURCE").ok();
        let parent = get(&format!("actions/runs/{run}"), false)?;
        let mut request = json!([run, attempt, phase, batch, source, parent, null, null]);
        if worker_owner(request.clone())? != "parent" {
            return Err("invalid report publisher".into());
        }
        let artifact = env::var("ARTIFACT")?.trim().parse::<u64>()?;
        if artifact == 0 {
            return Err("expected a positive artifact ID".into());
        }
        let item = get(&format!("actions/artifacts/{artifact}"), false)?;
        let (prefix, annotation) = assignment::split(
            item["name"]
                .as_str()
                .ok_or("missing report assignment name")?,
        );
        let owner = &item["workflow_run"];
        request[6] = json!([
            prefix,
            annotation,
            item["expired"],
            owner["id"],
            owner["head_sha"],
            item["digest"],
            timestamp_us(&item["created_at"])?
        ]);
        if worker_owner(request.clone())? != "artifact" {
            return Err("invalid report assignment".into());
        }
        let path = format!("actions/runs/{run}/attempts/{attempt}/jobs?per_page=100");
        request[7] = jobs(&get(&path, true)?)?;
        let revision = worker_owner(request)?;
        let sha = revision
            .as_str()
            .filter(|s| report_hex(s.as_bytes(), 40))
            .ok_or("invalid report helper revision")?;
        let mut output = OpenOptions::new()
            .append(true)
            .create(true)
            .open(env::var_os("GITHUB_OUTPUT").ok_or("missing GITHUB_OUTPUT")?)?;
        output.write_all(format!("workflow_sha={sha}\n").as_bytes())?;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn dispatch_requires_every_protected_binding() {
        for i in 0..=7 {
            let mut fields = [true; 7];
            if let Some(item) = fields.get_mut(i) {
                *item = false;
            }
            let [a, b, c, d, e, f, g] = fields;
            assert_eq!(super::trusted(a, b, c, d, e, f, g), i == 7);
        }
    }

    #[test]
    fn owner_and_batch_start_at_one_and_lanes_start_at_zero() {
        use super::assignment_id;
        assert!(assignment_id(1, 1, true, 1, 0));
        assert!(assignment_id(1, 1, true, 1, 63));
        assert!(!assignment_id(1, 1, true, 1, 64));
        assert!(!assignment_id(0, 1, true, 1, 0));
        assert!(!assignment_id(1, 0, true, 1, 0));
        assert!(!assignment_id(1, 1, true, 0, 0));
        assert!(!assignment_id(1, 1, false, 1, 0));
    }
}
