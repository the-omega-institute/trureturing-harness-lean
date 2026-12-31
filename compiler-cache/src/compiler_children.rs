//! Dispatch compiler children and read their run, job, and artifact observations.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (repository && parent > 0 && attempt > 0)
))]
fn valid_parent(repository: bool, parent: u64, attempt: u64) -> bool {
    repository && parent > 0 && attempt > 0
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (id > 0)))]
fn valid_id(id: u64) -> bool {
    id > 0
}

enum Submission {
    Identified(u64),
    Observe,
    Invalid,
}

#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    (action is Observe) == (reply is None),
    (action is Invalid) == (reply == Some(0u64)),
    (action is Identified) == (reply is Some && reply->Some_0 > 0),
    match action {
        Submission::Identified(id) => reply == Some(id),
        _ => true,
    },
))]
fn submission(reply: Option<u64>) -> Submission {
    match reply {
        Some(id) if valid_id(id) => Submission::Identified(id),
        Some(_) => Submission::Invalid,
        None => Submission::Observe,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(delay => ensures
    elapsed >= 1_000_000_000 ==> delay == 0,
    elapsed < 1_000_000_000 ==> delay as int + elapsed as int == 1_000_000_000
))]
fn dispatch_delay(elapsed: u128) -> u64 {
    if elapsed < 1_000_000_000 {
        (1_000_000_000 - elapsed) as u64
    } else {
        0
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(delay => ensures
    delay.is_some() == (poll < 4),
    poll == 0 ==> delay == Some(0u64),
    poll == 1 ==> delay == Some(2u64),
    poll == 2 ==> delay == Some(4u64),
    poll == 3 ==> delay == Some(8u64),
))]
fn artifact_delay(poll: u64) -> Option<u64> {
    match poll {
        0 => Some(0),
        1 => Some(2),
        2 => Some(4),
        3 => Some(8),
        _ => None,
    }
}

// Unescaped query bytes are ASCII letters, digits and - _ . ~.
#[cfg_attr(verus_keep_ghost, verus_spec(literal => ensures
    literal == (65u8 <= byte && byte <= 90u8
        || 97u8 <= byte && byte <= 122u8
        || 48u8 <= byte && byte <= 57u8
        || byte == 45u8 || byte == 95u8 || byte == 46u8 || byte == 126u8)
))]
fn query_literal(byte: u8) -> bool {
    (65u8 <= byte && byte <= 90u8)
        || (97u8 <= byte && byte <= 122u8)
        || (48u8 <= byte && byte <= 57u8)
        || byte == 45u8
        || byte == 95u8
        || byte == 46u8
        || byte == 126u8
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::{
        compiler_jobs::runtime::{self as jobs_policy, Dispatch, PollStep, Resolution},
        compiler_transport::runtime::Api,
    };
    use serde_json::Value;
    use std::{
        collections::BTreeSet,
        fmt::Write,
        thread,
        time::{Duration, Instant},
    };
    use time::{OffsetDateTime, format_description::well_known::Rfc3339};

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    const WORKFLOW: &str = "actions/workflows/ci-lean-generation-compile.yml";

    pub(crate) fn since() -> Result<String> {
        let time = OffsetDateTime::now_utc()
            .checked_sub(time::Duration::seconds(60))
            .ok_or("compiler observation time is out of range")?;
        Ok(time.replace_nanosecond(0)?.format(&Rfc3339)?)
    }

    pub(crate) struct Children {
        api: Api,
        repo: String,
        parent: u64,
        attempt: u64,
        workflow_id: u64,
        last_dispatch: Option<Instant>,
    }

    impl Children {
        pub(crate) fn new(repo: &str, parent: u64, attempt: u64) -> Result<Self> {
            if !valid_parent(!repo.is_empty(), parent, attempt) {
                return Err("invalid compiler parent run identity".into());
            }
            let mut api = Api::new(repo);
            let workflow_id = api.json(WORKFLOW)?["id"].as_u64().unwrap_or(0);
            if !valid_id(workflow_id) {
                return Err("missing compiler workflow id".into());
            }
            Ok(Self {
                api,
                repo: repo.to_owned(),
                parent,
                attempt,
                workflow_id,
                last_dispatch: None,
            })
        }

        fn title(&self, batch: usize, phase: &str) -> String {
            format!(
                "Compiler release {}/{}/{batch} {phase}",
                self.parent, self.attempt
            )
        }

        fn dispatch(&self, first: usize, phase: &str) -> Dispatch {
            Dispatch {
                workflow_id: self.workflow_id,
                repo: self.repo.clone(),
                title: self.title(first, phase),
            }
        }

        pub(crate) fn runs(&mut self, since: &str, all_pages: bool) -> Result<Vec<Value>> {
            let mut endpoint =
                format!("{WORKFLOW}/runs?event=workflow_dispatch&branch=dev&per_page=100");
            if !since.is_empty() {
                endpoint.push_str("&created=%3E%3D");
                for byte in since.bytes() {
                    if query_literal(byte) {
                        endpoint.push(char::from(byte));
                    } else if byte == b' ' {
                        endpoint.push('+');
                    } else {
                        write!(endpoint, "%{byte:02X}")?;
                    }
                }
            }
            if !all_pages {
                return rows(self.api.conditional(&endpoint)?, "workflow_runs");
            }
            let Value::Array(pages) = self.api.pages(&endpoint)? else {
                return Err("expected paginated compiler workflow runs".into());
            };
            let mut runs = Vec::new();
            for page in pages {
                runs.extend(rows(page, "workflow_runs")?);
            }
            Ok(runs)
        }

        pub(crate) fn submit(&mut self, payload: &Value, first: usize, phase: &str) -> Result<u64> {
            if let Some(last) = self.last_dispatch {
                let delay = dispatch_delay(last.elapsed().as_nanos());
                if delay > 0 {
                    thread::sleep(Duration::from_nanos(delay));
                }
            }
            let started = since()?;
            let dispatch = self.dispatch(first, phase);
            self.last_dispatch = Some(Instant::now());
            let reply = self.api.submit(&format!("{WORKFLOW}/dispatches"), payload);
            resolve_submission(
                &dispatch,
                reply,
                || self.runs(&started, true),
                thread::sleep,
            )
        }

        pub(crate) fn results(
            &mut self,
            id: u64,
            first: usize,
            phase: &str,
            batches: &BTreeSet<usize>,
            row: Option<&Value>,
            matrix: bool,
        ) -> Result<Vec<(usize, String)>> {
            let dispatch = self.dispatch(first, if matrix { "matrix" } else { phase });
            let batches = batches
                .iter()
                .copied()
                .map(u64::try_from)
                .collect::<std::result::Result<Vec<_>, _>>()?;
            compiler_results(&mut self.api, &dispatch, id, &batches, row, matrix)?
                .into_iter()
                .map(|(batch, status)| Ok((usize::try_from(batch)?, status)))
                .collect()
        }

        pub(crate) fn result(&mut self, id: u64, batch: usize) -> Result<Value> {
            if !valid_id(id) {
                return Err("missing compiler run id".into());
            }
            let name = jobs_policy::artifact_name(self.attempt, u64::try_from(batch)?);
            let endpoint = format!("actions/runs/{id}/artifacts?name={name}");
            let mut poll = 0;
            while let Some(delay) = artifact_delay(poll) {
                if delay > 0 {
                    thread::sleep(Duration::from_secs(delay));
                }
                let artifacts = rows(self.api.json(&endpoint)?, "artifacts")?;
                if let Some(artifact) = jobs_policy::find_artifact(id, &name, &artifacts)? {
                    let raw = self
                        .api
                        .archive(&format!("actions/artifacts/{}/zip", artifact.id))?;
                    return artifact.read(&raw);
                }
                poll += 1;
            }
            Err(format!("child {id} has no unique live result artifact").into())
        }
    }

    fn rows(mut response: Value, field: &str) -> Result<Vec<Value>> {
        let Some(Value::Array(rows)) = response.get_mut(field).map(Value::take) else {
            return Err(format!("missing GitHub {field} array").into());
        };
        Ok(rows)
    }

    fn jobs(api: &mut Api, id: u64) -> Result<Vec<Value>> {
        let endpoint = format!("actions/runs/{id}/attempts/1/jobs?per_page=100");
        let mut number = 1u64;
        let mut target = endpoint.clone();
        let mut jobs = Vec::new();
        loop {
            let (page, next) = api.page(&target)?;
            jobs.extend(rows(page, "jobs")?);
            if !next {
                return Ok(jobs);
            }
            number = number.checked_add(1).ok_or("compiler job page overflow")?;
            target = format!("{endpoint}&page={number}");
        }
    }

    fn compiler_results(
        api: &mut Api,
        dispatch: &Dispatch,
        id: u64,
        batches: &[u64],
        row: Option<&Value>,
        matrix: bool,
    ) -> Result<Vec<(u64, String)>> {
        let mut row = row.unwrap_or(&Value::Null);
        let mut exact = false;
        let mut step = jobs_policy::results(dispatch, id, matrix, batches, row, exact, None)?;
        let fetched;
        if matches!(step, PollStep::Run) {
            fetched = api.json(&format!("actions/runs/{id}"))?;
            row = &fetched;
            exact = true;
            step = jobs_policy::results(dispatch, id, matrix, batches, row, exact, None)?;
        }
        if matches!(step, PollStep::Jobs) {
            let listed = jobs(api, id)?;
            step = jobs_policy::results(dispatch, id, matrix, batches, row, exact, Some(&listed))?;
        }
        match step {
            PollStep::Outcomes(outcomes) => Ok(outcomes),
            _ => Err("unresolved compiler job observation".into()),
        }
    }

    fn resolve_submission(
        dispatch: &Dispatch,
        reply: Result<Option<u64>>,
        mut list: impl FnMut() -> Result<Vec<Value>>,
        mut sleep: impl FnMut(Duration),
    ) -> Result<u64> {
        match submission(reply?) {
            Submission::Identified(id) => return Ok(id),
            Submission::Invalid => return Err("missing compiler run id".into()),
            Submission::Observe => {}
        }
        // An uncertain reply admits only read-only discovery.
        let mut observed = 0;
        let mut rows = Vec::new();
        loop {
            match jobs_policy::resolve(dispatch, observed, &rows)? {
                Resolution::Identified(id) => return Ok(id),
                Resolution::Missing(error) => return Err(error.into()),
                Resolution::Observe { delay, poll } => {
                    sleep(Duration::from_secs(delay));
                    rows = list()?;
                    observed = poll;
                }
            }
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use serde_json::json;

        fn dispatch() -> Dispatch {
            Dispatch {
                workflow_id: 74,
                repo: "owner/repo".to_owned(),
                title: "Compiler release 700/2/1 matrix".to_owned(),
            }
        }

        #[test]
        fn uncertain_dispatch_can_resolve_on_the_last_listing() {
            let dispatch = dispatch();
            let row = json!({
                "id": 91, "workflow_id": 74, "display_title": dispatch.title,
                "actor": {"login": "github-actions[bot]"}, "event": "workflow_dispatch",
                "head_branch": "dev", "repository": {"full_name": "owner/repo"},
                "head_repository": {"full_name": "owner/repo"},
            });
            let mut listings = [vec![], vec![], vec![], vec![], vec![row]].into_iter();
            let mut waits = Vec::new();
            let id = resolve_submission(
                &dispatch,
                Ok(None),
                || Ok(listings.next().expect("at most five listings")),
                |pause| waits.push(pause.as_secs()),
            )
            .unwrap();
            assert_eq!(id, 91);
            assert_eq!(waits, [1, 4, 10, 20, 40]);
        }

        #[test]
        fn explicit_dispatch_outcomes_do_not_list_children() {
            let dispatch = dispatch();
            let list = || -> Result<Vec<Value>> {
                panic!("explicit dispatch outcome must not list children")
            };
            let sleep = |_: Duration| panic!("explicit dispatch outcome must not sleep");
            assert_eq!(
                resolve_submission(&dispatch, Ok(Some(91)), list, sleep).unwrap(),
                91
            );
            let error =
                resolve_submission(&dispatch, Err("denied".into()), list, sleep).unwrap_err();
            assert_eq!(error.to_string(), "denied");
        }
    }
}
