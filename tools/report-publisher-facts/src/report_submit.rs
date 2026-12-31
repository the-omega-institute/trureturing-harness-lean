//! Submit one Report lane and reconcile an uncertain delivery by its worker title.
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

use crate::inspector_rows::equal_bytes;

#[cfg(verus_keep_ghost)]
verus! {
    spec fn decimal(bytes: Seq<u8>, zero: bool) -> bool {
        bytes.len() > 0 && (
            (zero && bytes.len() == 1 && bytes[0] == 48u8)
            || (49u8 <= bytes[0] <= 57u8
                && forall|i: int| 1 <= i < bytes.len() ==>
                    48u8 <= #[trigger] bytes[i] <= 57u8)
        )
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid <==> decimal(bytes@, zero),
))]
fn canonical_decimal(bytes: &[u8], zero: bool) -> bool {
    if bytes.len() == 0 {
        return false;
    }
    let first = bytes[0];
    #[cfg(verus_keep_ghost)]
    proof! { assert(first == bytes@[0]); }
    if first == 48u8 {
        return zero && bytes.len() == 1;
    }
    if first < 49u8 || first > 57u8 {
        return false;
    }
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 1 <= i <= bytes.len(), first == bytes@[0], 49u8 <= first <= 57u8,
            forall|j: int| 1 <= j < i ==> 48u8 <= #[trigger] bytes@[j] <= 57u8,
        decreases bytes.len() - i,
    ))]
    while i < bytes.len() {
        let byte = bytes[i];
        if byte < 48u8 || byte > 57u8 {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(bytes@[i as int] == byte);
                assert(!(forall|j: int| 1 <= j < bytes.len() ==>
                    48u8 <= #[trigger] bytes@[j] <= 57u8));
            }
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid <==> (decimal(run@, false) && decimal(attempt@, false)
        && (phase@ == "current".spec_bytes() || phase@ == "backlog".spec_bytes())
        && decimal(batch@, false) && decimal(lane@, true)),
))]
fn title_fields(run: &[u8], attempt: &[u8], phase: &[u8], batch: &[u8], lane: &[u8]) -> bool {
    canonical_decimal(run, false)
        && canonical_decimal(attempt, false)
        && (equal_bytes(phase, "current".as_bytes()) || equal_bytes(phase, "backlog".as_bytes()))
        && canonical_decimal(batch, false)
        && canonical_decimal(lane, true)
}

#[cfg_attr(verus_keep_ghost, verus_spec(trusted => ensures
    trusted <==> (actor@ == "github-actions[bot]".spec_bytes()
        && repository@ == "the-omega-institute/trureturing".spec_bytes()),
))]
fn worker_origin(actor: &[u8], repository: &[u8]) -> bool {
    equal_bytes(actor, "github-actions[bot]".as_bytes())
        && equal_bytes(repository, "the-omega-institute/trureturing".as_bytes())
}

#[cfg_attr(verus_keep_ghost, verus_spec(delay => ensures
    delay == if poll == 0 { Some(1u64) } else if poll == 1 { Some(4u64) }
        else if poll == 2 { Some(10u64) } else if poll == 3 { Some(20u64) }
        else if poll == 4 { Some(40u64) } else { None },
))]
fn reconcile_delay(poll: u8) -> Option<u64> {
    match poll {
        0 => Some(1),
        1 => Some(4),
        2 => Some(10),
        3 => Some(20),
        4 => Some(40),
        _ => None,
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use runtime::{dispatch, since};

#[cfg(not(verus_keep_ghost))]
mod runtime {
    use super::{reconcile_delay, title_fields, worker_origin};
    use crate::{
        archives::workers, compiler_transport::runtime::Api, observation::response,
        operation_budget::output_until,
    };
    use serde_json::{json, Value};
    use std::{
        error::Error,
        path::Path,
        process::Command,
        thread,
        time::{Duration, Instant},
    };
    use time::OffsetDateTime;

    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    type Observation = (u64, String, Option<String>);
    const DISPATCH: &str = "actions/workflows/report-release-publish.yml/dispatches";
    const RUNS: &str = "actions/workflows/report-release-publish.yml/runs?event=workflow_dispatch&branch=dev&per_page=100";

    pub(crate) fn since() -> String {
        start_at(OffsetDateTime::now_utc())
    }

    fn start_at(now: OffsetDateTime) -> String {
        let start = now - time::Duration::seconds(120);
        format!(
            "{:04}-{:02}-{:02}T{:02}:{:02}:{:02}Z",
            start.year(),
            u8::from(start.month()),
            start.day(),
            start.hour(),
            start.minute(),
            start.second(),
        )
    }

    fn title(inputs: &Value) -> Result<String> {
        let field = |name: &str| inputs[name].as_str().ok_or("missing Report dispatch input");
        let (run, attempt, phase, batch, lane) = (
            field("owner_run")?,
            field("owner_attempt")?,
            field("phase")?,
            field("batch")?,
            field("lane")?,
        );
        if !title_fields(
            run.as_bytes(),
            attempt.as_bytes(),
            phase.as_bytes(),
            batch.as_bytes(),
            lane.as_bytes(),
        ) {
            return Err("invalid Report worker title inputs".into());
        }
        Ok(format!(
            "Report worker {run}/{attempt} {phase}/{batch}/{lane}"
        ))
    }

    fn is_worker_title(title: &str) -> bool {
        let Some((owner, assignment)) = title
            .strip_prefix("Report worker ")
            .and_then(|tail| tail.split_once(' '))
        else {
            return false;
        };
        let Some((run, attempt)) = owner.split_once('/') else {
            return false;
        };
        let Some((phase, batch, lane)) = assignment.split_once('/').and_then(|(phase, tail)| {
            tail.split_once('/')
                .map(|(batch, lane)| (phase, batch, lane))
        }) else {
            return false;
        };
        title_fields(
            run.as_bytes(),
            attempt.as_bytes(),
            phase.as_bytes(),
            batch.as_bytes(),
            lane.as_bytes(),
        )
    }

    // Select reservations before reading status or conclusion. The selector
    // can also use the listed run ID when observing already confirmed work.
    fn candidates(
        pages: &Value,
        selected: impl Fn(Option<u64>, &str) -> bool,
    ) -> Result<Vec<Observation>> {
        let mut rows = Vec::new();
        for page in pages.as_array().ok_or("invalid Report worker pages")? {
            for row in page["workflow_runs"]
                .as_array()
                .ok_or("missing Report worker runs")?
            {
                let title = row["display_title"]
                    .as_str()
                    .ok_or("missing Report run title")?;
                if !is_worker_title(title)
                    || !worker_origin(
                        row["actor"]["login"]
                            .as_str()
                            .unwrap_or_default()
                            .as_bytes(),
                        row["head_repository"]["full_name"]
                            .as_str()
                            .unwrap_or_default()
                            .as_bytes(),
                    )
                {
                    continue;
                }
                let id = row["id"].as_u64();
                if !selected(id, title) {
                    continue;
                }
                let id = id.ok_or("invalid Report run ID")?;
                let status = row["status"].as_str().ok_or("missing Report run status")?;
                let conclusion = if status == "completed" {
                    let value = row
                        .get("conclusion")
                        .ok_or("missing Report run conclusion")?;
                    Some(if value.is_null() {
                        String::new()
                    } else {
                        value
                            .as_str()
                            .ok_or("invalid Report run conclusion")?
                            .to_owned()
                    })
                } else {
                    None
                };
                rows.push((id, title.to_owned(), conclusion));
            }
        }
        Ok(rows)
    }

    // The paginated GET has the shared transport's retry budget. The Report
    // observation policy also handles interrupted reads and core quota resets.
    fn retry_read(
        mut read: impl FnMut() -> Result<Value>,
        mut quota: impl FnMut() -> Result<Value>,
        now: impl Fn() -> Option<u64>,
        mut sleep: impl FnMut(u64),
    ) -> Result<Value> {
        let mut quota_delay = 60u64;
        let mut attempt = 0u64;
        loop {
            let error = match read() {
                Ok(pages) => return Ok(pages),
                Err(error) => error,
            };
            let decision = response(&json!(["read", error.to_string(), "", attempt]));
            let wait = match decision.as_ref() {
                Some(action) if action == "quota" => {
                    let quota = quota().unwrap_or(Value::Null);
                    let Some(now) = now() else {
                        return Err(error);
                    };
                    let request = json!([
                        "quota",
                        quota_delay,
                        signed(&quota["remaining"], false),
                        signed(&quota["reset"], true),
                        now
                    ]);
                    let Some(times) = response(&request) else {
                        return Err(error);
                    };
                    let (Some(wait), Some(next)) = (times[0].as_u64(), times[1].as_u64()) else {
                        return Err(error);
                    };
                    quota_delay = next;
                    eprintln!(
                        "GitHub rate limit during Report worker listing. Resuming in {wait}s."
                    );
                    wait
                }
                Some(Value::Array(action)) if attempt < 5 => {
                    let [kind, wait] = action.as_slice() else {
                        return Err(error);
                    };
                    let Some(wait) = wait.as_u64().filter(|_| kind == "transient") else {
                        return Err(error);
                    };
                    attempt += 1;
                    eprintln!("GitHub Report worker listing interrupted. Retrying in {wait}s.");
                    wait
                }
                _ => return Err(error),
            };
            sleep(wait);
        }
    }

    fn signed(value: &Value, reset: bool) -> Option<i64> {
        if let Some(number) = value.as_i64() {
            return Some(number);
        }
        if let Some(boolean) = value.as_bool() {
            return Some(i64::from(boolean));
        }
        if reset && value.is_string() {
            return value.as_str()?.trim().parse().ok();
        }
        let number = value.as_f64()?;
        let number = if reset { number.trunc() } else { number };
        (number >= i64::MIN as f64 && number < -(i64::MIN as f64) && number.fract() == 0.0)
            .then_some(number as i64)
    }

    fn quota() -> Result<Value> {
        let mut command = Command::new("gh");
        command.args(["api", "rate_limit", "--jq", ".resources.core"]);
        let output = output_until(&mut command, Instant::now() + Duration::from_secs(30))?;
        if !output.status.success() {
            return Err("GitHub core quota request failed".into());
        }
        Ok(serde_json::from_slice(&output.stdout)?)
    }

    fn sleep(seconds: u64) {
        thread::sleep(Duration::from_secs(seconds));
    }

    pub(crate) fn dispatch(api: &mut Api, inputs: &Value, modules: &[String]) -> Result<Value> {
        dispatch_with(
            api,
            inputs,
            modules,
            &since(),
            |api, endpoint, payload| {
                api.submit_from(endpoint, payload, || {
                    Ok(Path::new("report-workflow/Meta/publisher-dispatch").canonicalize()?)
                })
            },
            |api, endpoint| {
                retry_read(
                    || api.pages(endpoint),
                    quota,
                    || OffsetDateTime::now_utc().unix_timestamp().try_into().ok(),
                    sleep,
                )
            },
            sleep,
        )
    }

    fn dispatch_with<T>(
        api: &mut T,
        inputs: &Value,
        modules: &[String],
        start: &str,
        submit: impl FnOnce(&mut T, &str, &Value) -> Result<Option<u64>>,
        mut pages: impl FnMut(&mut T, &str) -> Result<Value>,
        mut sleep: impl FnMut(u64),
    ) -> Result<Value> {
        let worker = title(inputs)?;
        let payload = json!({ "ref": "dev", "inputs": inputs, "return_run_details": true });
        let clock = Instant::now();
        if let Some(id) = submit(api, DISPATCH, &payload)? {
            if id == 0 {
                return Err("invalid Report run ID".into());
            }
            return Ok(json!(id));
        }

        let endpoint = format!("{RUNS}&created=%3E%3D{start}");
        let pending = json!({ (worker.as_str()): [modules, start] });
        let mut poll = 0;
        while let Some(delay) = reconcile_delay(poll) {
            sleep(delay);
            let rows = candidates(&pages(api, &endpoint)?, |_, title| title == worker)?;
            // Relative monotonic time suffices for this isolated reservation.
            // There is no inherited cooldown and the returned cooldown is unused.
            let now = u64::try_from(clock.elapsed().as_nanos())?;
            let state = workers(json!([1, false, now, [], pending, {}, rows]))?;
            if state["pending"].get(worker.as_str()).is_none() {
                let id = state["confirmed"][worker.as_str()]
                    .as_u64()
                    .filter(|&id| id > 0)
                    .ok_or("missing confirmed Report run ID")?;
                return Ok(json!(id));
            }
            poll += 1;
        }
        eprintln!("GitHub did not confirm {worker}. Reserving the assignment for reconciliation.");
        Ok(json!(worker))
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use std::collections::VecDeque;
        use time::format_description::well_known::Rfc3339;

        const WORKER: &str = "Report worker 700/1 backlog/3/0";
        const START: &str = "2026-12-31T23:59:01Z";

        fn inputs() -> Value {
            json!({
                "owner_run": "700", "owner_attempt": "1", "phase": "backlog", "batch": "3",
                "lane": "0", "artifact": "25", "source": "a".repeat(40),
                "compiler_run": "42", "compiler_attempt": "1"
            })
        }

        fn listing(rows: Vec<Value>) -> Value {
            json!([{ "workflow_runs": [] }, { "workflow_runs": rows }])
        }

        fn row(id: u64, title: &str) -> Value {
            json!({
                "id": id, "display_title": title, "status": "completed", "conclusion": "success",
                "actor": { "login": "github-actions[bot]" },
                "head_repository": { "full_name": "the-omega-institute/trureturing" },
            })
        }

        #[test]
        fn uses_utc_seconds_across_calendar_boundaries() {
            let now = OffsetDateTime::parse("2027-01-01T00:01:01.75Z", &Rfc3339).unwrap();
            assert_eq!(start_at(now), START);
        }

        #[test]
        fn matches_legacy_worker_titles_as_ascii_decimals() {
            for name in [
                WORKER,
                "Report worker 700/1 current/3/1",
                "Report worker 18446744073709551616/1 backlog/3/0",
            ] {
                assert!(is_worker_title(name), "{name}");
            }
            for name in [
                "Report worker 0/1 current/3/1",
                "Report worker 700/01 current/3/1",
                "Report worker 700/1 current/0/1",
                "Report worker 700/1 current/3/00",
                "Report worker 700/1 current/3/+1",
                "Report worker 700/1 current/3/１",
                "Report worker 700/1 other/3/0",
                "Report worker 700/1 backlog/3/0\n",
            ] {
                assert!(!is_worker_title(name), "{name}");
            }
        }

        #[test]
        fn definitive_post_replies_do_not_read() {
            let args = inputs();
            for outcome in [Ok(Some(91)), Ok(Some(0)), Err("HTTP 422".into())] {
                let expected = outcome.as_ref().ok() == Some(&Some(91));
                let actual = dispatch_with(
                    &mut (),
                    &args,
                    &["D5.A".into()],
                    START,
                    |_, endpoint, payload| {
                        assert_eq!(endpoint, DISPATCH);
                        assert_eq!(
                            payload,
                            &json!({ "ref": "dev", "inputs": args, "return_run_details": true })
                        );
                        outcome
                    },
                    |_, _| panic!("definitive POST reply reached GET"),
                    |_| panic!("definitive POST reply reached sleep"),
                );
                if expected {
                    assert_eq!(actual.unwrap(), json!(91));
                } else {
                    assert!(actual.is_err());
                }
            }
        }

        fn uncertain(
            replies: impl IntoIterator<Item = Result<Value>>,
        ) -> (Result<Value>, Vec<u64>) {
            let mut replies = replies.into_iter();
            let mut calls = 0;
            let mut waits = Vec::new();
            let result = dispatch_with(
                &mut (),
                &inputs(),
                &["D5.A".into()],
                START,
                |_, _, _| {
                    calls += 1;
                    Ok(None)
                },
                |_, endpoint| {
                    assert_eq!(endpoint, format!("{RUNS}&created=%3E%3D{START}"));
                    replies.next().expect("unexpected reconciliation GET")
                },
                |seconds| waits.push(seconds),
            );
            assert_eq!(calls, 1);
            assert!(replies.next().is_none());
            (result, waits)
        }

        #[test]
        fn only_one_protected_match_can_confirm_a_reservation() {
            let mut wrong_actor = row(10, WORKER);
            wrong_actor["actor"]["login"] = json!("another-bot");
            let mut wrong_repository = row(11, WORKER);
            wrong_repository["head_repository"]["full_name"] = json!("fork/trureturing");
            let sibling = row(12, "Report worker 700/1 backlog/3/1");
            let (result, waits) = uncertain([
                Ok(listing(vec![wrong_actor, wrong_repository, sibling])),
                Ok(listing(vec![row(91, WORKER)])),
            ]);
            assert_eq!(result.unwrap(), json!(91));
            assert_eq!(waits, [1, 4]);

            for rows in [
                vec![row(91, WORKER), row(92, WORKER)],
                vec![row(91, WORKER), row(91, WORKER)],
                vec![row(0, WORKER)],
            ] {
                let (result, waits) = uncertain([Ok(listing(rows))]);
                assert!(result.is_err());
                assert_eq!(waits, [1]);
            }
        }

        #[test]
        fn missing_run_stays_reserved_and_read_failure_propagates() {
            let (result, waits) = uncertain((0..5).map(|_| Ok(listing(vec![]))));
            assert_eq!(result.unwrap(), json!(WORKER));
            assert_eq!(waits, [1, 4, 10, 20, 40]);

            let (result, waits) = uncertain([Err("HTTP 403".into())]);
            assert_eq!(result.unwrap_err().to_string(), "HTTP 403");
            assert_eq!(waits, [1]);
        }

        #[test]
        fn listing_retries_share_transient_and_quota_policy() {
            let mut reads = VecDeque::from([
                Err("HTTP 429".into()),
                Err("HTTP 502".into()),
                Err("GitHub connection interrupted".into()),
                Ok(listing(vec![])),
            ]);
            let mut waits = Vec::new();
            let result = retry_read(
                || reads.pop_front().expect("unexpected retry"),
                || Ok(json!({ "remaining": 0, "reset": "800" })),
                || Some(100),
                |seconds| waits.push(seconds),
            );
            assert_eq!(result.unwrap(), listing(vec![]));
            assert_eq!(waits, [701, 5, 10]);
            assert!(reads.is_empty());
        }
    }
}
