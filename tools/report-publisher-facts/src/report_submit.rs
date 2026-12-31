//! Submit Report lanes and observe their workers in GitHub Actions.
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

    spec fn first_separator(bytes: Seq<u8>, delimiter: u8, i: int) -> bool {
        0 <= i < bytes.len() && bytes[i] == delimiter
            && forall|j: int| 0 <= j < i ==> #[trigger] bytes[j] != delimiter
    }

    spec fn field(bytes: Seq<u8>, delimiter: u8) -> Option<(Seq<u8>, Seq<u8>)> {
        if exists|i: int| #[trigger] first_separator(bytes, delimiter, i) {
            let i = choose|i: int| first_separator(bytes, delimiter, i);
            Some((bytes.subrange(0, i), bytes.subrange(i + 1, bytes.len() as int)))
        } else {
            None
        }
    }

    spec fn worker_fields(
        run: Seq<u8>,
        attempt: Seq<u8>,
        phase: Seq<u8>,
        batch: Seq<u8>,
        lane: Seq<u8>,
    ) -> bool {
        decimal(run, false) && decimal(attempt, false)
            && (phase == "current".spec_bytes() || phase == "backlog".spec_bytes())
            && decimal(batch, false) && decimal(lane, true)
    }

    spec fn worker_title(bytes: Seq<u8>) -> bool {
        let prefix = "Report worker ".spec_bytes();
        bytes.len() >= prefix.len() && bytes.subrange(0, prefix.len() as int) == prefix
            && match field(bytes.subrange(prefix.len() as int, bytes.len() as int), 32u8) {
                Some((owner, assignment)) => match (field(owner, 47u8), field(assignment, 47u8)) {
                    (Some((run, attempt)), Some((phase, tail))) => match field(tail, 47u8) {
                        Some((batch, lane)) => worker_fields(run, attempt, phase, batch, lane),
                        None => false,
                    },
                    _ => false,
                },
                None => false,
            }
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
    valid <==> worker_fields(run@, attempt@, phase@, batch@, lane@),
))]
fn title_fields(run: &[u8], attempt: &[u8], phase: &[u8], batch: &[u8], lane: &[u8]) -> bool {
    canonical_decimal(run, false)
        && canonical_decimal(attempt, false)
        && (equal_bytes(phase, "current".as_bytes()) || equal_bytes(phase, "backlog".as_bytes()))
        && canonical_decimal(batch, false)
        && canonical_decimal(lane, true)
}

#[cfg_attr(verus_keep_ghost, verus_spec(parts => ensures
    match parts {
        Some((head, tail)) => field(bytes@, delimiter) == Some((head@, tail@)),
        None => field(bytes@, delimiter).is_none(),
    },
))]
fn split_field(bytes: &[u8], delimiter: u8) -> Option<(&[u8], &[u8])> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= bytes.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] bytes@[j] != delimiter,
        decreases bytes.len() - i,
    ))]
    while i < bytes.len() {
        if bytes[i] == delimiter {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(bytes@[i as int] == delimiter);
                assert(first_separator(bytes@, delimiter, i as int));
                assert(exists|j: int| #[trigger] first_separator(bytes@, delimiter, j));
                let j = choose|j: int| first_separator(bytes@, delimiter, j);
                assert(first_separator(bytes@, delimiter, j));
                assert(j == i as int) by {
                    if j < i { assert(bytes@[j] != delimiter); }
                    if i < j { assert(bytes@[i as int] != delimiter); }
                }
                assert(field(bytes@, delimiter) == Some((
                    bytes@.subrange(0, i as int),
                    bytes@.subrange(i as int + 1, bytes@.len() as int),
                )));
            }
            return Some((&bytes[0..i], &bytes[i + 1..bytes.len()]));
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|j: int| #[trigger] first_separator(bytes@, delimiter, j) implies false by {
            assert(bytes@[j] != delimiter);
        }
        assert(field(bytes@, delimiter).is_none());
    }
    None
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures valid <==> worker_title(title@)))]
fn is_worker_title(title: &[u8]) -> bool {
    let prefix = "Report worker ".as_bytes();
    let start = prefix.len();
    if title.len() < start || !equal_bytes(&title[0..start], prefix) {
        return false;
    }
    let Some((owner, assignment)) = split_field(&title[start..title.len()], 32u8) else {
        return false;
    };
    let Some((run, attempt)) = split_field(owner, 47u8) else {
        return false;
    };
    let Some((phase, tail)) = split_field(assignment, 47u8) else {
        return false;
    };
    let Some((batch, lane)) = split_field(tail, 47u8) else {
        return false;
    };
    title_fields(run, attempt, phase, batch, lane)
}

#[cfg_attr(verus_keep_ghost, verus_spec(trusted => ensures
    trusted <==> (worker_title(title@) && actor@ == "github-actions[bot]".spec_bytes()
        && repository@ == "the-omega-institute/trureturing".spec_bytes()),
))]
fn protected_worker(title: &[u8], actor: &[u8], repository: &[u8]) -> bool {
    is_worker_title(title)
        && equal_bytes(actor, "github-actions[bot]".as_bytes())
        && equal_bytes(repository, "the-omega-institute/trureturing".as_bytes())
}

#[cfg_attr(verus_keep_ghost, verus_spec(selected => ensures
    selected <==> ((exists|i: int| 0 <= i < active.len() && Some(#[trigger] active@[i]) == id)
        || (exists|i: int| 0 <= i < pending.len() && (#[trigger] pending@[i])@ == title@)),
))]
fn reserved(active: &[u64], pending: &[&[u8]], id: Option<u64>, title: &[u8]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= active.len(),
            forall|j: int| 0 <= j < i ==> Some(#[trigger] active@[j]) != id,
        decreases active.len() - i,
    ))]
    while i < active.len() {
        if Some(active[i]) == id {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(Some(active@[i as int]) == id);
                assert(exists|j: int| 0 <= j < active.len() && Some(#[trigger] active@[j]) == id);
            }
            return true;
        }
        i += 1;
    }
    let query = [title];
    let found = crate::selection::command(&query, pending);
    #[cfg(verus_keep_ghost)]
    proof! {
        if let Some(j) = found {
            assert(pending@[j as int]@ == title@);
            assert(exists|k: int| 0 <= k < pending.len() && (#[trigger] pending@[k])@ == title@);
        }
    }
    found.is_some()
}

// A queued run can start between GETs. Read running workers after the queue.
#[cfg_attr(verus_keep_ghost, verus_spec(statuses => ensures
    statuses@[0].spec_bytes() == "waiting".spec_bytes(),
    statuses@[1].spec_bytes() == "pending".spec_bytes(),
    statuses@[2].spec_bytes() == "queued".spec_bytes(),
    statuses@[3].spec_bytes() == "in_progress".spec_bytes(),
))]
fn drain_order() -> [&'static str; 4] {
    ["waiting", "pending", "queued", "in_progress"]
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
pub(crate) use runtime::{dispatch, drain, observe, read_report, since};

#[cfg(not(verus_keep_ghost))]
mod runtime {
    use super::{protected_worker, reconcile_delay, reserved, title_fields};
    use crate::{
        archives::workers, child::group_status, compiler_transport::runtime::Api,
        observation::response, report_shard::InstallMask,
    };
    use serde_json::{json, Value};
    use std::{
        collections::BTreeSet,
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

    fn visit_workers(
        pages: &Value,
        mut visit: impl FnMut(&Value, &str) -> Result<()>,
    ) -> Result<()> {
        for page in pages.as_array().ok_or("invalid Report worker pages")? {
            for row in page["workflow_runs"]
                .as_array()
                .ok_or("missing Report worker runs")?
            {
                let title = row["display_title"]
                    .as_str()
                    .ok_or("missing Report run title")?;
                if protected_worker(
                    title.as_bytes(),
                    row["actor"]["login"]
                        .as_str()
                        .unwrap_or_default()
                        .as_bytes(),
                    row["head_repository"]["full_name"]
                        .as_str()
                        .unwrap_or_default()
                        .as_bytes(),
                ) {
                    visit(row, title)?;
                }
            }
        }
        Ok(())
    }

    fn conclusion(row: &Value) -> Result<Option<String>> {
        let status = row["status"].as_str().ok_or("missing Report run status")?;
        if status != "completed" {
            return Ok(None);
        }
        match row.get("conclusion") {
            Some(Value::Null) => Ok(Some(String::new())),
            Some(Value::String(value)) => Ok(Some(value.clone())),
            Some(_) => Err("invalid Report run conclusion".into()),
            None => Err("missing Report run conclusion".into()),
        }
    }

    // Select reservations before reading status or conclusion.
    fn candidates(pages: &Value, active: &[u64], pending: &[&[u8]]) -> Result<Vec<Observation>> {
        let mut rows = Vec::new();
        visit_workers(pages, |row, title| {
            let id = row["id"].as_u64();
            if reserved(active, pending, id, title.as_bytes()) {
                let id = id.ok_or("invalid Report run ID")?;
                rows.push((id, title.to_owned(), conclusion(row)?));
            }
            Ok(())
        })?;
        Ok(rows)
    }

    pub(crate) fn drain(api: &mut Api) -> Result<usize> {
        drain_with(|endpoint| read_report(|| api.pages(endpoint)))
    }

    fn drain_with(mut pages: impl FnMut(&str) -> Result<Value>) -> Result<usize> {
        let mut waiting = 0usize;
        let mut seen = BTreeSet::new();
        for status in super::drain_order() {
            let reply = pages(&format!("{RUNS}&status={status}"))?;
            visit_workers(&reply, |row, _| {
                // The same run can appear both before and after a transition.
                if row["id"].as_u64().is_some_and(|id| !seen.insert(id)) {
                    return Ok(());
                }
                waiting = waiting.checked_add(1).ok_or("too many Report workers")?;
                Ok(())
            })?;
        }
        Ok(waiting)
    }

    pub(crate) fn observe(
        api: &mut Api,
        active: &[u64],
        pending: &[&str],
        since: &str,
    ) -> Result<Vec<Observation>> {
        observe_with(active, pending, since, |endpoint, pages| {
            read_report(|| {
                if pages {
                    api.pages(endpoint)
                } else {
                    api.json(endpoint)
                }
            })
        })
    }

    fn observe_with(
        active: &[u64],
        pending: &[&str],
        since: &str,
        mut read: impl FnMut(&str, bool) -> Result<Value>,
    ) -> Result<Vec<Observation>> {
        if active.is_empty() && pending.is_empty() {
            return Ok(Vec::new());
        }
        let endpoint = format!("{RUNS}&created=%3E%3D{since}");
        let pending: Vec<_> = pending.iter().map(|title| title.as_bytes()).collect();
        let mut rows = candidates(&read(&endpoint, true)?, active, &pending)?;
        let seen: BTreeSet<_> = rows.iter().map(|(id, _, _)| *id).collect();
        for &id in active {
            if !seen.contains(&id) {
                let row = read(&format!("actions/runs/{id}"), false)?;
                // Only a trusted listing title can confirm a pending dispatch.
                rows.push((id, String::new(), conclusion(&row)?));
            }
        }
        Ok(rows)
    }

    // GitHub GETs have the shared transport's retry budget. The Report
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
                    eprintln!("GitHub rate limit during Report observation. Resuming in {wait}s.");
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
                    eprintln!("GitHub Report observation interrupted. Retrying in {wait}s.");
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
        use std::io::{self, BufReader, Seek};
        use std::process::Stdio;

        // The quota probe can exit before its helpers. Keep the leader reserved
        // until the whole group is stopped, even when the reply is complete.
        let mask = InstallMask::block()?;
        let mut reply = tempfile::tempfile()?;
        command
            .stdin(Stdio::null())
            .stdout(reply.try_clone()?)
            .stderr(Stdio::null());
        mask.restore_in_child(&mut command);
        let until = Instant::now() + Duration::from_secs(30);
        let status = group_status(&mut command, || {
            mask.check()?;
            if Instant::now() >= until {
                return Err(io::ErrorKind::TimedOut.into());
            }
            Ok(())
        })?;
        if !status.success() {
            return Err("GitHub core quota request failed".into());
        }
        reply.rewind()?;
        Ok(serde_json::from_reader(BufReader::new(reply))?)
    }

    fn sleep(seconds: u64) {
        thread::sleep(Duration::from_secs(seconds));
    }

    pub(crate) fn read_report(read: impl FnMut() -> Result<Value>) -> Result<Value> {
        retry_read(
            read,
            quota,
            || OffsetDateTime::now_utc().unix_timestamp().try_into().ok(),
            sleep,
        )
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
            |api, endpoint| read_report(|| api.pages(endpoint)),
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
            let rows = candidates(&pages(api, &endpoint)?, &[], &[worker.as_bytes()])?;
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
        use crate::report_submit::is_worker_title;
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
                assert!(is_worker_title(name.as_bytes()), "{name}");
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
                assert!(!is_worker_title(name.as_bytes()), "{name}");
            }
        }

        #[test]
        fn drain_reads_all_four_statuses_and_counts_only_protected_titles() {
            let protected = json!({
                "display_title": WORKER,
                "actor": { "login": "github-actions[bot]" },
                "head_repository": { "full_name": "the-omega-institute/trureturing" },
            });
            let mut wrong_actor = protected.clone();
            wrong_actor["actor"]["login"] = json!("another-bot");
            let mut wrong_repository = protected.clone();
            wrong_repository["head_repository"]["full_name"] = json!("fork/trureturing");
            let mut wrong_title = protected.clone();
            wrong_title["display_title"] = json!("Report worker 700/1 backlog/3/00");
            let mut replies = VecDeque::from([
                (
                    "waiting",
                    json!([
                        { "workflow_runs": [protected.clone()] },
                        { "workflow_runs": [protected] },
                    ]),
                ),
                ("pending", listing(vec![protected.clone(), wrong_title])),
                ("queued", listing(vec![wrong_repository])),
                ("in_progress", listing(vec![protected.clone(), wrong_actor])),
            ]);
            let waiting = drain_with(|endpoint| {
                let (status, reply) = replies.pop_front().expect("unexpected drain GET");
                assert_eq!(endpoint, format!("{RUNS}&status={status}"));
                Ok(reply)
            });
            assert_eq!(waiting.unwrap(), 4);
            assert!(replies.is_empty());
        }

        #[test]
        fn queued_worker_starting_during_drain_still_holds_one_slot() {
            // Change status after each possible GET, including between queued and running.
            for transition in 0..=4 {
                let mut reads = 0;
                let count = drain_with(|endpoint| {
                    let status = if reads < transition {
                        "queued"
                    } else {
                        "in_progress"
                    };
                    reads += 1;
                    let rows = if endpoint == format!("{RUNS}&status={status}") {
                        vec![json!({
                            "id": 91, "display_title": WORKER, "status": status,
                            "actor": {"login":"github-actions[bot]"},
                            "head_repository": {"full_name":"the-omega-institute/trureturing"}
                        })]
                    } else {
                        vec![]
                    };
                    Ok(listing(rows))
                })
                .unwrap();
                assert_eq!((reads, count), (4, 1), "transition at {transition}");
            }
        }

        #[test]
        fn observe_lists_reservations_then_reads_missing_active_ids_in_order() {
            let listed_active = "Report worker 700/1 current/3/1";
            let mut live = row(90, listed_active);
            live["status"] = json!("queued");
            live["conclusion"] = json!(17);
            let mut pending = row(91, WORKER);
            pending["conclusion"] = Value::Null;
            let mut wrong_origin = row(52, WORKER);
            wrong_origin["actor"]["login"] = json!("another-bot");
            let mut unreserved = row(92, "Report worker 700/1 current/3/2");
            unreserved.as_object_mut().unwrap().remove("status");
            let mut replies = VecDeque::from([
                (
                    format!("{RUNS}&created=%3E%3D{START}"),
                    true,
                    listing(vec![live, pending, wrong_origin, unreserved]),
                ),
                (
                    "actions/runs/52".into(),
                    false,
                    json!({
                        "id": 999, "display_title": WORKER,
                        "status": "completed", "conclusion": "failure",
                    }),
                ),
                (
                    "actions/runs/51".into(),
                    false,
                    json!({"status": "in_progress"}),
                ),
            ]);
            let rows = observe_with(&[52, 90, 51], &[WORKER], START, |endpoint, pages| {
                let (path, paginated, reply) =
                    replies.pop_front().expect("unexpected observation GET");
                assert_eq!(endpoint, path);
                assert_eq!(pages, paginated);
                Ok(reply)
            });
            assert_eq!(
                rows.unwrap(),
                [
                    (90, listed_active.to_owned(), None),
                    (91, WORKER.to_owned(), Some(String::new())),
                    (52, String::new(), Some("failure".to_owned())),
                    (51, String::new(), None),
                ]
            );
            assert!(replies.is_empty());
        }

        #[test]
        fn observe_skips_empty_reservations_and_propagates_failed_detail_reads() {
            let empty = observe_with(&[], &[], START, |_, _| panic!("unexpected observation GET"));
            assert!(empty.unwrap().is_empty());
            let observations = observe_with(&[51], &[], START, |endpoint, pages| {
                if pages {
                    assert_eq!(endpoint, format!("{RUNS}&created=%3E%3D{START}"));
                    Ok(listing(vec![]))
                } else {
                    assert_eq!(endpoint, "actions/runs/51");
                    Err("HTTP 403".into())
                }
            });
            assert_eq!(observations.unwrap_err().to_string(), "HTTP 403");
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
