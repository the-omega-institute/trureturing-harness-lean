//! Observe protected compiler writers and recover their run-scoped source pins for Report.
use crate::publication_policy::equal_bytes;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

struct Origin<'a> {
    path: &'a [u8],
    branch: &'a [u8],
    repository: &'a [u8],
    head: &'a [u8],
    event: &'a [u8],
    actor: &'a [u8],
    triggering_actor: &'a [u8],
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (
    row.path@ == ".github/workflows/cache-release-publish.yml".spec_bytes()
    && row.branch@ == "dev".spec_bytes()
    && repo@.len() > 0 && row.repository@ == repo@ && row.head@ == repo@
    && (row.event@ == "push".spec_bytes() || row.event@ == "schedule".spec_bytes()
        || (row.event@ == "workflow_dispatch".spec_bytes()
            && row.actor@ == "loning".spec_bytes() && row.triggering_actor@ == "loning".spec_bytes()))
)))]
fn compiler_origin(row: &Origin<'_>, repo: &[u8]) -> bool {
    equal_bytes(
        row.path,
        ".github/workflows/cache-release-publish.yml".as_bytes(),
    ) && equal_bytes(row.branch, "dev".as_bytes())
        && !repo.is_empty()
        && equal_bytes(row.repository, repo)
        && equal_bytes(row.head, repo)
        && (equal_bytes(row.event, "push".as_bytes())
            || equal_bytes(row.event, "schedule".as_bytes())
            || (equal_bytes(row.event, "workflow_dispatch".as_bytes())
                && equal_bytes(row.actor, "loning".as_bytes())
                && equal_bytes(row.triggering_actor, "loning".as_bytes())))
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (
    unique && !encrypted && consistent && size == 41
    && central@ == "source".spec_bytes() && local@ == "source".spec_bytes()
)))]
fn pin_member(
    central: &[u8],
    local: &[u8],
    size: u64,
    unique: bool,
    encrypted: bool,
    consistent: bool,
) -> bool {
    unique
        && !encrypted
        && consistent
        && size == 41
        && equal_bytes(central, "source".as_bytes())
        && equal_bytes(local, "source".as_bytes())
}

#[cfg_attr(verus_keep_ghost, verus_spec(done => ensures
    (done is None) == (expected != observed),
    done is Some ==> (done->Some_0 == (
        status@ == "completed".spec_bytes() && conclusion@ == "success".spec_bytes()
    )),
))]
fn parent_finished(expected: u64, observed: u64, status: &[u8], conclusion: &[u8]) -> Option<bool> {
    if expected != observed {
        return None;
    }
    Some(
        equal_bytes(status, "completed".as_bytes())
            && equal_bytes(conclusion, "success".as_bytes()),
    )
}

// Only a successful supersession in this attempt can explain a missing pin
// after the parent succeeded.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (
    run == job_run && attempt == job_attempt && succeeded && recorded
    && (name@ == "pin".spec_bytes() || name@ == "publish / pin".spec_bytes())
)))]
fn superseded(
    run: u64,
    attempt: u64,
    job_run: u64,
    job_attempt: u64,
    name: &[u8],
    succeeded: bool,
    recorded: bool,
) -> bool {
    run == job_run
        && attempt == job_attempt
        && succeeded
        && recorded
        && (equal_bytes(name, "pin".as_bytes()) || equal_bytes(name, "publish / pin".as_bytes()))
}

enum Choice {
    Select,
    Remember,
    Skip,
}

// Remember only the first ended run. A live waiter must never displace it.
#[cfg_attr(verus_keep_ghost, verus_spec(choice => ensures
    (choice is Select) == (live && owns_writer),
    (choice is Remember) == (!live && !have_ended),
    (choice is Skip) == ((live && !owns_writer) || (!live && have_ended)),
))]
fn choose(live: bool, owns_writer: bool, have_ended: bool) -> Choice {
    if live && owns_writer {
        Choice::Select
    } else if !live && !have_ended {
        Choice::Remember
    } else {
        Choice::Skip
    }
}

// Backfill uses the saved attempt even after the compiler run has ended or retried.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (
    protected && valid_source && run > 0 && attempt > 0 && row_run == run && row_attempt == attempt
)))]
fn backfill_identity(
    run: u64,
    attempt: u64,
    row_run: u64,
    row_attempt: u64,
    protected: bool,
    valid_source: bool,
) -> bool {
    protected && valid_source && run > 0 && attempt > 0 && row_run == run && row_attempt == attempt
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::compiler_pin::runtime::PinResult;
    use crate::publication_policy::commit_id;
    use crate::report_pin::runtime::{Parent, ReportReads, Selection};
    use rawzip::{CompressionMethod, ZipArchive};
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::{collections::HashSet, io::Read};

    fn protected(reads: &impl ReportReads, row: &Value) -> bool {
        fn bytes(value: &Value) -> &[u8] {
            value.as_str().unwrap_or_default().as_bytes()
        }
        let origin = Origin {
            path: bytes(&row["path"]),
            branch: bytes(&row["head_branch"]),
            repository: bytes(&row["repository"]["full_name"]),
            head: bytes(&row["head_repository"]["full_name"]),
            event: bytes(&row["event"]),
            actor: bytes(&row["actor"]["login"]),
            triggering_actor: bytes(&row["triggering_actor"]["login"]),
        };
        compiler_origin(&origin, reads.repository().as_bytes())
    }

    fn positive(value: &Value) -> PinResult<u64> {
        value
            .as_u64()
            .filter(|&id| id > 0)
            .ok_or_else(|| "invalid compiler run, attempt or artifact ID".into())
    }

    fn active_compiler_runs(reads: &impl ReportReads) -> PinResult<Vec<(u64, u64)>> {
        let mut rows = Vec::new();
        for status in ["in_progress", "waiting"] {
            let path = format!(
                "actions/workflows/cache-release-publish.yml/runs?branch=dev&status={status}&per_page=100"
            );
            for page in reads.pages(&path)? {
                for row in page["workflow_runs"]
                    .as_array()
                    .ok_or("missing compiler runs")?
                {
                    if protected(reads, row)
                        && row["status"].as_str().ok_or("missing compiler status")? == status
                    {
                        rows.push((
                            row["run_started_at"]
                                .as_str()
                                .ok_or("missing compiler start time")?
                                .to_owned(),
                            positive(&row["id"])?,
                            positive(&row["run_attempt"])?,
                        ));
                    }
                }
            }
        }
        let order = reads.checks("report-phase", json!(["current", rows]))?;
        if order == "published" && rows.is_empty() {
            return Ok(Vec::new());
        }
        let order: Vec<usize> = serde_json::from_value(order)?;
        if order.len() != rows.len() {
            return Err("incomplete compiler selection order".into());
        }
        let mut runs: Vec<_> = rows
            .into_iter()
            .map(|(_, run, attempt)| Some((run, attempt)))
            .collect();
        order
            .into_iter()
            .map(|i| {
                runs.get_mut(i)
                    .and_then(Option::take)
                    .ok_or_else(|| "invalid compiler selection order".into())
            })
            .collect()
    }

    fn read_run(reads: &impl ReportReads, run: u64) -> PinResult<Value> {
        let row = reads.api(&format!("actions/runs/{run}"))?;
        if positive(&row["id"])? != run || !protected(reads, &row) {
            return Err(format!("invalid protected compiler run {run}").into());
        }
        positive(&row["run_attempt"])?;
        Ok(row)
    }

    fn session(
        reads: &impl ReportReads,
        run: u64,
        expected: Option<u64>,
        row: Value,
    ) -> PinResult<Parent> {
        let attempt = positive(&row["run_attempt"])?;
        let status = row["status"]
            .as_str()
            .ok_or("missing compiler status")?
            .to_owned();
        let conclusion: Option<String> = serde_json::from_value(
            row.get("conclusion")
                .ok_or("missing compiler conclusion")?
                .clone(),
        )?;
        let state = reads.checks(
            "report-session",
            json!([
                run,
                expected.unwrap_or(attempt),
                row["id"],
                attempt,
                status,
                conclusion
            ]),
        )?;
        let live = match state.as_str() {
            Some("active") => true,
            Some("ended" | "changed") => false,
            _ => return Err("invalid compiler session observation".into()),
        };
        Ok(Parent {
            run,
            attempt,
            status,
            conclusion,
            live,
        })
    }

    pub(crate) fn refresh(reads: &impl ReportReads, run: u64, attempt: u64) -> PinResult<Parent> {
        session(reads, run, Some(attempt), read_run(reads, run)?)
    }

    fn source_pin(raw: &[u8], digest: &str) -> PinResult<String> {
        let observed = format!("sha256:{:x}", Sha256::digest(raw));
        if !equal_bytes(observed.as_bytes(), digest.as_bytes()) {
            return Err("compiler source pin differs from its digest".into());
        }
        let archive = ZipArchive::from_slice(raw)?;
        let mut entries = archive.entries();
        let entry = entries.next_entry()?.ok_or("empty compiler source pin")?;
        let member = archive.get_entry(entry.wayfinder())?;
        let local = member.local_header();
        let method = entry.compression_method();
        if !pin_member(
            entry.file_path().as_bytes(),
            local.file_path().as_bytes(),
            entry.uncompressed_size_hint(),
            entries.next_entry()?.is_none(),
            entry.flags().is_encrypted() || local.flags().is_encrypted(),
            method == local.compression_method(),
        ) {
            return Err("invalid compiler source pin archive".into());
        }
        let reader: Box<dyn Read + '_> = match method {
            CompressionMethod::STORE => Box::new(member.data()),
            CompressionMethod::DEFLATE => {
                Box::new(flate2::bufread::DeflateDecoder::new(member.data()))
            }
            _ => return Err("unsupported compiler pin compression".into()),
        };
        // Read one byte past the expected length to reach CRC verification at EOF.
        let mut bytes = Vec::new();
        member
            .verifying_reader(reader)
            .take(42)
            .read_to_end(&mut bytes)?;
        let source = bytes
            .strip_suffix(b"\n")
            .ok_or("missing source pin newline")?;
        if !commit_id(source) {
            return Err("invalid pinned compiler source".into());
        }
        Ok(std::str::from_utf8(source)?.to_owned())
    }

    pub(crate) fn recorded_parent_source(
        reads: &impl ReportReads,
        run: u64,
    ) -> PinResult<Option<String>> {
        let name = format!("generation-pin-{run}");
        let mut pin = None;
        for page in reads.pages(&format!("actions/runs/{run}/artifacts?per_page=100"))? {
            for row in page["artifacts"]
                .as_array()
                .ok_or("missing compiler artifacts")?
            {
                if row["expired"].as_bool().ok_or("missing artifact expiry")?
                    || row["name"].as_str().ok_or("missing artifact name")? != name
                {
                    continue;
                }
                if pin.is_some() {
                    return Err(format!("multiple unexpired pins for compiler run {run}").into());
                }
                pin = Some((
                    positive(&row["id"])?,
                    row["digest"]
                        .as_str()
                        .ok_or("missing pin digest")?
                        .to_owned(),
                ));
            }
        }
        match pin {
            Some((id, digest)) => Ok(Some(source_pin(&reads.artifact(id)?, &digest)?)),
            None => Ok(None),
        }
    }

    pub(crate) fn verify_backfill(
        reads: &impl ReportReads,
        source: &str,
        run: u64,
        attempt: u64,
        row: &Value,
    ) -> PinResult<()> {
        let row_run = row["id"].as_u64().unwrap_or_default();
        let row_attempt = row["run_attempt"].as_u64().unwrap_or_default();
        let valid_source = commit_id(source.as_bytes());
        let protected_origin = protected(reads, row);
        if !backfill_identity(
            run,
            attempt,
            row_run,
            row_attempt,
            protected_origin,
            valid_source,
        ) {
            if !valid_source {
                return Err("invalid compiler source: expected 40 lowercase hex digits".into());
            }
            if !protected_origin {
                return Err("compiler attempt is not from the protected compiler workflow".into());
            }
            return Err(format!(
                "expected positive compiler run {run} and attempt {attempt} matching the recorded row"
            )
            .into());
        }
        let recorded = recorded_parent_source(reads, run)?
            .ok_or_else(|| format!("compiler run {run} has no recorded source pin"))?;
        if !equal_bytes(recorded.as_bytes(), source.as_bytes()) {
            return Err(
                format!("compiler run {run} source pin differs from backfill source").into(),
            );
        }
        Ok(())
    }

    fn jobs(reads: &impl ReportReads, run: u64, attempt: u64) -> PinResult<Vec<Value>> {
        let path = format!("actions/runs/{run}/attempts/{attempt}/jobs?per_page=100");
        reads.pages(&path)
    }

    fn writer_started(reads: &impl ReportReads, run: u64, attempt: u64) -> PinResult<bool> {
        let mut rows = Vec::new();
        for page in jobs(reads, run, attempt)? {
            for job in page["jobs"].as_array().ok_or("missing compiler jobs")? {
                rows.push(json!([
                    job["run_id"],
                    job["run_attempt"],
                    job["name"],
                    job["runner_id"]
                ]));
            }
        }
        reads
            .checks("report-writer", json!([run, attempt, rows]))?
            .as_bool()
            .ok_or_else(|| "invalid compiler writer observation".into())
    }

    fn skipped(reads: &impl ReportReads, run: u64, attempt: u64) -> PinResult<bool> {
        for page in jobs(reads, run, attempt)? {
            for job in page["jobs"].as_array().ok_or("missing compiler jobs")? {
                let recorded = job["steps"].as_array().is_some_and(|steps| {
                    steps.iter().any(|step| {
                        step["name"] == "Record superseded compiler workflow"
                            && step["conclusion"] == "success"
                    })
                });
                if superseded(
                    run,
                    attempt,
                    job["run_id"].as_u64().unwrap_or_default(),
                    job["run_attempt"].as_u64().unwrap_or_default(),
                    job["name"].as_str().unwrap_or_default().as_bytes(),
                    job["conclusion"] == "success",
                    recorded,
                ) {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    enum Writer {
        Admit(String),
        Await,
        Next,
    }

    // A matched pin has already been read and its attempt refreshed. For current
    // selection the phase reader instead requests each observation as needed.
    fn writer_source(
        reads: &impl ReportReads,
        run: u64,
        attempt: u64,
        mut source: Option<String>,
    ) -> PinResult<Writer> {
        let mut pinned = source.as_ref().map(|_| true);
        let mut current = pinned;
        let mut started = None;
        loop {
            let request = json!(["writer", [attempt, pinned, current, started]]);
            let action = reads.checks("report-phase", request)?;
            match action.as_str() {
                Some("pin") if pinned.is_none() && started.is_none() => {
                    source = recorded_parent_source(reads, run)?;
                    pinned = Some(source.is_some());
                }
                Some("session")
                    if current.is_none() && pinned == Some(true) && started.is_none() =>
                {
                    current = Some(refresh(reads, run, attempt)?.live);
                }
                Some("jobs") if started.is_none() => {
                    started = Some(writer_started(reads, run, attempt)?)
                }
                Some("admit") if current == Some(true) && started.is_none() => {
                    return Ok(Writer::Admit(source.ok_or("missing compiler writer pin")?));
                }
                Some("await") if started.is_some() => return Ok(Writer::Await),
                Some("next") if started.is_some() => return Ok(Writer::Next),
                _ => return Err("invalid compiler writer decision".into()),
            }
        }
    }

    fn parent_source(
        reads: &impl ReportReads,
        run: u64,
        attempt: u64,
    ) -> PinResult<Option<String>> {
        loop {
            if let Some(source) = recorded_parent_source(reads, run)? {
                return Ok(Some(source));
            }
            let row = read_run(reads, run)?;
            let finished = parent_finished(
                attempt,
                positive(&row["run_attempt"])?,
                row["status"]
                    .as_str()
                    .ok_or("missing compiler status")?
                    .as_bytes(),
                row["conclusion"].as_str().unwrap_or_default().as_bytes(),
            )
            .ok_or_else(|| format!("compiler parent {run}/{attempt} changed attempt"))?;
            if finished {
                if skipped(reads, run, attempt)? {
                    return Ok(None);
                }
                return Err(format!(
                    "successful compiler parent {run}/{attempt} has no source pin"
                )
                .into());
            }
            let parent = session(reads, run, Some(attempt), row)?;
            if !parent.live {
                return Err(format!(
                    "compiler parent {run}/{attempt} ended with {}",
                    parent.conclusion.unwrap_or(parent.status)
                )
                .into());
            }
            reads.wait();
        }
    }

    pub(crate) fn current(reads: &impl ReportReads) -> PinResult<Option<Selection>> {
        loop {
            let candidates = active_compiler_runs(reads)?;
            if candidates.is_empty() {
                return Ok(None);
            }
            for (run, attempt) in candidates {
                let source = match writer_source(reads, run, attempt, None)? {
                    Writer::Admit(source) => source,
                    Writer::Next => continue,
                    Writer::Await => {
                        let Some(source) = parent_source(reads, run, attempt)? else {
                            // A superseded owner invalidates this entire listing.
                            break;
                        };
                        source
                    }
                };
                return Ok(Some(Selection {
                    source,
                    parent_run: Some(run),
                }));
            }
            reads.wait();
        }
    }

    pub(crate) fn matching(
        reads: &impl ReportReads,
        source: &str,
        saved_run: Option<u64>,
    ) -> PinResult<Option<Parent>> {
        let candidates = active_compiler_runs(reads)?;
        if saved_run == Some(0) {
            return Err("invalid saved compiler run".into());
        }
        let mut seen = HashSet::new();
        let mut ended = None;
        for run in candidates.into_iter().map(|(id, _)| id).chain(saved_run) {
            if !seen.insert(run) {
                continue;
            }
            read_run(reads, run)?;
            let pin = recorded_parent_source(reads, run)?;
            if pin.as_deref() != Some(source) {
                continue;
            }
            // The pin belongs to the run. Only the observation after its download
            // identifies the attempt whose jobs may own the writer.
            let parent = session(reads, run, None, read_run(reads, run)?)?;
            let owns = parent.live
                && !matches!(
                    writer_source(reads, run, parent.attempt, pin)?,
                    Writer::Next
                );
            match choose(parent.live, owns, ended.is_some()) {
                Choice::Select => return Ok(Some(parent)),
                Choice::Remember => ended = Some(parent),
                Choice::Skip => {}
            }
        }
        Ok(ended)
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use crate::compiler_pin::runtime::Reads;
        use std::{cell::RefCell, collections::VecDeque, io::Write, path::Path};

        const SOURCE: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        const START: &str = "2026-10-05T01:00:00Z";
        const REPO: &str = "owner/project";

        #[derive(Default)]
        struct Mock(RefCell<VecDeque<(Value, Value)>>);

        impl Mock {
            fn expect(&self, request: Value, reply: Value) {
                self.0.borrow_mut().push_back((request, reply));
            }

            fn read(&self, request: Value) -> PinResult<Value> {
                let (expected, reply) = self.0.borrow_mut().pop_front().expect("unexpected read");
                assert_eq!(request, expected);
                if reply.is_null() {
                    return Err("read failed".into());
                }
                Ok(reply)
            }

            fn done(&self) {
                assert!(self.0.borrow().is_empty());
            }

            fn listing(&self, running: Value, waiting: Value, observations: Value, order: Value) {
                for (status, rows) in [("in_progress", running), ("waiting", waiting)] {
                    let path = format!(
                        "actions/workflows/cache-release-publish.yml/runs?branch=dev&status={status}&per_page=100"
                    );
                    self.expect(
                        json!(path),
                        json!([{"workflow_runs":[]},{"workflow_runs":rows}]),
                    );
                }
                self.expect(json!(["report-phase", ["current", observations]]), order);
            }

            fn phase(&self, observations: Value, reply: &str) {
                self.expect(
                    json!(["report-phase", ["writer", observations]]),
                    json!(reply),
                );
            }

            fn pin(&self, run: u64) {
                let raw = archive("source", SOURCE);
                let name = format!("generation-pin-{run}");
                self.expect(
                    json!(format!("actions/runs/{run}/artifacts?per_page=100")),
                    json!([
                        {"artifacts":[{"name":name,"expired":true}]},
                        {"artifacts":[{"name":name,"expired":false,"id":73,"digest":digest(&raw)}]}
                    ]),
                );
                self.expect(json!(["artifact", 73]), json!(raw));
            }
        }

        impl Reads for Mock {
            fn api(&self, path: &str) -> PinResult<Value> {
                self.read(json!(path))
            }
            fn pages(&self, path: &str) -> PinResult<Vec<Value>> {
                Ok(serde_json::from_value(self.read(json!(path))?)?)
            }
            fn optional(&self, _: &str) -> PinResult<Option<Value>> {
                unreachable!()
            }
            fn asset(&self, _: u64) -> PinResult<Vec<u8>> {
                unreachable!()
            }
            fn history(&self, _: &str, _: Option<&str>) -> PinResult<Vec<String>> {
                unreachable!()
            }
            fn download(&self, _: &str, _: &str, _: &Path) -> PinResult<()> {
                unreachable!()
            }
        }

        impl ReportReads for Mock {
            fn repository(&self) -> &str {
                REPO
            }
            fn checks(&self, operation: &str, request: Value) -> PinResult<Value> {
                self.read(json!([operation, request]))
            }
            fn artifact(&self, id: u64) -> PinResult<Vec<u8>> {
                Ok(serde_json::from_value(self.read(json!(["artifact", id]))?)?)
            }
            fn wait(&self) {
                self.read(json!("wait")).unwrap();
            }
        }

        fn run(id: u64, attempt: u64, status: &str) -> Value {
            json!({"id":id,"run_attempt":attempt,"status":status,"conclusion":null,
                "path":".github/workflows/cache-release-publish.yml","head_branch":"dev",
                "repository":{"full_name":REPO},"head_repository":{"full_name":REPO},
                "event":"push","run_started_at":START})
        }

        fn archive(name: &str, source: &str) -> Vec<u8> {
            let mut bytes = Vec::new();
            let mut zip = rawzip::ZipArchiveWriter::new(&mut bytes);
            let (mut entry, config) = zip
                .new_file(name)
                .compression_method(CompressionMethod::DEFLATE)
                .start()
                .unwrap();
            let encoder =
                flate2::write::DeflateEncoder::new(&mut entry, flate2::Compression::default());
            let mut writer = config.wrap(encoder);
            writeln!(writer, "{source}").unwrap();
            let (encoder, descriptor) = writer.finish().unwrap();
            encoder.finish().unwrap();
            entry.finish(descriptor).unwrap();
            zip.finish().unwrap();
            bytes
        }

        fn digest(bytes: &[u8]) -> String {
            format!("sha256:{:x}", Sha256::digest(bytes))
        }

        #[test]
        fn backfill_rejects_invalid_attempts_before_listing_pins() {
            let mock = Mock::default();
            let row = run(10, 2, "completed");
            for (id, attempt) in [(0, 2), (10, 0)] {
                let zero = run(id, attempt, "completed");
                assert!(verify_backfill(&mock, SOURCE, id, attempt, &zero).is_err());
            }
            let uppercase = SOURCE.to_uppercase();
            for source in ["", &SOURCE[..39], uppercase.as_str()] {
                assert!(verify_backfill(&mock, source, 10, 2, &row).is_err());
            }
            for (field, value) in [
                ("id", json!(11)),
                ("id", json!("10")),
                ("run_attempt", json!(3)),
                ("run_attempt", json!(2.0)),
                ("run_attempt", Value::Null),
                (
                    "path",
                    json!(".github/workflows/report-release-publish.yml"),
                ),
                ("head_branch", json!("main")),
                ("repository", json!({"full_name":"fork/project"})),
                ("head_repository", json!({"full_name":"fork/project"})),
                ("event", json!("pull_request")),
            ] {
                let mut invalid = row.clone();
                invalid[field] = value;
                assert!(verify_backfill(&mock, SOURCE, 10, 2, &invalid).is_err());
            }
            mock.done();
        }

        #[test]
        fn backfill_uses_the_run_pin_without_refreshing_a_failed_attempt() {
            let mock = Mock::default();
            let mut row = run(10, 2, "completed");
            row["conclusion"] = json!("failure");
            for event in ["push", "schedule", "workflow_dispatch"] {
                row["event"] = json!(event);
                if event == "workflow_dispatch" {
                    for (actor, trigger) in [("other", "loning"), ("loning", "other")] {
                        row["actor"] = json!({"login":actor});
                        row["triggering_actor"] = json!({"login":trigger});
                        assert!(verify_backfill(&mock, SOURCE, 10, 2, &row).is_err());
                    }
                    row["actor"] = json!({"login":"loning"});
                    row["triggering_actor"] = json!({"login":"loning"});
                }
                mock.pin(10);
                verify_backfill(&mock, SOURCE, 10, 2, &row).unwrap();
                mock.done();
            }
        }

        #[test]
        fn backfill_requires_one_live_pin_with_the_exact_source() {
            let mock = Mock::default();
            let row = run(10, 1, "in_progress");
            let path = json!("actions/runs/10/artifacts?per_page=100");
            let expired = json!({"name":"generation-pin-10","expired":true});
            let other = json!({"name":"generation-pin-11","expired":false});
            mock.expect(path.clone(), json!([{"artifacts":[expired, other]}]));
            let error = verify_backfill(&mock, SOURCE, 10, 1, &row).unwrap_err();
            assert!(error.to_string().contains("no recorded source pin"));
            let item = json!({"name":"generation-pin-10","expired":false,
                "id":73,"digest":digest(b"bad")});
            mock.expect(path, json!([{"artifacts":[item]}, {"artifacts":[item]}]));
            let error = verify_backfill(&mock, SOURCE, 10, 1, &row).unwrap_err();
            assert!(error.to_string().contains("multiple unexpired pins"));
            mock.pin(10);
            let different = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab";
            let error = verify_backfill(&mock, different, 10, 1, &row).unwrap_err();
            assert!(error.to_string().contains("source pin differs"));
            mock.done();
        }

        #[test]
        fn backfill_retries_the_same_attempt_after_pin_read_failures() {
            let mock = Mock::default();
            let row = run(10, 3, "completed");
            let path = json!("actions/runs/10/artifacts?per_page=100");
            mock.expect(path.clone(), Value::Null);
            let error = verify_backfill(&mock, SOURCE, 10, 3, &row).unwrap_err();
            assert_eq!(error.to_string(), "read failed");
            let raw = archive("source", SOURCE);
            for (reply, reason) in [(Value::Null, "read failed"), (json!([0]), "digest")] {
                mock.expect(
                    path.clone(),
                    json!([{"artifacts":[{"name":"generation-pin-10","expired":false,
                        "id":73,"digest":digest(&raw)}]}]),
                );
                mock.expect(json!(["artifact", 73]), reply);
                let error = verify_backfill(&mock, SOURCE, 10, 3, &row).unwrap_err();
                assert!(error.to_string().contains(reason));
                mock.done();
            }
            mock.pin(10);
            verify_backfill(&mock, SOURCE, 10, 3, &row).unwrap();
            mock.done();
        }

        #[test]
        fn retry_without_a_writer_yields_to_the_pinned_first_attempt() {
            let mock = Mock::default();
            let mut manual = run(10, 1, "in_progress");
            manual["event"] = json!("workflow_dispatch");
            manual["actor"] = json!({"login":"loning"});
            manual["triggering_actor"] = json!({"login":"loning"});
            let mut other = manual.clone();
            other["triggering_actor"]["login"] = json!("other");
            let mut fork = run(12, 1, "in_progress");
            fork["head_repository"]["full_name"] = json!("fork/project");
            mock.listing(
                json!([fork, other, manual]),
                json!([run(11, 2, "waiting")]),
                json!([[START, 10, 1], [START, 11, 2]]),
                json!([1, 0]),
            );
            mock.phase(json!([2, null, null, null]), "jobs");
            mock.expect(
                json!("actions/runs/11/attempts/2/jobs?per_page=100"),
                json!([
                    {"jobs":[{"run_id":11,"run_attempt":1,"name":"pin","runner_id":4}]},
                    {"jobs":[{"run_id":11,"run_attempt":2,"name":"publish / plan"}]}
                ]),
            );
            mock.expect(
                json!([
                    "report-writer",
                    [11, 2, [[11, 1, "pin", 4], [11, 2, "publish / plan", null]]]
                ]),
                json!(false),
            );
            mock.phase(json!([2, null, null, false]), "next");
            mock.phase(json!([1, null, null, null]), "pin");
            mock.pin(10);
            mock.phase(json!([1, true, null, null]), "session");
            mock.expect(json!("actions/runs/10"), manual);
            mock.expect(
                json!(["report-session", [10, 1, 10, 1, "in_progress", null]]),
                json!("active"),
            );
            mock.phase(json!([1, true, true, null]), "admit");
            let selected = current(&mock).unwrap().unwrap();
            assert_eq!(selected.source, SOURCE);
            assert_eq!(selected.parent_run, Some(10));
            mock.done();
        }

        #[test]
        fn refreshed_attempt_needs_its_own_writer_and_jobs_errors_propagate() {
            let mock = Mock::default();
            for started in [None, Some(false), Some(true)] {
                let first = run(10, 1, "in_progress");
                mock.listing(
                    json!([first]),
                    json!([]),
                    json!([[START, 10, 1]]),
                    json!([0]),
                );
                mock.expect(json!("actions/runs/10"), first);
                mock.pin(10);
                mock.expect(json!("actions/runs/10"), run(10, 2, "in_progress"));
                mock.expect(
                    json!(["report-session", [10, 2, 10, 2, "in_progress", null]]),
                    json!("active"),
                );
                mock.phase(json!([2, true, true, null]), "jobs");
                let path = json!("actions/runs/10/attempts/2/jobs?per_page=100");
                let Some(owns) = started else {
                    mock.expect(path, Value::Null);
                    assert!(matching(&mock, SOURCE, Some(10)).is_err());
                    mock.done();
                    continue;
                };
                let runner = u64::from(owns);
                mock.expect(path, json!([{"jobs":[{"run_id":10,"run_attempt":2,"name":"pin","runner_id":runner}]}]));
                mock.expect(
                    json!(["report-writer", [10, 2, [[10, 2, "pin", runner]]]]),
                    json!(owns),
                );
                mock.phase(
                    json!([2, true, true, owns]),
                    if owns { "await" } else { "next" },
                );
                let parent = matching(&mock, SOURCE, Some(10)).unwrap();
                assert_eq!(
                    parent.map(|p| (p.run, p.attempt, p.live)),
                    owns.then_some((10, 2, true))
                );
                mock.done();
            }
        }

        #[test]
        fn saved_run_recovers_a_failed_attempt_without_a_live_listing() {
            let mock = Mock::default();
            mock.listing(json!([]), json!([]), json!([]), json!("published"));
            let mut row = run(10, 3, "completed");
            row["conclusion"] = json!("failure");
            mock.expect(json!("actions/runs/10"), row.clone());
            mock.pin(10);
            mock.expect(json!("actions/runs/10"), row);
            mock.expect(
                json!(["report-session", [10, 3, 10, 3, "completed", "failure"]]),
                json!("ended"),
            );
            let parent = matching(&mock, SOURCE, Some(10)).unwrap().unwrap();
            assert_eq!((parent.run, parent.attempt, parent.live), (10, 3, false));
            assert_eq!(parent.conclusion.as_deref(), Some("failure"));
            mock.done();
        }

        #[test]
        fn only_a_confirmed_skip_restarts_the_entire_listing() {
            let mock = Mock::default();
            for attempt in [1, 2] {
                mock.listing(
                    json!([run(10, 1, "in_progress"), run(11, 2, "in_progress")]),
                    json!([]),
                    json!([[START, 10, 1], [START, 11, 2]]),
                    json!([1, 0]),
                );
                mock.phase(json!([2, null, null, null]), "jobs");
                let jobs = json!("actions/runs/11/attempts/2/jobs?per_page=100");
                mock.expect(
                    jobs.clone(),
                    json!([{"jobs":[{"run_id":11,"run_attempt":2,"name":"pin","runner_id":1}]}]),
                );
                mock.expect(
                    json!(["report-writer", [11, 2, [[11, 2, "pin", 1]]]]),
                    json!(true),
                );
                mock.phase(json!([2, null, null, true]), "await");
                mock.expect(
                    json!("actions/runs/11/artifacts?per_page=100"),
                    json!([{"artifacts":[]}]),
                );
                let mut row = run(11, 2, "completed");
                row["conclusion"] = json!("success");
                mock.expect(json!("actions/runs/11"), row);
                mock.expect(jobs, json!([{"jobs":[{"name":"publish / pin","run_id":11,"run_attempt":attempt,
                    "conclusion":"success","steps":[{"name":"Record superseded compiler workflow","conclusion":"success"}]}]}]));
                if attempt == 1 {
                    assert!(current(&mock).is_err());
                } else {
                    mock.expect(json!("wait"), json!(true));
                    mock.listing(json!([]), json!([]), json!([]), json!("published"));
                    assert!(current(&mock).unwrap().is_none());
                }
                mock.done();
            }
        }

        #[test]
        fn waiting_for_a_pin_stops_on_attempt_change_and_accepts_a_late_upload() {
            let mock = Mock::default();
            for attempt in [3, 2] {
                mock.expect(
                    json!("actions/runs/10/artifacts?per_page=100"),
                    json!([{"artifacts":[]}]),
                );
                mock.expect(json!("actions/runs/10"), run(10, attempt, "in_progress"));
                if attempt == 3 {
                    assert!(parent_source(&mock, 10, 2).is_err());
                } else {
                    mock.expect(
                        json!(["report-session", [10, 2, 10, 2, "in_progress", null]]),
                        json!("active"),
                    );
                    mock.expect(json!("wait"), json!(true));
                    mock.pin(10);
                    assert_eq!(
                        parent_source(&mock, 10, 2).unwrap().as_deref(),
                        Some(SOURCE)
                    );
                }
                mock.done();
            }
        }

        #[test]
        fn failed_or_invalid_order_cannot_fall_back_to_publication() {
            let mock = Mock::default();
            for order in [Value::Null, json!("published"), json!([0, 0])] {
                mock.listing(
                    json!([run(10, 1, "in_progress"), run(11, 2, "in_progress")]),
                    json!([]),
                    json!([[START, 10, 1], [START, 11, 2]]),
                    order,
                );
                assert!(current(&mock).is_err());
                mock.done();
            }
        }

        #[test]
        fn corrupted_pins_never_supply_a_source() {
            let mock = Mock::default();
            let item = json!({"name":"generation-pin-10","expired":false,"id":73,"digest":digest(b"changed")});
            mock.expect(
                json!("actions/runs/10/artifacts?per_page=100"),
                json!([{"artifacts":[item]}, {"artifacts":[item]}]),
            );
            assert!(recorded_parent_source(&mock, 10).is_err());
            mock.done();
            let raw = archive("source", SOURCE);
            assert!(source_pin(&raw, &digest(b"changed")).is_err());
            for bad in [
                archive("other", SOURCE),
                archive("source", &SOURCE.to_uppercase()),
                archive("source", "short"),
            ] {
                assert!(source_pin(&bad, &digest(&bad)).is_err());
            }
            assert_eq!(source_pin(&raw, &digest(&raw)).unwrap(), SOURCE);
        }
    }
}
