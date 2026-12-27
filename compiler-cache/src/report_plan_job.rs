//! Resolve the effective compiler plan for one observed Report session.
pub(crate) mod runtime {
    use crate::publication_policy::{equal_bytes, lowercase_hex};
    #[cfg(verus_keep_ghost)]
    use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};
    #[cfg(not(verus_keep_ghost))]
    use {
        crate::{
            compiler_pin::runtime::PinResult, pin_transport::runtime::http_status,
            report_pin::runtime::ReportReads,
        },
        serde_json::{Value, json},
        time::{OffsetDateTime, format_description::well_known::Rfc3339},
    };

    #[cfg_attr(
        not(verus_keep_ghost),
        derive(serde::Serialize, serde::Deserialize, Clone, Debug, Eq, PartialEq)
    )]
    #[cfg_attr(not(verus_keep_ghost), serde(deny_unknown_fields))]
    pub(crate) struct Session {
        pub run: u64,
        pub attempt: u64,
        pub artifact_id: u64,
        pub digest: String,
    }

    // Only these HTTP failures on the latest listing permit a history read.
    #[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
        match pages {
            Ok(rows) => result == Ok::<Option<T>, E>(Some(rows)),
            Err(e) => if status == Some(500u16) || status == Some(502u16)
                || status == Some(503u16) || status == Some(504u16) {
                result == Ok::<Option<T>, E>(None)
            } else { result == Err::<Option<T>, E>(e) },
        },
    ))]
    fn latest<T, E>(pages: Result<T, E>, status: Option<u16>) -> Result<Option<T>, E> {
        match pages {
            Ok(rows) => Ok(Some(rows)),
            Err(_) if matches!(status, Some(500 | 502 | 503 | 504)) => Ok(None),
            Err(e) => Err(e),
        }
    }

    // The reader indexes the complete listing, including non-plan jobs.
    #[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
        if reply@ == "wait".spec_bytes() {
            result == Ok::<Option<&T>, &str>(None)
        } else if reply@.len() == 0 && index is Some && index->Some_0 < jobs.len() {
            result == Ok::<Option<&T>, &str>(Some(&jobs@[index->Some_0 as int]))
        } else {
            result is Err
        },
    ))]
    fn selected<'a, T>(
        jobs: &'a [T],
        reply: &[u8],
        index: Option<usize>,
    ) -> Result<Option<&'a T>, &'static str> {
        if equal_bytes(reply, "wait".as_bytes()) {
            return Ok(None);
        }
        match index {
            Some(i) if reply.is_empty() && i < jobs.len() => Ok(Some(&jobs[i])),
            _ if equal_bytes(reply, "ambiguous".as_bytes()) => {
                Err("expected a single effective compiler plan job")
            }
            _ => Err("invalid compiler job selection, different run or later attempt"),
        }
    }

    #[cfg(verus_keep_ghost)]
    verus! {
        spec fn digest_format(digest: String) -> bool {
            let bytes = vstd::utf8::encode_utf8(digest@);
            &&& bytes.len() == 71
            &&& bytes.subrange(0, 7) == "sha256:".spec_bytes()
            &&& { let hex = bytes.subrange(7, 71);
                forall|i: int| 0 <= i < 64 ==>
                    (('0' as u8) <= (#[trigger] hex[i]) <= ('9' as u8)
                     || ('a' as u8) <= hex[i] <= ('f' as u8)) }
        }
    }

    // An inherited plan belongs to the current consuming attempt.
    #[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
        if reply@ == "wait".spec_bytes() {
            result == Ok::<Option<Session>, &str>(None)
        } else if reply@.len() == 0 && id is Some && id->Some_0 > 0
            && digest is Some && digest_format(digest->Some_0) {
            result == Ok::<Option<Session>, &str>(Some(Session {
                run, attempt, artifact_id: id->Some_0, digest: digest->Some_0,
            }))
        } else {
            result is Err
        },
    ))]
    fn bind(
        run: u64,
        attempt: u64,
        reply: &[u8],
        id: Option<u64>,
        digest: Option<String>,
    ) -> Result<Option<Session>, &'static str> {
        if equal_bytes(reply, "wait".as_bytes()) {
            return Ok(None);
        }
        if let (Some(artifact_id), Some(digest)) = (id, digest) {
            let bytes = digest.as_str().as_bytes();
            if reply.is_empty()
                && artifact_id > 0
                && bytes.len() == 71
                && equal_bytes(&bytes[0..7], "sha256:".as_bytes())
                && lowercase_hex(&bytes[7..71], 64)
            {
                return Ok(Some(Session {
                    run,
                    attempt,
                    artifact_id,
                    digest,
                }));
            }
        }
        Err("invalid compiler artifact for the effective plan job")
    }

    // Only a completed listing can describe a superseded attempt.
    // A failure on any page must reach the coordinator's retry policy.
    #[cfg(not(verus_keep_ghost))]
    #[derive(Debug)]
    pub(crate) struct ListingFailure(Box<dyn std::error::Error>);

    #[cfg(not(verus_keep_ghost))]
    impl std::fmt::Display for ListingFailure {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            self.0.fmt(f)
        }
    }

    #[cfg(not(verus_keep_ghost))]
    impl std::error::Error for ListingFailure {}

    #[cfg(not(verus_keep_ghost))]
    fn timestamp_us(value: &Value) -> PinResult<i64> {
        let time = OffsetDateTime::parse(
            value.as_str().ok_or("missing compiler timestamp")?,
            &Rfc3339,
        )?;
        Ok(time.unix_timestamp_nanos().div_euclid(1_000).try_into()?)
    }

    #[cfg(not(verus_keep_ghost))]
    fn plan_window(
        reads: &impl ReportReads,
        run: u64,
        attempt: u64,
        latest: Option<Vec<Value>>,
    ) -> PinResult<Option<(i64, i64)>> {
        let (history, pages) = match latest {
            Some(pages) => (false, pages),
            None => (
                true,
                reads
                    .pages(&format!("actions/runs/{run}/jobs?filter=all&per_page=20"))
                    .map_err(ListingFailure)?,
            ),
        };
        let mut jobs = Vec::new();
        let mut rows = Vec::new();
        for page in &pages {
            for job in page["jobs"].as_array().ok_or("missing compiler jobs")? {
                jobs.push(job);
                rows.push(json!([
                    job.get("name").ok_or("missing job name")?,
                    job.get("run_id").ok_or("missing job run")?,
                    job.get("run_attempt").ok_or("missing job attempt")?,
                    job["conclusion"],
                    job["status"]
                ]));
            }
        }
        let reply = reads.checks("report-plan-job", json!([run, attempt, history, rows]))?;
        let index = reply.as_u64().and_then(|n| usize::try_from(n).ok());
        let Some(job) = selected(&jobs, reply.as_str().unwrap_or_default().as_bytes(), index)?
        else {
            return Ok(None);
        };
        Ok(Some((
            timestamp_us(&job["started_at"])?,
            timestamp_us(&job["completed_at"])?,
        )))
    }

    #[cfg(not(verus_keep_ghost))]
    pub(crate) fn effective(
        reads: &impl ReportReads,
        run: u64,
        attempt: u64,
    ) -> PinResult<Option<Session>> {
        let pages = reads.pages(&format!(
            "actions/runs/{run}/jobs?filter=latest&per_page=100"
        ));
        let status = pages.as_ref().err().and_then(|e| http_status(e.as_ref()));
        let Some((start, end)) = plan_window(
            reads,
            run,
            attempt,
            latest(pages, status).map_err(ListingFailure)?,
        )?
        else {
            return Ok(None);
        };
        let name = format!("module-plan-{run}");
        let mut candidates = Vec::new();
        for page in reads
            .pages(&format!("actions/runs/{run}/artifacts?per_page=100"))
            .map_err(ListingFailure)?
        {
            for row in page["artifacts"]
                .as_array()
                .ok_or("missing compiler artifacts")?
            {
                if row["name"].as_str().ok_or("missing artifact name")? == name {
                    candidates.push(json!({
                        "name": name,
                        "id": row.get("id").ok_or("missing artifact ID")?,
                        "digest": row["digest"],
                        "expired": row.get("expired").ok_or("missing artifact expiry")?,
                        "created": timestamp_us(&row["created_at"])?,
                    }));
                }
            }
        }
        let reply = reads.checks("report-plan-artifact", json!([run, start, end, candidates]))?;
        Ok(bind(
            run,
            attempt,
            reply.as_str().unwrap_or_default().as_bytes(),
            reply["artifact_id"].as_u64(),
            reply["digest"].as_str().map(str::to_owned),
        )?)
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use crate::compiler_pin::runtime::Reads;
        use std::{cell::RefCell, collections::VecDeque, path::Path};

        const LATEST: &str = "actions/runs/42/jobs?filter=latest&per_page=100";
        const ALL: &str = "actions/runs/42/jobs?filter=all&per_page=20";
        const ARTIFACTS: &str = "actions/runs/42/artifacts?per_page=100";

        #[derive(Default)]
        struct Mock(RefCell<VecDeque<(Value, PinResult<Value>)>>);

        impl Mock {
            fn expect(&self, request: Value, reply: PinResult<Value>) {
                self.0.borrow_mut().push_back((request, reply));
            }

            fn read(&self, request: Value) -> PinResult<Value> {
                let (expected, reply) = self.0.borrow_mut().pop_front().expect("unexpected read");
                assert_eq!(request, expected);
                reply
            }

            fn done(&self) {
                assert!(self.0.borrow().is_empty());
            }

            fn jobs(&self, history: bool, reply: PinResult<Value>) {
                self.expect(json!(if history { ALL } else { LATEST }), Ok(json!([
                    {"jobs":[{"name":"publish / coordinate", "run_id":42, "run_attempt":2,
                              "status":"in_progress"}]},
                    {"jobs":[{"name":"publish / plan", "run_id":42, "run_attempt":1,
                              "conclusion":"success", "started_at":"1970-01-01T00:00:01.000001Z",
                              "completed_at":"1970-01-01T01:00:02+01:00"}]}
                ])));
                self.expect(
                    json!([
                        "report-plan-job",
                        [
                            42,
                            2,
                            history,
                            [
                                ["publish / coordinate", 42, 2, null, "in_progress"],
                                ["publish / plan", 42, 1, "success", null]
                            ]
                        ]
                    ]),
                    reply,
                );
            }
        }

        impl Reads for Mock {
            fn pages(&self, path: &str) -> PinResult<Vec<Value>> {
                Ok(serde_json::from_value(self.read(json!(path))?)?)
            }
            fn api(&self, _: &str) -> PinResult<Value> {
                unreachable!()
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
            fn checks(&self, op: &str, request: Value) -> PinResult<Value> {
                self.read(json!([op, request]))
            }
            fn repository(&self) -> &str {
                unreachable!()
            }
            fn artifact(&self, _: u64) -> PinResult<Vec<u8>> {
                unreachable!()
            }
            fn wait(&self) {
                unreachable!()
            }
        }

        #[test]
        fn only_typed_latest_failures_enable_one_history_listing() -> PinResult<()> {
            let mock = Mock::default();
            mock.expect(json!(LATEST), Err("unrelated error (HTTP 502)".into()));
            assert_eq!(
                effective(&mock, 42, 2).unwrap_err().to_string(),
                "unrelated error (HTTP 502)"
            );
            for code in [None, Some(403), Some(404), Some(429), Some(501), Some(505)] {
                assert_eq!(latest::<(), _>(Err("failed"), code), Err("failed"));
            }
            for code in [500, 502, 503, 504] {
                mock.jobs(true, Ok(json!(1)));
                let pages = latest(Err("failed"), Some(code))?;
                assert_eq!(
                    plan_window(&mock, 42, 2, pages)?,
                    Some((1_000_001, 2_000_000))
                );
            }
            mock.expect(json!(ALL), Err("history failed".into()));
            assert_eq!(
                plan_window(&mock, 42, 2, None).unwrap_err().to_string(),
                "history failed"
            );
            mock.done();
            Ok(())
        }

        #[test]
        fn job_wait_or_rejection_never_requests_artifacts() -> PinResult<()> {
            let mock = Mock::default();
            mock.jobs(false, Ok(json!("wait")));
            assert_eq!(effective(&mock, 42, 2)?, None);
            for reply in [
                json!("ambiguous"),
                json!("invalid"),
                json!(false),
                json!(-1),
                json!(1.0),
                json!(2),
                json!(null),
            ] {
                mock.jobs(false, Ok(reply));
                assert!(effective(&mock, 42, 2).is_err());
            }
            mock.jobs(false, Err("reader failed".into()));
            assert_eq!(
                effective(&mock, 42, 2).unwrap_err().to_string(),
                "reader failed"
            );
            mock.done();
            Ok(())
        }

        #[test]
        fn inherited_plan_uses_the_observed_attempt_and_utc_microseconds() -> PinResult<()> {
            let mock = Mock::default();
            let digest = format!("sha256:{}", "d".repeat(64));
            mock.jobs(false, Ok(json!(1)));
            mock.expect(json!(ARTIFACTS), Ok(json!([
                {"artifacts":[{"name":"module-plan-43"}]},
                {"artifacts":[{"name":"module-plan-42","id":17,"digest":digest,
                               "expired":false,"created_at":"1969-12-31T19:00:01.123456789-05:00"}]}
            ])));
            mock.expect(json!(["report-plan-artifact",[42,1_000_001,2_000_000,[
                {"name":"module-plan-42","id":17,"digest":digest,"expired":false,"created":1_123_456}
            ]]]), Ok(json!({"artifact_id":17,"digest":digest})));
            let session = effective(&mock, 42, 2)?.unwrap();
            assert_eq!(
                session,
                Session {
                    run: 42,
                    attempt: 2,
                    artifact_id: 17,
                    digest
                }
            );
            let mut wire = serde_json::to_value(&session)?;
            assert_eq!(serde_json::from_value::<Session>(wire.clone())?, session);
            wire["extra"] = json!(false);
            assert!(serde_json::from_value::<Session>(wire).is_err());
            mock.done();
            Ok(())
        }

        #[test]
        fn incomplete_pages_and_invalid_timestamps_do_not_become_waits() {
            let mock = Mock::default();
            for pages in [
                json!([{"jobs":[]},{}]),
                json!([{"jobs":[{"name":"publish / plan","run_id":42}]}]),
            ] {
                mock.expect(json!(LATEST), Ok(pages));
                assert!(effective(&mock, 42, 2).is_err());
            }
            for pages in [
                json!([{"artifacts":[]},{}]),
                json!([{"artifacts":[{"name":"module-plan-42","id":7,"expired":false,
                                       "created_at":"invalid"}]}]),
            ] {
                mock.jobs(false, Ok(json!(1)));
                mock.expect(json!(ARTIFACTS), Ok(pages));
                assert!(effective(&mock, 42, 2).is_err());
            }
            mock.done();
        }

        #[test]
        fn artifact_wait_is_distinct_from_invalid_metadata_and_reader_failure() -> PinResult<()> {
            let mock = Mock::default();
            mock.jobs(false, Ok(json!(1)));
            mock.expect(json!(ARTIFACTS), Ok(json!([{"artifacts":[]}])));
            mock.expect(
                json!(["report-plan-artifact", [42, 1_000_001, 2_000_000, []]]),
                Ok(json!("wait")),
            );
            assert_eq!(effective(&mock, 42, 2)?, None);
            for reply in [
                Ok(json!(true)),
                Ok(json!({"artifact_id":7})),
                Ok(json!({"artifact_id":7,"digest":"bad"})),
                Err("rejected".into()),
            ] {
                mock.jobs(false, Ok(json!(1)));
                mock.expect(json!(ARTIFACTS), Ok(json!([{"artifacts":[
                    {"name":"module-plan-42","id":7,"expired":true,"created_at":"1970-01-01T00:00:02Z"}
                ]}])));
                mock.expect(json!(["report-plan-artifact",[42,1_000_001,2_000_000,[
                    {"name":"module-plan-42","id":7,"expired":true,"digest":null,"created":2_000_000}
                ]]]), reply);
                assert!(effective(&mock, 42, 2).is_err());
            }
            mock.done();
            Ok(())
        }
    }
}
