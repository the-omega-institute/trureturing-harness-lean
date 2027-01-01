//! Bind each Report worker parent observation to its protected assignment.
use crate::publication_policy::{equal_bytes, joined};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures valid == {
    let prefix = "lean-modules-".spec_bytes();
    requested.0 > 0 && requested.1 > 0 && requested == parent
        && match recheck {
            None => true,
            Some(status) => role@ == "publish".spec_bytes() && status@.len() > 0
                && status@ != "success".spec_bytes()
                && status@ != "published".spec_bytes(),
        }
        && version@.len() == prefix.len() + source@.len()
        && version@.subrange(0, prefix.len() as int) == prefix
        && version@.subrange(prefix.len() as int, version@.len() as int) == source@
}))]
fn bound(
    parent: (u64, u64),
    requested: (u64, u64),
    role: &[u8],
    source: &[u8],
    version: &[u8],
    recheck: Option<&[u8]>,
) -> bool {
    requested.0 > 0
        && requested.1 > 0
        && requested.0 == parent.0
        && requested.1 == parent.1
        && match recheck {
            None => true,
            Some(status) => {
                equal_bytes(role, "publish".as_bytes())
                    && !status.is_empty()
                    && !equal_bytes(status, "success".as_bytes())
                    && !equal_bytes(status, "published".as_bytes())
            }
        }
        && joined(version, "lean-modules-".as_bytes(), source)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{parent, run};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::super::{
        base::Reader, evidence::Result, inherit, listing_session::remaining, request::publisher,
        worker_parent,
    };
    use crate::{operation_budget, poll, unique_json};
    use serde::Deserialize;
    use serde_json::Value;
    use std::{
        env,
        io::{self, BufRead, Write},
        num::NonZeroU64,
        time::{Duration, Instant},
    };

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Query {
        deadline_ns: u64,
        version: String,
        run: u64,
        attempt: u64,
        // Require an explicit null for an ordinary observation.
        #[serde(deserialize_with = "Deserialize::deserialize")]
        recheck: Option<String>,
    }

    struct Binding<'a> {
        role: &'a str,
        source: &'a str,
        parent: (u64, u64),
    }

    fn serve(
        input: impl BufRead,
        mut out: impl Write,
        binding: Binding<'_>,
        cap: u64,
        mut clock: impl FnMut() -> Result<(Instant, u64)>,
        mut observe: impl FnMut(Instant, &Query) -> Result<Value>,
    ) -> Result<()> {
        for line in input.lines() {
            let value = unique_json::decode(line?.as_bytes())?;
            if !value.is_object() {
                return Err("expected a Report worker parent request object".into());
            }
            let query: Query = serde_json::from_value(value)?;
            if !super::bound(
                binding.parent,
                (query.run, query.attempt),
                binding.role.as_bytes(),
                binding.source.as_bytes(),
                query.version.as_bytes(),
                query.recheck.as_deref().map(str::as_bytes),
            ) {
                return Err(
                    "Report worker parent request differs from its protected assignment".into(),
                );
            }
            let (start, now) = clock()?;
            let ns = remaining(now, query.deadline_ns, cap)
                .ok_or("Release operation deadline exhausted")?;
            let reply = observe(start + Duration::from_nanos(ns), &query)?;
            serde_json::to_writer(&mut out, &reply)?;
            writeln!(out)?;
            out.flush()?;
        }
        Ok(())
    }

    pub(crate) fn parent() -> Result<(u64, u64)> {
        Ok((
            env::var("PARENT_RUN")?.parse::<NonZeroU64>()?.get(),
            env::var("PARENT_ATTEMPT")?.parse::<NonZeroU64>()?.get(),
        ))
    }

    pub(crate) fn run() -> Result<()> {
        let get = |name: &str| env::var(name).unwrap_or_default();
        let role = get("INPUT_OPERATION");
        let source = get("SOURCE");
        let allowed = poll::authorized(
            publisher(&get, &get("GITHUB_EVENT_NAME")),
            source.as_bytes(),
        );
        if !inherit::worker(allowed, role.as_bytes()) {
            return Err("Report parent reads require a protected publish or reuse worker".into());
        }
        let parent = parent()?;
        let timeout = env::var_os("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS");
        let seconds =
            operation_budget::operation_timeout(timeout.as_ref().map(|s| s.as_encoded_bytes()))
                .ok_or("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS must be 1..21600")?;
        let mut reader = None;
        serve(
            io::stdin().lock(),
            io::stdout().lock(),
            Binding {
                role: &role,
                source: &source,
                parent,
            },
            u64::from(seconds) * 1_000_000_000,
            || Ok((Instant::now(), poll::monotonic_ns()?)),
            |deadline, query| {
                let reader = Reader::for_worker(&mut reader, deadline)?;
                let record = reader.worker_parent(query.run)?;
                worker_parent::decide(
                    &record,
                    query.run,
                    query.attempt,
                    query.recheck.as_deref(),
                    || reader.worker_published(&query.version),
                )
            },
        )
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use serde_json::json;

        const SOURCE: &str = "0123456789abcdef0123456789abcdef01234567";

        fn binding(role: &str) -> Binding<'_> {
            Binding {
                role,
                source: SOURCE,
                parent: (71, 2),
            }
        }

        fn query(deadline_ns: u64, recheck: Value) -> Value {
            json!({"deadline_ns": deadline_ns, "version": format!("lean-modules-{SOURCE}"),
                "run": 71, "attempt": 2, "recheck": recheck})
        }

        #[test]
        fn refreshes_the_budget_for_each_publish_observation() -> Result<()> {
            let failed = json!({
                "id": 71, "run_attempt": 2,
                "path": ".github/workflows/cache-release-publish.yml",
                "repository": {"full_name": "the-omega-institute/trureturing"},
                "head_repository": {"full_name": "the-omega-institute/trureturing"},
                "head_branch": "dev", "event": "schedule",
                "status": "completed", "conclusion": "failure"
            });
            let input = format!(
                "{}\n{}\n",
                query(150, Value::Null),
                query(150, json!("failure"))
            );
            let mut out = Vec::new();
            let start = Instant::now();
            let mut times = [100, 120].into_iter();
            let mut observed = Vec::new();
            serve(
                input.as_bytes(),
                &mut out,
                binding("publish"),
                40,
                || Ok((start, times.next().unwrap())),
                |deadline, request| {
                    observed.push((deadline.duration_since(start), request.recheck.clone()));
                    worker_parent::decide(
                        &failed,
                        request.run,
                        request.attempt,
                        request.recheck.as_deref(),
                        || panic!("a terminal parent must not read compiler publication"),
                    )
                },
            )?;
            assert_eq!(
                observed,
                [
                    (Duration::from_nanos(40), None),
                    (Duration::from_nanos(30), Some("failure".to_owned()))
                ]
            );
            let replies = String::from_utf8(out)?;
            let replies = replies
                .lines()
                .map(serde_json::from_str)
                .collect::<serde_json::Result<Vec<Value>>>()?;
            assert_eq!(
                replies,
                [
                    json!({"action":"continue", "recheck":"failure"}),
                    json!({"action":"verified"})
                ]
            );
            Ok(())
        }

        #[test]
        fn rejects_malformed_or_unbound_requests_before_observation() {
            for status in ["", "success", "published"] {
                let request = query(150, json!(status)).to_string();
                let mut out = Vec::new();
                let result = serve(
                    request.as_bytes(),
                    &mut out,
                    binding("publish"),
                    40,
                    || panic!("invalid checkpoint reached the budget"),
                    |_, _| panic!("invalid checkpoint reached the reader"),
                );
                assert!(result.is_err(), "accepted {request}");
                assert!(out.is_empty());
            }
            let valid = query(150, Value::Null);
            let mut missing = valid.clone();
            missing.as_object_mut().unwrap().remove("recheck");
            let duplicate = valid
                .to_string()
                .replacen("\"run\":71", "\"run\":71,\"run\":71", 1);
            let mut invalid = vec![
                missing.to_string(),
                duplicate,
                "null".to_owned(),
                "[]".to_owned(),
            ];
            for (field, value) in [
                ("run", json!(0)),
                ("attempt", json!(0)),
                ("run", json!(72)),
                ("attempt", json!(3)),
                ("deadline_ns", json!(-1)),
                ("deadline_ns", json!("150")),
                ("version", json!(format!("lean-modules-{SOURCE}-report"))),
                ("version", json!(format!("lean-modules-{}", "f".repeat(40)))),
                ("recheck", json!(false)),
                ("recheck", json!("failure")),
                ("extra", Value::Null),
            ] {
                let mut request = valid.clone();
                request[field] = value;
                invalid.push(request.to_string());
            }
            for request in invalid {
                let mut out = Vec::new();
                let result = serve(
                    request.as_bytes(),
                    &mut out,
                    binding("reuse"),
                    40,
                    || panic!("invalid request reached the budget"),
                    |_, _| panic!("invalid request reached the reader"),
                );
                assert!(result.is_err(), "accepted {request}");
                assert!(out.is_empty());
            }
        }

        #[test]
        fn expired_or_failed_reads_stop_without_replying_to_the_row() -> Result<()> {
            for (deadline, error, reads) in [
                (100, "Release operation deadline exhausted", 1),
                (150, "compiler parent read interrupted", 2),
            ] {
                let input = format!(
                    "{}\n{}\n{}\n",
                    query(150, Value::Null),
                    query(deadline, Value::Null),
                    query(200, Value::Null)
                );
                let mut out = Vec::new();
                let start = Instant::now();
                let mut seen = 0;
                let actual = serve(
                    input.as_bytes(),
                    &mut out,
                    binding("reuse"),
                    40,
                    || Ok((start, 100)),
                    |_, _| {
                        seen += 1;
                        match seen {
                            1 => Ok(json!({"action":"continue", "recheck":null})),
                            2 => Err("compiler parent read interrupted".into()),
                            _ => panic!("observed a row after a hard failure"),
                        }
                    },
                )
                .unwrap_err();
                assert_eq!(actual.to_string(), error);
                assert_eq!(seen, reads);
                let text = String::from_utf8(out)?;
                assert_eq!(text.lines().count(), 1);
                assert_eq!(
                    serde_json::from_str::<Value>(&text)?,
                    json!({"action":"continue", "recheck":null})
                );
            }
            Ok(())
        }
    }
}
