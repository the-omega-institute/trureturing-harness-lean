//! Keep the compiler catalog for the lifetime of one protected Report caller.
use crate::publication_policy::equal_bytes;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg_attr(verus_keep_ghost, verus_spec(mode => ensures
    mode.is_some() == (authorized && (role@ == "coordinate".spec_bytes()
        || role@ == "publish".spec_bytes() || role@ == "backfill".spec_bytes())),
    mode == Some(true) <==> authorized && role@ == "backfill".spec_bytes(),
))]
fn backfill(authorized: bool, role: &[u8]) -> Option<bool> {
    if !authorized {
        None
    } else if equal_bytes(role, "backfill".as_bytes()) {
        Some(true)
    } else if equal_bytes(role, "coordinate".as_bytes()) || equal_bytes(role, "publish".as_bytes())
    {
        Some(false)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(resume => ensures
    resume == (role@ == "coordinate".spec_bytes() && (opening || status)),
))]
fn report_read_failure(role: &[u8], opening: bool, status: bool) -> bool {
    (opening || status) && equal_bytes(role, "coordinate".as_bytes())
}

#[cfg_attr(verus_keep_ghost, verus_spec(keep => ensures
    keep == (source@.len() == 40 && source@ != owner@),
))]
pub(super) fn historical(source: &[u8], owner: &[u8]) -> bool {
    source.len() == 40 && !equal_bytes(source, owner)
}

#[cfg(all(test, not(verus_keep_ghost)))]
pub(super) use native::observation;
#[cfg(not(verus_keep_ghost))]
pub(crate) use native::run;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::super::{
        base::Reader,
        evidence::{History, Result},
        listing_session::remaining,
        request::publisher,
        transport::Failure,
        warm,
    };
    use crate::{operation_budget, poll::monotonic_ns, unique_json};
    use serde::Deserialize;
    use serde_json::{json, Value};
    use std::{
        collections::BTreeSet,
        env,
        io::{self, BufRead, Write},
        time::{Duration, Instant},
    };

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Query {
        deadline_ns: u64,
        shards: Value,
        inherited: Vec<(String, Value)>,
        dag: Value,
    }

    // Only discovery can repeat a read in this session. Other callers stop
    // on a failed catalog, as do invalid requests and broken invariants.
    pub(in crate::report_cache) fn observation(role: &[u8], reply: Result<Value>) -> Result<Value> {
        reply.or_else(|error| match error.downcast_ref::<Failure>() {
            Some(failure)
                if super::report_read_failure(
                    role,
                    failure.before_headers,
                    failure.status.is_some(),
                ) =>
            {
                Ok(json!(["read-error", failure.observation_error()]))
            }
            _ => Err(error),
        })
    }

    pub(crate) fn run() -> Result<()> {
        let get = |name: &str| env::var(name).unwrap_or_default();
        let role = get("INPUT_OPERATION");
        let backfill = super::backfill(
            publisher(&get, &get("GITHUB_EVENT_NAME")),
            role.as_bytes(),
        )
        .ok_or(
            "inherited compiler reads require a protected Report coordinator, worker or backfill",
        )?;
        let timeout = env::var_os("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS");
        let seconds =
            operation_budget::operation_timeout(timeout.as_ref().map(|s| s.as_encoded_bytes()))
                .ok_or("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS must be 1..21600")?;
        let source = get("SOURCE");
        let mut reader = None;
        let mut out = io::stdout().lock();
        for line in io::stdin().lock().lines() {
            let input = unique_json::decode(line?.as_bytes())?;
            if !input.is_object() {
                return Err("expected an inherited compiler request object".into());
            }
            let query: Query = serde_json::from_value(input)?;
            let mut names = BTreeSet::new();
            if !query.dag.is_object()
                || !query
                    .inherited
                    .iter()
                    .all(|(name, _)| !name.is_empty() && names.insert(name))
            {
                return Err("invalid or duplicate inherited compiler input".into());
            }
            // No catalog, credentials or remaining network budget are needed
            // when every inherited group and every seed is filtered out.
            let mut opened = false;
            let reply = warm::select(
                &query.shards,
                &query.inherited,
                &query.dag,
                backfill,
                |group, row| {
                    if !opened {
                        let now = Instant::now();
                        let ns = remaining(
                            monotonic_ns()?,
                            query.deadline_ns,
                            u64::from(seconds) * 1_000_000_000,
                        )
                        .ok_or("Release operation deadline exhausted")?;
                        Reader::for_catalogs(&mut reader, now + Duration::from_nanos(ns), &source)?;
                        opened = true;
                    }
                    reader
                        .as_mut()
                        .ok_or("missing compiler catalog reader")?
                        .confirmed(true, group, row)
                },
            );
            let reply = observation(role.as_bytes(), reply)?;
            serde_json::to_writer(&mut out, &reply)?;
            writeln!(out)?;
            out.flush()?;
        }
        Ok(())
    }

    #[test]
    fn only_coordinator_transport_errors_are_observations() -> Result<()> {
        for code in [408, 503] {
            let failure = || Err(Failure::http(code).into());
            assert_eq!(
                observation(b"coordinate", failure())?,
                json!(["read-error", format!("HTTP {code}")])
            );
            for role in [b"publish".as_slice(), b"backfill", b"reuse"] {
                assert!(observation(role, failure()).is_err());
            }
        }
        assert!(observation(b"coordinate", Err("invalid compiler input".into())).is_err());
        let next = json!({"physical":[],"members":{},"seeds":{}});
        assert_eq!(observation(b"coordinate", Ok(next.clone()))?, next);
        Ok(())
    }
}
