//! Refresh the coordinator's in-memory compiler session without publishing a pin.
use crate::publication_policy::equal_bytes;
use crate::report_plan_job::runtime::Session;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

// An ended attempt can still supply the last verified plan. A different
// attempt invalidates that plan even when its replacement is not ready.
#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
enum Prior {
    Active,
    Ended,
    Unavailable,
}

#[cfg_attr(verus_keep_ghost, verus_spec(state => ensures
    (state is Active) == (expected == observed && active),
    (state is Ended) == (expected == observed && !active),
    (state is Unavailable) == (expected != observed),
))]
fn prior(expected: u64, observed: u64, active: bool) -> Prior {
    if expected != observed {
        Prior::Unavailable
    } else if active {
        Prior::Active
    } else {
        Prior::Ended
    }
}

#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
enum Update {
    Reuse,
    Wait,
    Load,
}

#[cfg_attr(verus_keep_ghost, verus_spec(step => ensures
    (step is Reuse) == (old is Active || (old is Ended && !replacement)),
    (step is Load) == (!(old is Active) && replacement),
    (step is Wait) == (old is Unavailable && !replacement),
))]
fn update(old: Prior, replacement: bool) -> Update {
    match old {
        Prior::Active => Update::Reuse,
        _ if replacement => Update::Load,
        Prior::Ended => Update::Reuse,
        Prior::Unavailable => Update::Wait,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (selected.run == observed.run && selected.attempt == observed.attempt
        && selected.artifact_id == observed.artifact_id
        && vstd::utf8::encode_utf8(selected.digest@) == vstd::utf8::encode_utf8(observed.digest@)),
))]
fn same_plan(selected: &Session, observed: &Session) -> bool {
    selected.run == observed.run
        && selected.attempt == observed.attempt
        && selected.artifact_id == observed.artifact_id
        && equal_bytes(
            selected.digest.as_str().as_bytes(),
            observed.digest.as_str().as_bytes(),
        )
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (expected == observed && active),
))]
fn accept(expected: u64, observed: u64, active: bool) -> bool {
    matches!(prior(expected, observed, active), Prior::Active)
}

#[cfg_attr(verus_keep_ghost, verus_spec(done => ensures
    done == (state@ == "published".spec_bytes()),
))]
fn complete(state: &[u8]) -> bool {
    equal_bytes(state, "published".as_bytes())
}

// Failure to obtain a listing is independent of the producer's lifetime.
// After receiving the data, ignore a stale observation if its owner changed.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires active.requires(()),
    ensures
        listing_failed ==> result == observed,
        observed == Ok::<Option<T>, E>(None) ==> result == observed,
        !listing_failed && observed != Ok::<Option<T>, E>(None) ==>
            (active.ensures((), Ok::<bool, E>(true)) && result == observed)
            || (active.ensures((), Ok::<bool, E>(false)) && result == Ok::<Option<T>, E>(None))
            || (exists|e: E| #[trigger] active.ensures((), Err::<bool, E>(e))
                && result == Err::<Option<T>, E>(e)),
))]
fn settle<T, E, F>(
    observed: Result<Option<T>, E>,
    listing_failed: bool,
    active: F,
) -> Result<Option<T>, E>
where
    F: FnOnce() -> Result<bool, E>,
{
    if listing_failed || matches!(observed, Ok(None)) {
        return observed;
    }
    match active() {
        Ok(true) => observed,
        Ok(false) => Ok(None),
        Err(error) => Err(error),
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::compiler_pin::runtime::{PinResult, dev_tip};
    use crate::publication_policy::{commit_id, lowercase_hex};
    use crate::report_backlog::runtime::status;
    use crate::report_parents::runtime::{matching, recorded_parent_source, refresh};
    use crate::report_pin::runtime::{Publisher, ReportReads};
    use crate::report_plan_archive::runtime::read;
    use crate::report_plan_job::runtime::{ListingFailure, effective};
    use serde::{Deserialize, Serialize};
    use serde_json::Value;
    use std::{
        env,
        ffi::OsStr,
        io::Read,
        path::{Path, PathBuf},
    };

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Request {
        #[serde(deserialize_with = "Option::<u64>::deserialize")]
        preferred_run: Option<u64>,
        #[serde(deserialize_with = "Option::<Session>::deserialize")]
        session: Option<Session>,
    }

    #[derive(Serialize)]
    #[serde(tag = "state", rename_all = "lowercase")]
    enum Observation {
        Reuse,
        Wait,
        Replace { session: Session, plan: Value },
    }

    fn source_id(source: &OsStr) -> PinResult<&str> {
        source
            .to_str()
            .filter(|value| commit_id(value.as_bytes()))
            .ok_or_else(|| "invalid report source".into())
    }

    fn publisher() -> PinResult<Publisher> {
        let temp = PathBuf::from(env::var_os("RUNNER_TEMP").ok_or("missing RUNNER_TEMP")?);
        Publisher::new(&temp)
    }

    // The coordinator already holds a source selected on protected dev.
    // Poll just the split release, without waiting for its promotion.
    pub(crate) fn published(source: &OsStr) -> PinResult<Value> {
        let source = source_id(source)?;
        let reads = publisher()?;
        let result = status(&reads, source, false);
        reads.finish()?;
        Ok(Value::Bool(complete(result?.as_bytes())))
    }

    fn active(reads: &impl ReportReads, run: u64, attempt: u64) -> PinResult<bool> {
        let row = refresh(reads, run, attempt)?;
        Ok(accept(attempt, row.attempt, row.live))
    }

    fn candidate(
        reads: &impl ReportReads,
        source: &str,
        preferred: Option<u64>,
    ) -> PinResult<Option<Session>> {
        let Some(owner) = matching(reads, source, preferred)?.filter(|row| row.live) else {
            return Ok(None);
        };
        let result = effective(reads, owner.run, owner.attempt);
        let listing_failed = matches!(&result, Err(e) if e.is::<ListingFailure>());
        settle(result, listing_failed, || {
            active(reads, owner.run, owner.attempt)
        })
    }

    fn download(reads: &impl ReportReads, session: &Session) -> PinResult<Vec<u8>> {
        let observed = effective(reads, session.run, session.attempt)?;
        if !observed.is_some_and(|row| same_plan(session, &row)) {
            return Err("compiler plan differs from selected artifact".into());
        }
        reads.artifact(session.artifact_id)
    }

    fn replace(reads: &impl ReportReads, source: &str, session: Session) -> PinResult<Observation> {
        let Session { run, attempt, .. } = session;
        reads.history(&dev_tip(reads)?, Some(source))?;
        if !active(reads, run, attempt)? {
            return Ok(Observation::Wait);
        }
        if recorded_parent_source(reads, run)?.as_deref() != Some(source) {
            return Err("compiler parent differs from report source".into());
        }
        let raw = match download(reads, &session) {
            Ok(raw) => raw,
            Err(_) if !active(reads, run, attempt)? => return Ok(Observation::Wait),
            Err(e) => return Err(e),
        };
        let plan = read(reads, source, &session.digest, &raw)?;
        if !active(reads, run, attempt)? {
            return Ok(Observation::Wait);
        }
        Ok(Observation::Replace { session, plan })
    }

    fn observe(reads: &impl ReportReads, source: &str, request: Request) -> PinResult<Observation> {
        let old = if let Some(ref session) = request.session {
            let row = refresh(reads, session.run, session.attempt)?;
            prior(session.attempt, row.attempt, row.live)
        } else {
            Prior::Unavailable
        };
        let next = if matches!(old, Prior::Active) {
            None
        } else {
            candidate(reads, source, request.preferred_run)?
        };
        match update(old, next.is_some()) {
            Update::Reuse => Ok(Observation::Reuse),
            Update::Wait => Ok(Observation::Wait),
            Update::Load => replace(reads, source, next.ok_or("missing effective plan")?),
        }
    }

    fn decode(input: impl Read) -> PinResult<Request> {
        let mut bytes = Vec::new();
        input.take(4097).read_to_end(&mut bytes)?;
        if bytes.len() > 4096 || !bytes.trim_ascii_start().starts_with(b"{") {
            return Err("expected a small compiler session object".into());
        }
        // Serde also accepts positional arrays for structs. Reject those
        // and duplicate keys before constructing the typed session.
        let value = crate::sparse_manifest::runtime::decode(&bytes)?;
        if !value["session"].is_null() && !value["session"].is_object() {
            return Err("invalid saved compiler session".into());
        }
        let req: Request = serde_json::from_value(value)?;
        if req.preferred_run == Some(0)
            || req.session.as_ref().is_some_and(|s| {
                Some(s.run) != req.preferred_run
                    || s.attempt == 0
                    || s.artifact_id == 0
                    || !s
                        .digest
                        .strip_prefix("sha256:")
                        .is_some_and(|d| lowercase_hex(d.as_bytes(), 64))
            })
        {
            return Err("invalid compiler session identity".into());
        }
        Ok(req)
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use serde_json::json;

        #[test]
        fn only_an_unchanged_attempt_can_keep_a_known_plan() {
            for (attempt, active, found, expected) in [
                (1, true, false, Update::Reuse),
                (1, false, false, Update::Reuse),
                (1, false, true, Update::Load),
                (2, true, false, Update::Wait),
                (2, false, false, Update::Wait),
                (2, false, true, Update::Load),
            ] {
                assert_eq!(update(prior(1, attempt, active), found), expected);
                assert_eq!(accept(1, attempt, active), attempt == 1 && active);
            }
        }

        #[test]
        fn recheck_binds_every_part_of_the_selected_plan() {
            let row = Session {
                run: 42,
                attempt: 1,
                artifact_id: 23,
                digest: format!("sha256:{}", "1".repeat(64)),
            };
            assert!(same_plan(&row, &row));
            for other in [
                Session {
                    run: 43,
                    ..row.clone()
                },
                Session {
                    attempt: 2,
                    ..row.clone()
                },
                Session {
                    artifact_id: 24,
                    ..row.clone()
                },
                Session {
                    digest: format!("sha256:{}", "0".repeat(64)),
                    ..row.clone()
                },
            ] {
                assert!(!same_plan(&row, &other));
            }
        }

        #[test]
        fn reject_partial_or_unbound_saved_sessions_before_reading() {
            let digest = format!("sha256:{}", "a".repeat(64));
            let req = json!({"preferred_run":7, "session":{"run":7, "attempt":2,
                "artifact_id":11, "digest":digest}});
            assert!(decode(req.to_string().as_bytes()).is_ok());
            for (key, bad) in [
                ("run", json!(8)),
                ("attempt", json!(0)),
                ("artifact_id", json!(0)),
                ("digest", json!("sha256:")),
                ("digest", json!(digest.to_uppercase())),
            ] {
                let mut item = req.clone();
                item["session"][key] = bad;
                assert!(decode(item.to_string().as_bytes()).is_err());
            }
            for raw in [
                r#"{"preferred_run":null}"#,
                r#"{"preferred_run":null, "session":null, "session":null}"#,
                r#"{"preferred_run":7,"session":[7,2,11,"a"]}"#,
                r#"{"preferred_run":0,"session":null}"#,
                r#"{"preferred_run":null,"session":null,"extra":true}"#,
            ] {
                assert!(decode(raw.as_bytes()).is_err(), "{raw}");
            }
        }
    }

    pub(crate) fn follow(source: &OsStr, input: impl Read) -> PinResult<Value> {
        let source = source_id(source)?;
        let request = decode(input)?;
        let plan = PathBuf::from(
            env::var_os("TRURETURING_REPORT_PLAN").ok_or("missing Report plan runtime")?,
        );
        let session =
            env::var_os("TRURETURING_REPORT_SESSION").ok_or("missing Report session runtime")?;
        if !plan.is_absolute() || plan != Path::new(&session) {
            return Err("expected one installed Report plan and session runtime".into());
        }
        let reads = publisher()?;
        let result = observe(&reads, source, request);
        reads.finish()?;
        Ok(serde_json::to_value(result?)?)
    }
}
