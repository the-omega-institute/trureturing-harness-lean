//! Decide whether a Report worker should hand off to final publication.
use crate::{
    archives::same_session,
    publication_policy::{equal_bytes, joined},
};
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
pub(super) fn bound(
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

struct Origin<'a> {
    run: u64,
    attempt: u64,
    path: &'a [u8],
    branch: &'a [u8],
    repository: &'a [u8],
    head_repository: &'a [u8],
    event: &'a [u8],
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed == (
        0 < run && row.run == run && 0 < attempt && row.attempt == attempt
        && row.path@ == ".github/workflows/cache-release-publish.yml".spec_bytes()
        && row.branch@ == "dev".spec_bytes()
        && row.repository@ == repository@ && row.head_repository@ == repository@
        && (row.event@ == "push".spec_bytes() || row.event@ == "schedule".spec_bytes()
            || row.event@ == "workflow_dispatch".spec_bytes())
    ),
))]
fn matches_origin(row: &Origin<'_>, run: u64, attempt: u64, repository: &[u8]) -> bool {
    same_session(run, attempt, row.run, row.attempt)
        && equal_bytes(
            row.path,
            ".github/workflows/cache-release-publish.yml".as_bytes(),
        )
        && equal_bytes(row.branch, "dev".as_bytes())
        && equal_bytes(row.repository, repository)
        && equal_bytes(row.head_repository, repository)
        && (equal_bytes(row.event, "push".as_bytes())
            || equal_bytes(row.event, "schedule".as_bytes())
            || equal_bytes(row.event, "workflow_dispatch".as_bytes()))
}

#[cfg_attr(verus_keep_ghost, verus_spec(terminal => ensures
    match status {
        None => terminal is Err,
        Some(status) => if status.spec_bytes() != "completed".spec_bytes() {
            terminal == Ok::<Option<&str>, &str>(None)
        } else {
            match conclusion {
                None => terminal is Err,
                Some(raw) => match terminal {
                    Ok(Some(current)) => current.spec_bytes() == if raw.spec_bytes().len() == 0 {
                        "unknown".spec_bytes()
                    } else {
                        raw.spec_bytes()
                    },
                    _ => false,
                },
            }
        },
    },
))]
fn terminal_state<'a>(
    status: Option<&str>,
    conclusion: Option<&'a str>,
) -> Result<Option<&'a str>, &'static str> {
    let Some(status) = status else {
        return Err("missing or invalid compiler parent status");
    };
    if !equal_bytes(status.as_bytes(), "completed".as_bytes()) {
        return Ok(None);
    }
    let Some(conclusion) = conclusion else {
        return Err("missing or invalid compiler parent conclusion");
    };
    Ok(Some(if conclusion.as_bytes().is_empty() {
        "unknown"
    } else {
        conclusion
    }))
}

enum Reply<'a> {
    Success,
    Published,
    Continue(Option<&'a str>),
    Verified,
}

enum Rejection<E> {
    Identity,
    Observation(&'static str),
    Changed,
    Publication(E),
}

// The publication callback belongs exclusively to the ordinary live-parent branch.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires allowed && observation == Ok::<Option<&str>, &str>(None) && recheck.is_none() ==> published.requires(()),
    ensures
        if !allowed {
            result == Err::<Reply, Rejection<E>>(Rejection::Identity)
        } else {
            match observation {
                Err(error) => result == Err::<Reply, Rejection<E>>(Rejection::Observation(error)),
                Ok(terminal) => match (terminal, recheck) {
                    (Some(current), Some(expected)) => {
                        if current.spec_bytes() != "success".spec_bytes()
                            && expected.spec_bytes().len() > 0
                            && current.spec_bytes() == expected.spec_bytes()
                        {
                            result == Ok::<Reply, Rejection<E>>(Reply::Verified)
                        } else {
                            result == Err::<Reply, Rejection<E>>(Rejection::Changed)
                        }
                    },
                    (None, Some(_)) => result == Err::<Reply, Rejection<E>>(Rejection::Changed),
                    (Some(current), None) => {
                        if current.spec_bytes() == "success".spec_bytes() {
                            result == Ok::<Reply, Rejection<E>>(Reply::Success)
                        } else {
                            result == Ok::<Reply, Rejection<E>>(Reply::Continue(Some(current)))
                        }
                    },
                    (None, None) => match result {
                        Ok(Reply::Published) => published.ensures((), Ok::<bool, E>(true)),
                        Ok(Reply::Continue(None)) => published.ensures((), Ok::<bool, E>(false)),
                        Err(Rejection::Publication(error)) => published.ensures((), Err::<bool, E>(error)),
                        _ => false,
                    },
                },
            }
        },
))]
fn select<'a, E>(
    allowed: bool,
    observation: Result<Option<&'a str>, &'static str>,
    recheck: Option<&str>,
    published: impl FnOnce() -> Result<bool, E>,
) -> Result<Reply<'a>, Rejection<E>> {
    if !allowed {
        return Err(Rejection::Identity);
    }
    let terminal = match observation {
        Ok(terminal) => terminal,
        Err(error) => return Err(Rejection::Observation(error)),
    };
    if let Some(current) = terminal {
        let success = equal_bytes(current.as_bytes(), "success".as_bytes());
        return match recheck {
            Some(expected) => {
                if !success
                    && !expected.as_bytes().is_empty()
                    && equal_bytes(current.as_bytes(), expected.as_bytes())
                {
                    Ok(Reply::Verified)
                } else {
                    Err(Rejection::Changed)
                }
            }
            None if success => Ok(Reply::Success),
            None => Ok(Reply::Continue(Some(current))),
        };
    }
    if recheck.is_some() {
        return Err(Rejection::Changed);
    }
    match published() {
        Ok(true) => Ok(Reply::Published),
        Ok(false) => Ok(Reply::Continue(None)),
        Err(error) => Err(Rejection::Publication(error)),
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) use native::{decide, parent};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::super::{evidence::Result, transport::REPORT_RELEASE_REPO};
    use super::{matches_origin, select, terminal_state, Origin, Rejection, Reply};
    use serde_json::{json, Value};

    pub(crate) fn parent() -> Result<(u64, u64)> {
        use std::{env, num::NonZeroU64};
        Ok((
            env::var("PARENT_RUN")?.parse::<NonZeroU64>()?.get(),
            env::var("PARENT_ATTEMPT")?.parse::<NonZeroU64>()?.get(),
        ))
    }

    /// For a live parent, `published` refreshes the compiler catalog and checks
    /// the promoted compiler index. Its read errors stop the decision.
    pub(crate) fn decide(
        record: &Value,
        run: u64,
        attempt: u64,
        recheck: Option<&str>,
        published: impl FnOnce() -> Result<bool>,
    ) -> Result<Value> {
        fn bytes(value: &Value) -> &[u8] {
            value.as_str().unwrap_or_default().as_bytes()
        }

        let origin = Origin {
            run: record["id"].as_u64().unwrap_or(0),
            attempt: record["run_attempt"].as_u64().unwrap_or(0),
            path: bytes(&record["path"]),
            branch: bytes(&record["head_branch"]),
            repository: bytes(&record["repository"]["full_name"]),
            head_repository: bytes(&record["head_repository"]["full_name"]),
            event: bytes(&record["event"]),
        };
        let conclusion = match record.get("conclusion") {
            Some(Value::Null) => Some(""),
            Some(conclusion) => conclusion.as_str(),
            None => None,
        };
        let allowed = matches_origin(&origin, run, attempt, REPORT_RELEASE_REPO.as_bytes());
        let observation = terminal_state(record["status"].as_str(), conclusion);
        match select(allowed, observation, recheck, published) {
            Ok(Reply::Success) => Ok(json!({"action":"handoff","status":"success"})),
            Ok(Reply::Published) => Ok(json!({"action":"handoff","status":"published"})),
            Ok(Reply::Continue(recheck)) => Ok(json!({"action":"continue","recheck":recheck})),
            Ok(Reply::Verified) => Ok(json!({"action":"verified"})),
            Err(Rejection::Identity) => Err("compiler parent is outside protected dev".into()),
            Err(Rejection::Observation(error)) => Err(error.into()),
            Err(Rejection::Changed) => {
                Err("compiler attempt changed during the final report inventory".into())
            }
            Err(Rejection::Publication(error)) => Err(error),
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use std::io;

        const RUN: u64 = 71;
        const ATTEMPT: u64 = 3;

        fn parent(status: &str, conclusion: Value) -> Value {
            json!({
                "id":RUN,"run_attempt":ATTEMPT,"path":".github/workflows/cache-release-publish.yml",
                "repository":{"full_name":"the-omega-institute/trureturing"},"head_branch":"dev",
                "head_repository":{"full_name":"the-omega-institute/trureturing"},"event":"push",
                "status":status,"conclusion":conclusion
            })
        }

        fn unexpected_publication() -> Result<bool> {
            panic!("publication must not be checked")
        }

        #[test]
        fn completed_parent_uses_its_conclusion_without_a_release_read() {
            for (conclusion, expected) in [
                (
                    json!("success"),
                    json!({"action":"handoff","status":"success"}),
                ),
                (
                    json!("failure"),
                    json!({"action":"continue","recheck":"failure"}),
                ),
                (
                    json!("cancelled"),
                    json!({"action":"continue","recheck":"cancelled"}),
                ),
                (
                    json!("timed_out"),
                    json!({"action":"continue","recheck":"timed_out"}),
                ),
                (
                    json!("published"),
                    json!({"action":"continue","recheck":"published"}),
                ),
                (json!(""), json!({"action":"continue","recheck":"unknown"})),
                (
                    Value::Null,
                    json!({"action":"continue","recheck":"unknown"}),
                ),
            ] {
                let record = parent("completed", conclusion);
                assert_eq!(
                    decide(&record, RUN, ATTEMPT, None, unexpected_publication).unwrap(),
                    expected
                );
            }
        }

        #[test]
        fn live_parent_checks_publication_once_and_preserves_errors() {
            let record = parent("in_progress", json!("success"));
            for (confirmed, expected) in [
                (true, json!({"action":"handoff","status":"published"})),
                (false, json!({"action":"continue","recheck":null})),
            ] {
                let mut calls = 0;
                let reply = decide(&record, RUN, ATTEMPT, None, || {
                    calls += 1;
                    Ok(confirmed)
                })
                .unwrap();
                assert_eq!((calls, reply), (1, expected));
            }
            for message in ["catalog refresh failed", "published index rejected"] {
                let error = decide(&record, RUN, ATTEMPT, None, || {
                    Err(io::Error::new(io::ErrorKind::InvalidData, message).into())
                })
                .unwrap_err();
                assert_eq!(
                    error.downcast_ref::<io::Error>().unwrap().kind(),
                    io::ErrorKind::InvalidData
                );
                assert_eq!(error.to_string(), message);
            }
        }

        #[test]
        fn parent_origin_is_checked_before_publication() {
            let record = parent("queued", Value::Null);
            for (field, invalid) in [
                ("id", json!(0)),
                ("run_attempt", json!(ATTEMPT + 1)),
                ("path", json!(".github/workflows/other.yml")),
                ("repository", json!({"full_name":"fork/trureturing"})),
                ("head_branch", json!("main")),
                ("head_repository", Value::Null),
                ("head_repository", json!({"full_name":"fork/trureturing"})),
                ("event", json!("pull_request")),
            ] {
                let mut wrong = record.clone();
                wrong[field] = invalid;
                let error = decide(&wrong, RUN, ATTEMPT, None, unexpected_publication).unwrap_err();
                assert_eq!(
                    error.to_string(),
                    "compiler parent is outside protected dev",
                    "{field}"
                );
            }
            for event in ["push", "schedule", "workflow_dispatch"] {
                let mut allowed = record.clone();
                allowed["event"] = json!(event);
                // The worker parent identity does not depend on actor or head SHA.
                assert_eq!(
                    decide(&allowed, RUN, ATTEMPT, None, || Ok(false)).unwrap(),
                    json!({"action":"continue","recheck":null}),
                );
            }
        }

        #[test]
        fn recheck_requires_the_same_failed_terminal_state_and_attempt() {
            for (conclusion, saved) in [
                (json!("failure"), "failure"),
                (json!("cancelled"), "cancelled"),
                (Value::Null, "unknown"),
                (json!(""), "unknown"),
            ] {
                let record = parent("completed", conclusion);
                assert_eq!(
                    decide(&record, RUN, ATTEMPT, Some(saved), unexpected_publication).unwrap(),
                    json!({"action":"verified"}),
                );
            }
            for (status, conclusion, saved) in [
                ("completed", "cancelled", "failure"),
                ("in_progress", "failure", "failure"),
                ("completed", "success", "failure"),
                ("completed", "success", "success"),
                ("completed", "", ""),
            ] {
                let record = parent(status, json!(conclusion));
                let error =
                    decide(&record, RUN, ATTEMPT, Some(saved), unexpected_publication).unwrap_err();
                assert_eq!(
                    error.to_string(),
                    "compiler attempt changed during the final report inventory"
                );
            }
            let mut retried = parent("completed", json!("failure"));
            retried["run_attempt"] = json!(ATTEMPT + 1);
            let error = decide(
                &retried,
                RUN,
                ATTEMPT,
                Some("failure"),
                unexpected_publication,
            )
            .unwrap_err();
            assert_eq!(
                error.to_string(),
                "compiler parent is outside protected dev"
            );
        }

        #[test]
        fn malformed_observations_fail_before_publication() {
            let record = parent("completed", json!(17));
            for (field, expected) in [
                ("status", "missing or invalid compiler parent status"),
                (
                    "conclusion",
                    "missing or invalid compiler parent conclusion",
                ),
            ] {
                let mut malformed = record.clone();
                malformed.as_object_mut().unwrap().remove(field);
                let error =
                    decide(&malformed, RUN, ATTEMPT, None, unexpected_publication).unwrap_err();
                assert_eq!(error.to_string(), expected);
            }
            let error = decide(&record, RUN, ATTEMPT, None, unexpected_publication).unwrap_err();
            assert_eq!(
                error.to_string(),
                "missing or invalid compiler parent conclusion"
            );
        }
    }
}
