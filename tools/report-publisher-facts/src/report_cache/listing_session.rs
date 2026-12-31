//! Keep accepted Report cache addresses across waves, scoped to this publisher.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// Asset transfers can pause the caller's budget. Sample the absolute deadline
// on each request and never grant more than the configured operation limit.
#[cfg_attr(verus_keep_ghost, verus_spec(left => ensures
    left.is_some() == (now < deadline && cap > 0),
    left.is_some() ==> left.unwrap() == (if deadline as int - now as int <= cap as int {
        deadline as int - now as int
    } else { cap as int }),
))]
pub(super) fn remaining(now: u64, deadline: u64, cap: u64) -> Option<u64> {
    if now >= deadline || cap == 0 {
        return None;
    }
    let left = deadline - now;
    Some(if left > cap { cap } else { left })
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::run;
#[cfg(test)]
pub(super) use native::serve;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::super::{base::Reader, listing::Listing, request::publisher, transport::Failure};
    use crate::poll::monotonic_ns;
    use serde::Deserialize;
    use serde_json::{json, Value};
    use std::{
        env,
        io::{self, BufRead, Write},
        time::{Duration, Instant},
    };
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Query {
        deadline_ns: u64,
        backfill: bool,
        units: bool,
        keys: Vec<(String, String)>,
    }

    pub(in crate::report_cache) fn serve<P>(
        input: impl BufRead,
        mut out: impl Write,
        mut open: impl FnMut(u64) -> Result<P>,
    ) -> Result<()>
    where
        P: FnMut(bool, bool, u64) -> Result<Value>,
    {
        let mut units = Listing::default();
        let mut facets = Listing::default();
        for line in input.lines() {
            let line = line?;
            if !line.trim_start().starts_with('{') {
                return Err("expected Report cache query object".into());
            }
            let query: Query = serde_json::from_str(&line)?;
            if query.backfill && !query.units {
                return Err("Report backfill requires unit addresses".into());
            }
            if query.keys.is_empty() {
                out.write_all(if query.backfill {
                    b"{\"cached\":[],\"present\":{}}\n"
                } else {
                    b"{\"cached\":[],\"present\":[]}\n"
                })?;
                out.flush()?;
                continue;
            }
            let mut page = open(query.deadline_ns)?;
            let listing = if query.units { &mut units } else { &mut facets };
            match listing.refresh(
                query.units,
                |number| page(query.units, query.backfill, number),
                monotonic_ns,
            ) {
                Ok(present) => {
                    let cached: Vec<_> = query
                        .keys
                        .iter()
                        .filter_map(|(name, id)| present.get(id).map(|key| (name, key)))
                        .collect();
                    out.write_all(b"{\"cached\":")?;
                    serde_json::to_writer(&mut out, &cached)?;
                    out.write_all(b",\"present\":")?;
                    // Backfill restores parent inputs by address. Coordination
                    // needs only identities for the unit catalog.
                    if query.backfill {
                        serde_json::to_writer(&mut out, present)?;
                    } else if query.units {
                        serde_json::to_writer(&mut out, &present.keys().collect::<Vec<_>>())?;
                    } else {
                        out.write_all(b"[]")?;
                    }
                    out.write_all(b"}\n")?;
                }
                Err(error) => {
                    let Some(failure) = error.downcast_ref::<Failure>() else {
                        return Err(error);
                    };
                    // The coordinator retries discovery, using the last complete
                    // listing. Never expose a partial walk or a remote body.
                    writeln!(
                        out,
                        "{}",
                        json!(["read-error", failure.observation_error()])
                    )?;
                }
            }
            out.flush()?;
        }
        Ok(())
    }

    pub(crate) fn run() -> Result<()> {
        let get = |name: &str| env::var(name).unwrap_or_default();
        if !publisher(&get, &get("GITHUB_EVENT_NAME")) {
            return Err("Report cache listing requires the protected publisher".into());
        }
        let timeout = env::var_os("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS");
        let seconds = crate::operation_budget::operation_timeout(
            timeout.as_ref().map(|s| s.as_encoded_bytes()),
        )
        .ok_or("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS must be 1..21600")?;
        serve(io::stdin().lock(), io::stdout().lock(), |deadline| {
            let now = Instant::now();
            let ns = super::remaining(
                monotonic_ns()?,
                deadline,
                u64::from(seconds) * 1_000_000_000,
            )
            .ok_or("Release operation deadline exhausted")?;
            let reader = Reader::for_listing(now + Duration::from_nanos(ns))?;
            Ok(move |units, backfill, page| reader.report_listing_page(units, backfill, page))
        })
    }
}
