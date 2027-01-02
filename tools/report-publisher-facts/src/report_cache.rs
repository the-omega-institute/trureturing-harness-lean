//! Report cache I/O. Only the protected publisher can write or consume assigned keys.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

mod addresses;
mod asset_transport;
#[cfg(any(test, verus_keep_ghost))]
mod asset_transport_tests;
pub(crate) mod backfill;
pub(crate) mod base;
mod batch;
#[cfg(not(verus_keep_ghost))]
pub(crate) use batch::run as batch;
mod blob;
pub(crate) mod catalog_checkout;
mod catalog_policy;
#[cfg(not(verus_keep_ghost))]
pub(crate) use catalog_policy::starts_object;
mod catalog_reader;
mod catalog_resolver;
#[cfg(not(verus_keep_ghost))]
pub(crate) use catalog_resolver::run as resolve;
mod catalog_update;
mod catalog_writer;
#[cfg(not(verus_keep_ghost))]
pub(crate) use catalog_reader::run as catalogs;
#[cfg(not(verus_keep_ghost))]
pub(crate) use catalog_writer::run as publish;
mod compiler_input;
pub(crate) mod evidence;
mod evidence_base;
mod evidence_current;
mod evidence_history;
pub(crate) mod final_group;
pub(crate) mod final_outputs;
pub(crate) mod final_repair;
mod inheritance;
mod inherited_read;
mod inventory;
pub(crate) mod lane_restore;
mod listing;
pub(crate) mod listing_session;
#[cfg(any(test, verus_keep_ghost))]
mod listing_tests;
pub(crate) mod owner_release;
#[cfg(any(test, verus_keep_ghost))]
pub(crate) mod owner_release_tests;
pub(crate) mod physical;
pub(crate) mod publish;
mod publish_compilers;
mod publish_inspector;
mod publish_inventory;
mod publish_progress;
#[cfg(not(verus_keep_ghost))]
pub(crate) use publish_progress::write_checked;
mod publish_ready;
mod warm;
pub(crate) mod warm_session;
mod worker_parent;
#[cfg(not(verus_keep_ghost))]
pub(crate) use inventory::run as inventory;
mod read;
mod receipt;
mod release;
pub(crate) mod request;
pub(crate) mod restore;
pub(crate) mod reuse;
mod reuse_groups;
mod reuse_inputs;
mod reuse_restore;
mod reuse_units;
mod sdk;
pub(crate) mod seed;
#[cfg(any(test, verus_keep_ghost))]
mod service_tests;
mod transport;
#[cfg(not(verus_keep_ghost))]
pub(crate) fn compiler_error(error: &(dyn std::error::Error + 'static)) -> (bool, String) {
    // A body error can resume inside the asset reader. Only opening failures
    // and HTTP statuses can authorize another discovery after that loop ends.
    if let Some(failure) = error.downcast_ref::<transport::Failure>() {
        if failure.before_headers || failure.status.is_some() {
            return (true, failure.observation_error());
        }
    }
    (false, error.to_string())
}
mod unit_install;
mod unit_owners;
mod unit_packing;
mod unit_plan;
mod unit_restore;
mod unit_writer;
#[cfg(not(verus_keep_ghost))]
pub(crate) use unit_restore::run as restore_units;
#[cfg(not(verus_keep_ghost))]
pub(crate) use unit_writer::run as save_units;
mod write;

#[cfg_attr(not(verus_keep_ghost), derive(Copy, Clone, Debug, PartialEq, Eq))]
pub(super) enum Phase {
    Lookup,
    Reserve,
    Upload,
    Finalize,
    Download,
}

struct Publisher {
    repository: bool,
    dev: bool,
    protected: bool,
    writes: bool,
    workflow: bool,
    scheduled: bool,
    workflow_run: bool,
    dispatch: bool,
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> (p.repository && p.dev && p.protected && p.writes && p.workflow &&
        (p.scheduled || p.workflow_run || p.dispatch))
))]
fn can_publish(p: Publisher) -> bool {
    p.repository
        && p.dev
        && p.protected
        && p.writes
        && p.workflow
        && (p.scheduled || p.workflow_run || p.dispatch)
}

#[cfg_attr(verus_keep_ghost, verus_spec(stop => ensures
    stop <==> final_lane && (status == Some(403u16) || status == Some(429u16)),
))]
fn stop_search(final_lane: bool, status: Option<u16>) -> bool {
    final_lane && matches!(status, Some(403 | 429))
}

// Only a successful download may replace a compiler checkpoint. A missing key
// is a normal cache miss. Corruption must stop the worker, unlike an outage.
#[cfg_attr(verus_keep_ghost, verus_spec(code => ensures
    (code == 0) <==> installed == Some(true),
    (code == 4) <==> installed == Some(false),
    (code == 65) <==> (installed.is_none() && corrupt),
    (code == 2) <==> (installed.is_none() && !corrupt),
    code != 1,
))]
fn compiler_exit(installed: Option<bool>, corrupt: bool) -> u8 {
    match installed {
        Some(true) => 0,
        Some(false) => 4,
        None if corrupt => 65,
        None => 2,
    }
}

// A redirected GET may keep the inventory header only within the same origin.
// Once stripped it cannot come back, including on a redirect to the first host.
#[cfg_attr(verus_keep_ghost, verus_spec(next => ensures
    next.is_some() <==> (followed < 20 && (status == 301 || status == 302 ||
        status == 303 || status == 307 || status == 308)),
    next.is_some() ==> (next.unwrap() <==> authorized && same_origin),
))]
fn redirect_get(status: u16, followed: u8, authorized: bool, same_origin: bool) -> Option<bool> {
    if followed < 20 && matches!(status, 301 | 302 | 303 | 307 | 308) {
        Some(authorized && same_origin)
    } else {
        None
    }
}

// ReportRemote owns a single retry schedule for both compiler and
// Report tag metadata. It never retries reference or permission failures.
#[cfg_attr(verus_keep_ghost, verus_spec(delay => ensures
    delay.is_some() == (attempt < 3 && !quota && (disconnected ||
        status == 500 || status == 502 || status == 503 || status == 504)),
    delay.is_some() ==> delay.unwrap() == if attempt == 0 {1u8} else if attempt == 1 {2u8} else {4u8},
))]
fn catalog_delay(status: u16, disconnected: bool, quota: bool, attempt: u8) -> Option<u8> {
    if quota || (!disconnected && !matches!(status, 500 | 502 | 503 | 504)) {
        return None;
    }
    match attempt {
        0 => Some(1),
        1 => Some(2),
        2 => Some(4),
        _ => None,
    }
}

// Only module reads follow the checkpoint SDK retry policy. A cache
// miss, denial, invalid archive or exhausted retry budget goes to Release.
#[cfg_attr(verus_keep_ghost, verus_spec(delay =>
    ensures
        delay.is_some() ==> (interrupted || status == 429 ||
            status == 502 || status == 503 || status == 504),
        delay.is_some() ==> (backoff <= delay.unwrap() < remaining &&
            delay.unwrap() < 75_000 && delay.unwrap() >= jitter &&
            (reset.is_some() ==> delay.unwrap() >= reset.unwrap())),
        delay.is_some() ==> delay.unwrap() >= 1000,
))]
fn module_wait(
    status: u16,
    interrupted: bool,
    reset: Option<u64>,
    backoff: u64,
    jitter: u64,
    remaining: u64,
) -> Option<u64> {
    if !interrupted && !matches!(status, 429 | 502 | 503 | 504) {
        return None;
    }
    let minimum = match reset {
        Some(ms) => ms,
        None if status == 429 => 2000,
        None => 1000,
    };
    let base = if minimum > backoff { minimum } else { backoff };
    if base < 1000 || base >= 75_000 || jitter >= 2000 {
        return None;
    }
    let delay = base + jitter;
    if delay < remaining && delay < 75_000 {
        Some(delay)
    } else {
        None
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
#[test]
fn module_retries_respect_the_remaining_window_and_explicit_reset() {
    let delay = |status, reset, left| module_wait(status, false, reset, 1000, 127, left);
    for code in [0, 400, 401, 403, 404, 408, 500] {
        assert_eq!(delay(code, None, 75000), None);
    }
    for code in [502, 503, 504] {
        assert_eq!(delay(code, None, 75000), Some(1127));
    }
    assert_eq!(delay(429, None, 75000), Some(2127));
    assert_eq!(delay(429, Some(5000), 5128), Some(5127));
    assert_eq!(delay(429, Some(5000), 5127), None);
    assert_eq!(delay(429, Some(u64::MAX), 75000), None);
    assert_eq!(module_wait(0, true, None, 16000, 0, 16001), Some(16000));
}

// A reservation is not idempotent. Retry a throttled reservation, but reconcile
// an ambiguous one against the exact key instead of creating a second upload.
#[cfg_attr(verus_keep_ghost, verus_spec(delay => ensures
    delay.is_some() <==> (
        attempt < 4 && (status == 429 ||
        (phase != Phase::Reserve && (interrupted || status == 408 || status == 500 ||
            status == 502 || status == 503 || status == 504))) &&
        (requested.is_none() || requested.unwrap() <= 120000)
    ),
    delay.is_some() ==> delay.unwrap() <= 120000,
    delay.is_some() && requested.is_some() ==> delay == requested,
    delay.is_some() && requested.is_none() ==> delay.unwrap() ==
        (if attempt == 0 { 1000int } else if attempt == 1 { 2000int }
         else if attempt == 2 { 4000int } else { 8000int }),
))]
fn retry_ms(
    phase: Phase,
    attempt: u8,
    status: u16,
    interrupted: bool,
    requested: Option<u64>,
) -> Option<u64> {
    let transient = interrupted || matches!(status, 408 | 500 | 502 | 503 | 504);
    if attempt >= 4 || (status != 429 && (matches!(phase, Phase::Reserve) || !transient)) {
        return None;
    }
    match requested {
        Some(ms) if ms > 120_000 => None,
        Some(ms) => Some(ms),
        None => Some(match attempt {
            0 => 1000,
            1 => 2000,
            2 => 4000,
            _ => 8000,
        }),
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;
    #[test]
    fn only_protected_events_can_publish() {
        for values in 0..256 {
            let is_set = |bit: u32| (values & (1i32 << bit)) != 0;
            assert_eq!(
                can_publish(Publisher {
                    repository: is_set(0),
                    dev: is_set(1),
                    protected: is_set(2),
                    writes: is_set(3),
                    workflow: is_set(4),
                    scheduled: is_set(5),
                    workflow_run: is_set(6),
                    dispatch: is_set(7),
                }),
                values & 31 == 31 && values >> 5 > 0
            );
        }
    }
    #[test]
    fn retry_is_limited_by_phase_status_and_attempt() {
        for phase in [
            Phase::Lookup,
            Phase::Reserve,
            Phase::Upload,
            Phase::Finalize,
            Phase::Download,
        ] {
            for attempt in 0..=4 {
                let want = (attempt < 4).then_some(1000 << attempt);
                assert_eq!(retry_ms(phase, attempt, 429, false, None), want);
                for status in [408, 500, 502, 503, 504] {
                    assert_eq!(
                        retry_ms(phase, attempt, status, false, None),
                        if phase == Phase::Reserve { None } else { want }
                    );
                }
                assert_eq!(retry_ms(phase, attempt, 403, false, None), None);
                assert_eq!(retry_ms(phase, attempt, 409, false, None), None);
                assert_eq!(
                    retry_ms(phase, attempt, 0, true, None),
                    if phase == Phase::Reserve { None } else { want }
                );
            }
            assert_eq!(retry_ms(phase, 0, 429, false, Some(0)), Some(0));
            assert_eq!(retry_ms(phase, 0, 429, false, Some(120_000)), Some(120_000));
            assert_eq!(retry_ms(phase, 0, 429, false, Some(120_001)), None);
        }
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) use request::run;
#[cfg(not(verus_keep_ghost))]
use request::Progress;

// Limit HTTP chunk headers before extending the response buffer.
#[cfg_attr(verus_keep_ghost, verus_spec(fits => ensures
    fits == (used as int + incoming as int <= 65_536),
))]
fn line_fits(used: usize, incoming: usize) -> bool {
    used <= 65_536 && incoming <= 65_536 - used
}
