//! Report cache I/O. Only the protected publisher can write or consume assigned keys.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

mod addresses;
mod batch;
#[cfg(not(verus_keep_ghost))]
pub(crate) use batch::run as batch;
mod blob;
mod catalog_checkout;
mod catalog_policy;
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
mod inventory;
#[cfg(not(verus_keep_ghost))]
pub(crate) use inventory::run as inventory;
mod read;
mod receipt;
pub(crate) mod request;
mod sdk;
#[cfg(any(test, verus_keep_ghost))]
mod service_tests;
mod transport;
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
