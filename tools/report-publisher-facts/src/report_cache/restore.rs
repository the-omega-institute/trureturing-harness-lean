//! Read-only checkout restoration and the shared physical recovery path for backfill.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(keep => ensures
    keep <==> size <= 2147483648 && available >= 6442450944,
))]
fn retain(size: u64, available: u128) -> bool {
    size <= 2 * 1024 * 1024 * 1024u64 && available >= 6 * 1024 * 1024 * 1024u128
}

// An official transfer is authoritative. Only early and singleton reads can
// skip damaged payloads. Cancellation must leave the entire recovery loop.
#[cfg_attr(verus_keep_ghost, verus_spec(skip => ensures
    skip <==> !official && !cancelled && !interrupted,
))]
fn optional(official: bool, cancelled: bool, interrupted: bool) -> bool {
    !official && !cancelled && !interrupted
}

#[cfg_attr(verus_keep_ghost, verus_spec(hit => ensures
    hit <==> selected && !installed,
))]
fn outstanding(selected: bool, installed: bool) -> bool {
    selected && !installed
}

// An explicit switch always takes precedence over the runner default.
#[cfg_attr(verus_keep_ghost, verus_spec(enabled => ensures
    enabled == (match setting { Some(v) => v, None => actions && current }),
))]
fn observing(setting: Option<bool>, actions: bool, current: bool) -> bool {
    match setting {
        Some(enabled) => enabled,
        None => actions && current,
    }
}

mod activation;
mod archive;
pub(crate) mod compilers;
#[cfg(not(verus_keep_ghost))]
pub(super) use archive::{matching, Recovery};
mod checkout;
#[cfg(not(verus_keep_ghost))]
pub(crate) use checkout::{pr, run};
mod facts;
mod history;

#[cfg_attr(verus_keep_ghost, verus_spec(needed => ensures
    needed <==> eligible && !present && !restored,
))]
fn raw(eligible: bool, present: bool, restored: bool) -> bool {
    outstanding(eligible && !present, restored)
}

#[cfg(not(verus_keep_ghost))]
pub(super) use history::seed_version;

// Every PR obligation belongs to exactly one accounting bucket. Coverage
// from a protected fact can overlap a pre-existing file or a new install.
#[cfg(verus_keep_ghost)]
verus! {
    spec fn pending(rows: Seq<(bool,bool,bool)>, n: nat) -> nat
        decreases n
    {
        if n==0 {0} else {
            pending(rows,(n-1) as nat) +
                if !rows[n-1].0 && !rows[n-1].1 && !rows[n-1].2 {1nat} else {0nat}
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(count => ensures
    count <= rows.len(),
    count == pending(rows@,rows.len() as nat),
))]
fn misses(rows: &[(bool, bool, bool)]) -> usize {
    let mut count = 0usize;
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i<=rows.len(), count<=i, count==pending(rows@,i as nat),
        decreases rows.len()-i,
    ))]
    while i < rows.len() {
        #[cfg(verus_keep_ghost)]
        proof! { reveal_with_fuel(pending,2); }
        let (present, restored, covered) = rows[i];
        if raw(!covered, present, restored) {
            count += 1;
        }
        i += 1;
    }
    count
}

#[cfg_attr(verus_keep_ghost, verus_spec(counts => ensures
    counts.is_some() == (cache <= restored && present + restored <= requested),
    counts matches Some((release, missed)) ==> cache + release == restored
        && present + restored + missed == requested,
))]
fn counts(
    requested: usize,
    present: usize,
    restored: usize,
    cache: usize,
) -> Option<(usize, usize)> {
    if cache > restored || present > requested || restored > requested - present {
        None
    } else {
        Some((restored - cache, requested - present - restored))
    }
}

// A planner may miss a catalog or a particular archive. A mandatory read,
// cancellation, or an interrupted transport must propagate its own failure.
#[cfg_attr(verus_keep_ghost, verus_spec(answer =>
    requires read matches Err(error) ==> miss.requires((error,)),
    ensures
        read is Ok ==> answer == read,
        required || cancelled || interrupted ==> answer == read,
        !required && !cancelled && !interrupted ==> answer is Ok,
        read is Err && answer is Ok ==> miss.ensures((read->Err_0,), answer->Ok_0),
))]
fn recover<T, E>(
    read: Result<T, E>,
    required: bool,
    cancelled: bool,
    interrupted: bool,
    miss: impl FnOnce(E) -> T,
) -> Result<T, E> {
    match read {
        Err(error) if optional(required, cancelled, interrupted) => Ok(miss(error)),
        other => other,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn observations_default_to_current_actions_jobs_and_allow_an_explicit_override() {
        for actions in [false, true] {
            for current in [false, true] {
                assert_eq!(observing(None, actions, current), actions && current);
                assert!(observing(Some(true), actions, current));
                assert!(!observing(Some(false), actions, current));
            }
        }
    }

    #[test]
    fn cache_coverage_never_double_counts_and_reserve_boundaries_are_inclusive() {
        assert_eq!(
            misses(&[
                (true, true, true),
                (false, true, true),
                (false, false, true),
                (false, false, false)
            ]),
            1
        );
        assert_eq!(counts(11, 2, 6, 4), Some((2, 3)));
        assert_eq!(counts(9, 4, 6, 2), None);
        assert_eq!(counts(11, 0, 2, 3), None);
        assert_eq!(counts(usize::MAX, usize::MAX, 1, 0), None);
        assert!(retain(2 << 30, 6 << 30));
        assert!(!retain((2 << 30) + 1, 6 << 30));
        assert!(!retain(2 << 30, (6 << 30) - 1));
    }
}
