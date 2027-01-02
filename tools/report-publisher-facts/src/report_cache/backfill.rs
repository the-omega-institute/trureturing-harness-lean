//! Recover compiler-shaped Report units under the protected publication lock.
//! An address is evidence of a cache hit. A catalog row by itself is not.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

mod native;
mod origins;
#[cfg(not(verus_keep_ghost))]
use super::reuse::Names;
#[cfg(not(verus_keep_ghost))]
type Result<T, E = Box<dyn std::error::Error>> = std::result::Result<T, E>;
#[cfg(not(verus_keep_ghost))]
type Rows = serde_json::Map<String, serde_json::Value>;
#[cfg(not(verus_keep_ghost))]
pub(crate) use native::run;
#[cfg(not(verus_keep_ghost))]
pub(super) use native::{deadline, pinned};

#[cfg(not(verus_keep_ghost))]
fn unit_row(
    key: &str,
    receipt: &serde_json::Value,
    mathlib: &serde_json::Value,
    targets: &serde_json::Value,
    names: &Names,
    facts: &serde_json::Value,
) -> Result<serde_json::Value> {
    let members: Vec<_> = names.iter().map(|n| (n, &targets[n]["key"])).collect();
    crate::inputs::unit_row(serde_json::json!([key, receipt, mathlib, members, facts]))
}

#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
enum Mode {
    Reject,
    Empty,
    History,
    Units,
}

#[cfg_attr(verus_keep_ghost, verus_spec(mode => ensures
    (mode is Reject) == (exact && !coherent),
    (mode is Empty) == (!exact && !coherent && !documents),
    (mode is History) == (!exact && !coherent && documents),
    (mode is Units) == coherent,
))]
fn mode(exact: bool, coherent: bool, documents: bool) -> Mode {
    if coherent {
        Mode::Units
    } else if exact {
        Mode::Reject
    } else if documents {
        Mode::History
    } else {
        Mode::Empty
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn positions(hits: Seq<bool>, keep: bool, n: nat) -> Seq<usize>
        recommends n <= hits.len()
        decreases n,
    {
        if n == 0 { Seq::empty() } else {
            let earlier = positions(hits, keep, (n - 1) as nat);
            if hits[n - 1] == keep { earlier.push((n - 1) as usize) } else { earlier }
        }
    }
}

// Preserve caller order in both the live prefix and the deferred upload queue.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result.0.len() + result.1.len() == hits.len(),
    forall|j: int| 0 <= j < result.0.len() ==> #[trigger] result.0@[j] < hits.len() && hits@[result.0@[j] as int],
    forall|j: int| 0 <= j < result.1.len() ==> #[trigger] result.1@[j] < hits.len() && !hits@[result.1@[j] as int],
    forall|j:int, k:int| 0 <= j < k < result.0.len() ==> result.0@[j] < result.0@[k],
    forall|j:int, k:int| 0 <= j < k < result.1.len() ==> result.1@[j] < result.1@[k],
    result.0@ == positions(hits@,true,hits@.len()),
    result.1@ == positions(hits@,false,hits@.len()),
))]
fn partition(hits: &[bool]) -> (Vec<usize>, Vec<usize>) {
    let mut live = Vec::<usize>::new();
    let mut pending = Vec::<usize>::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= hits.len(), live.len()+pending.len() == i,
            forall|j: int| 0 <= j < live.len() ==> #[trigger] live@[j] < i && hits@[live@[j] as int],
            forall|j: int| 0 <= j < pending.len() ==> #[trigger] pending@[j] < i && !hits@[pending@[j] as int],
            forall|j:int,k:int| 0 <= j < k < live.len() ==> live@[j] < live@[k],
            forall|j:int,k:int| 0 <= j < k < pending.len() ==> pending@[j] < pending@[k],
            live@ == positions(hits@,true,i as nat),
            pending@ == positions(hits@,false,i as nat),
        decreases hits.len() - i,
    ))]
    while i < hits.len() {
        #[cfg(verus_keep_ghost)]
        proof! { reveal_with_fuel(positions,2); }
        if hits[i] {
            live.push(i);
        } else {
            pending.push(i);
        }
        i += 1;
    }
    (live, pending)
}

// Only a settled write can advance past a confirmed catalog. An incomplete
// prefix with any live units must publish before the retry error is returned.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires publish.requires(()), retry.requires(()),
    ensures
        result is Ok ==> all_written && (!official || all_complete) && publish.ensures((),result),
        all_written && (!official || all_complete) ==> publish.ensures((),result),
        !all_written || (official && !all_complete) ==> result is Err &&
            ((any_live && publish.ensures((),result)) ||
            ((!any_live || publish.ensures((),Ok(()))) && retry.ensures((),result->Err_0))),
))]
fn settle<E>(
    official: bool,
    all_written: bool,
    all_complete: bool,
    any_live: bool,
    publish: impl FnOnce() -> Result<(), E>,
    retry: impl FnOnce() -> E,
) -> Result<(), E> {
    if all_written && (!official || all_complete) {
        return publish();
    }
    if any_live {
        publish()?;
    }
    Err(retry())
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn exact_backfill_requires_a_coherent_plan_even_when_no_documents_exist() {
        assert_eq!(mode(true, false, false), Mode::Reject);
        assert_eq!(mode(false, false, false), Mode::Empty);
        assert_eq!(mode(false, false, true), Mode::History);
        assert_eq!(mode(true, true, true), Mode::Units);
    }
    #[test]
    fn noncontiguous_hits_reconcile_in_original_order_before_sixteen_cold_writes() {
        let hits: Vec<_> = (0..20).map(|i| matches!(i, 0 | 4 | 16)).collect();
        let (live, cold) = partition(&hits);
        assert_eq!(live, [0, 4, 16]);
        assert_eq!(
            cold.chunks(16).map(|v| v.len()).collect::<Vec<_>>(),
            [16, 1]
        );
        assert_eq!(cold[16], 19);
    }
    #[test]
    fn catalog_failure_takes_precedence_over_incomplete_write() {
        assert_eq!(settle(true, false, true, true, || Err(9), || 1), Err(9));
        assert_eq!(settle(true, true, false, false, || panic!(), || 1), Err(1));
        assert_eq!(settle(true, true, false, true, || Ok(()), || 1), Err(1));
        assert!(settle(false, true, false, false, || Ok(()), || 1).is_ok());
    }
}
