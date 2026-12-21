//! Shared distribution for compiler shards and persistent Report owners.
#[cfg(not(verus_keep_ghost))]
use std::{cmp::Reverse, error::Error};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(best => requires loads@.len() > 0,
    ensures best < loads@.len(),
        forall|i: int| 0 <= i < loads@.len() ==> loads@[best as int] <= #[trigger] loads@[i],
        forall|i: int| 0 <= i < best ==> loads@[best as int] < #[trigger] loads@[i]
))]
fn lightest(loads: &[u64]) -> usize {
    let mut best = 0;
    let mut i = 1;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant best < i, i <= loads@.len(),
            forall|j:int| 0 <= j < i ==> loads@[best as int] <= #[trigger] loads@[j],
            forall|j:int| 0 <= j < best ==> loads@[best as int] < #[trigger] loads@[j],
        decreases loads@.len() - i
    ))]
    while i < loads.len() {
        if loads[i] < loads[best] {
            best = i;
        }
        i += 1;
    }
    best
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn distribute(
    mut missing: Vec<(Reverse<u64>, String)>,
    workers: usize,
) -> Result<Vec<Vec<String>>, Box<dyn Error>> {
    if workers == 0 {
        return Err("missing workers".into());
    }
    missing.sort_unstable();
    let mut loads = vec![0u64; workers.min(missing.len())];
    let mut lanes = vec![Vec::new(); loads.len()];
    for (Reverse(size), name) in missing {
        let lane = lightest(&loads);
        loads[lane] = loads[lane]
            .checked_add(size)
            .ok_or("worker load overflow")?;
        lanes[lane].push(name);
    }
    Ok(lanes)
}
