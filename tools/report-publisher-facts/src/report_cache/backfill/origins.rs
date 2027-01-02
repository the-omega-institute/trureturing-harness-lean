//! Follow protected physical seeds back to complete compiler units.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// A partial match is never enough, even when the mismatched member has no
// Report inputs. Stop at the first negative or failed observation.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires forall|j: usize| j < count ==> #[trigger] matches.requires((j,)),
    ensures match result {
        Ok(true) => count > 0 && forall|j: usize| j < count ==>
            #[trigger] matches.ensures((j,), Ok(true)),
        Ok(false) => count == 0 || exists|j: usize| j < count &&
            #[trigger] matches.ensures((j,), Ok(false)) &&
            (forall|k: usize| k < j ==> #[trigger] matches.ensures((k,), Ok(true))),
        Err(e) => exists|j: usize| j < count &&
            #[trigger] matches.ensures((j,), Err(e)) &&
            (forall|k: usize| k < j ==> #[trigger] matches.ensures((k,), Ok(true))),
    },
))]
fn whole_unit<E>(count: usize, matches: impl Fn(usize) -> Result<bool, E>) -> Result<bool, E> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= count,
            forall|j: usize| j < count ==> #[trigger] matches.requires((j,)),
            forall|j: usize| j < i ==> #[trigger] matches.ensures((j,), Ok(true)),
        decreases count - i,
    ))]
    while i < count {
        match matches(i) {
            Ok(true) => i += 1,
            Ok(false) => return Ok(false),
            Err(e) => return Err(e),
        }
    }
    Ok(count > 0)
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn demand_prefix(roots: Seq<(bool, bool)>, n: nat) -> Seq<usize>
        recommends n <= roots.len()
        decreases n,
    {
        if n == 0 {
            Seq::empty()
        } else {
            let i = n - 1;
            let prior = demand_prefix(roots, i as nat);
            if roots[i].0 && !roots[i].1 { prior.push(i as usize) } else { prior }
        }
    }
}

// Preserve the encounter order of uncovered roots with producer facts.
#[cfg_attr(verus_keep_ghost, verus_spec(indices =>
    ensures indices@ == demand_prefix(roots@, roots@.len()),
))]
fn demanded_indices(roots: &[(bool, bool)]) -> Vec<usize> {
    let mut indices = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= roots.len(), indices@ == demand_prefix(roots@, i as nat),
        decreases roots.len() - i,
    ))]
    while i < roots.len() {
        if roots[i].0 && !roots[i].1 {
            indices.push(i);
        }
        i += 1;
    }
    indices
}

mod native;
#[cfg(not(verus_keep_ghost))]
pub(super) use native::{content_roots, History};

// The test module uses private native fixtures in Cargo builds.
#[cfg(verus_keep_ghost)]
mod tests;
