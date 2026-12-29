#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(equal => ensures equal == (arg@ == spelling@)))]
pub(crate) fn same_bytes(arg: &[u8], spelling: &[u8]) -> bool {
    if arg.len() != spelling.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= arg.len(), spelling.len() == arg.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] arg@[j] == spelling@[j],
        decreases arg.len() - i,
    ))]
    while i < arg.len() {
        if arg[i] != spelling[i] {
            return false;
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(arg@ =~= spelling@); }
    true
}
