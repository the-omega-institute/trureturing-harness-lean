#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq))]
pub enum Membership {
    Present,
    Absent,
    Failed(i32),
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (checker && verifier)
))]
pub fn deposit_ready(checker: bool, verifier: bool) -> bool {
    checker && verifier
}

// The caller observes the directory entry without following a final link.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (regular && executable)
))]
pub fn usable_companion(regular: bool, executable: bool) -> bool {
    regular && executable
}
