#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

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
