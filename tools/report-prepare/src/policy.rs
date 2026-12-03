#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Unset and empty producer selections both request the host's default build.
#[cfg_attr(verus_keep_ghost, verus_spec(build => ensures
    build == (selection.len() == 0)))]
pub fn needs_producer_build(selection: &[u8]) -> bool {
    selection.is_empty()
}

/// POSIX wait observations supplied by the process runner are either an exit
/// code or a terminating signal, just as in Python's subprocess.returncode.
#[cfg_attr(verus_keep_ghost, verus_spec(code => requires
    -127 <= wait_result && wait_result <= 255,
    ensures 0 <= code && code <= 255,
            wait_result >= 0 ==> code == wait_result,
            wait_result < 0 ==> code as int == 128 - wait_result as int))]
pub fn process_code(wait_result: i32) -> i32 {
    if wait_result < 0 {
        128 - wait_result
    } else {
        wait_result
    }
}
