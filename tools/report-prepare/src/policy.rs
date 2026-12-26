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

/// One observation for every name in the union of request, reports and dependencies.
/// Parsing, keyed lookup, file checks and row comparisons supply the observations.
pub struct Member {
    pub requested: bool,
    pub registered: bool,
    pub report: bool,
    pub dependency: bool,
    pub same_row: bool,
    pub registered_path: bool,
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (forall|i: int| 0 <= i < rows.len() ==>
        ((#[trigger] rows@[i]).requested ==> rows@[i].report) &&
        (rows@[i].report == (rows@[i].dependency && rows@[i].registered)) &&
        (rows@[i].report ==> rows@[i].same_row && rows@[i].registered_path))))]
pub fn complete_membership(rows: &[Member]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= rows.len(),
            forall|j: int| 0 <= j < i ==>
                ((#[trigger] rows@[j]).requested ==> rows@[j].report) &&
                (rows@[j].report == (rows@[j].dependency && rows@[j].registered)) &&
                (rows@[j].report ==> rows@[j].same_row && rows@[j].registered_path),
        decreases rows.len() - i))]
    while i < rows.len() {
        let row = &rows[i];
        if (row.requested && !row.report)
            || row.report != (row.dependency && row.registered)
            || (row.report && !(row.same_row && row.registered_path))
        {
            return false;
        }
        i += 1;
    }
    true
}
