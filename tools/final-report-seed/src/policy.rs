#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (lane < lanes && kind && schema && source && report_version && compiler_version),
))]
pub fn admits_lane(
    lane: usize,
    lanes: usize,
    kind: bool,
    schema: bool,
    source: bool,
    report_version: bool,
    compiler_version: bool,
) -> bool {
    lane < lanes && kind && schema && source && report_version && compiler_version
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (mathlib_revision && mathlib_version),
))]
pub fn admits_mathlib(mathlib_revision: bool, mathlib_version: bool) -> bool {
    mathlib_revision && mathlib_version
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (report_inputs && matching_key)))]
pub fn admits_member(report_inputs: bool, matching_key: bool) -> bool {
    report_inputs && matching_key
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result is Some) == (lane < lanes@.len()),
    result matches Some(shards) ==> *shards == lanes@[lane as int],
))]
pub fn lane_shards<T>(lanes: &Vec<T>, lane: usize) -> Option<&T> {
    if lane < lanes.len() {
        Some(&lanes[lane])
    } else {
        None
    }
}
