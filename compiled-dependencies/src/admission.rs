#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// A guarded build can produce fresh compiler output in a checkout without a restored cache.
pub fn can_run_reader(successfully_built: bool, reader_present: bool, restored: bool)
    -> (result: bool)
    ensures result == (reader_present && (successfully_built || restored)),
{
    reader_present && (successfully_built || restored)
}

pub fn exact_count(domain_complete: bool, acquired: bool, gaps: usize, users: usize)
    -> (result: Option<usize>)
    ensures result == if domain_complete && acquired && gaps == 0 { Some(users) } else { None },
{
    if domain_complete && acquired && gaps == 0 { Some(users) } else { None }
}
}
