#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
pub fn exact_count(domain_complete: bool, acquired: bool, gaps: usize, users: usize)
    -> (result: Option<usize>)
    ensures result == if domain_complete && acquired && gaps == 0 { Some(users) } else { None },
{
    if domain_complete && acquired && gaps == 0 { Some(users) } else { None }
}
}
