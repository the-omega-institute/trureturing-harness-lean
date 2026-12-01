#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// A receipt can confirm only this exact requested physical claim.
pub fn matches_claim(bytes: u64, request: &[u8], seen_bytes: u64, observed: &[u8]) -> (matches: bool)
    ensures matches == (bytes == seen_bytes && request@ == observed@),
{
    if bytes != seen_bytes || request.len() != observed.len() {
        return false;
    }
    let mut i = 0;
    while i < request.len()
        invariant i <= request.len(), request.len() == observed.len(),
            forall |j: int| 0 <= j < i ==> request@[j] == observed@[j],
        decreases request.len() - i,
    {
        if request[i] != observed[i] {
            return false;
        }
        i += 1;
    }
    assert(request@ =~= observed@);
    true
}
}
