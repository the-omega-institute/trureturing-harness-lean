//! The adapter encodes each module, path, source digest and ordered imports as a JSON tuple.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
fn same_bytes(left: &[u8], right: &[u8]) -> (same: bool)
    ensures same == (left@ == right@),
{
    if left.len() != right.len() { return false; }
    let mut i = 0;
    while i < left.len()
        invariant i <= left.len(), left.len() == right.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] left@[j]) == right@[j],
        decreases left.len() - i,
    {
        if left[i] != right[i] { return false; }
        i += 1;
    }
    assert(left@ =~= right@);
    true
}

pub open spec fn exact_scope(request: Seq<Vec<u8>>, observed: Seq<Vec<u8>>) -> bool {
    request.len() > 0 && request.len() == observed.len()
        && forall|i: int| 0 <= i < request.len() ==> (#[trigger] request[i])@ == observed[i]@
}

/// A published fact may stop traversal only at its own version, module and input address.
pub fn use_addressed_facts(schema_matches: bool, stored_module: &[u8], requested_module: &[u8],
        stored_input: &[u8], requested_input: &[u8]) -> (hit: bool)
    ensures hit == (schema_matches && stored_module@ == requested_module@ && stored_input@ == requested_input@),
{
    schema_matches && same_bytes(stored_module, requested_module) && same_bytes(stored_input, requested_input)
}

/// Lake supplies the ordered, independently requested set. Accept exactly one matching row per entry.
pub fn complete_scope(request: &[Vec<u8>], observed: &[Vec<u8>]) -> (accepted: bool)
    ensures accepted == exact_scope(request@, observed@),
{
    if request.is_empty() || request.len() != observed.len() { return false; }
    let mut i = 0;
    while i < request.len()
        invariant i <= request.len(), request.len() == observed.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] request@[j])@ == observed@[j]@,
        decreases request.len() - i,
    {
        if !same_bytes(&request[i], &observed[i]) { return false; }
        i += 1;
    }
    true
}
}
