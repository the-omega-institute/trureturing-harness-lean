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

/// Lake pins accepted by offline Reg admission are full lowercase Git SHA-1 identifiers.
#[allow(dead_code)]
pub fn exact_oid(revision: &[u8]) -> (valid: bool)
    ensures valid == (revision.len() == 40 && forall|i: int| 0 <= i < revision.len()
        ==> (48 <= #[trigger] revision@[i] <= 57 || 97 <= revision@[i] <= 102)),
{
    if revision.len() != 40 { return false; }
    let mut i = 0;
    while i < revision.len()
        invariant i <= revision.len(), revision.len() == 40,
            forall|j: int| 0 <= j < i ==> (48 <= #[trigger] revision@[j] <= 57 || 97 <= revision@[j] <= 102),
        decreases revision.len() - i,
    {
        let c = revision[i];
        if !(48 <= c && c <= 57 || 97 <= c && c <= 102) { return false; }
        i += 1;
    }
    true
}

/// Lake supplies the ordered, independently requested set. Accept exactly one matching row per entry.
pub fn complete_scope(request: &[Vec<u8>], observed: &[Vec<u8>]) -> (accepted: bool)
    ensures accepted == (request.len() > 0 && request.len() == observed.len()
        && forall|i: int| 0 <= i < request.len() ==> (#[trigger] request@[i])@ == observed@[i]@),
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

/// A positional Lean response covers all requested modules exactly once and has no parse errors.
#[allow(dead_code)]
pub fn complete_headers(requested: usize, errors: &[usize]) -> (valid: bool)
    ensures valid == (errors.len() == requested && forall|i: int| 0 <= i < errors.len() ==> (#[trigger] errors@[i]) == 0),
{
    if errors.len() != requested { return false; }
    let mut i = 0;
    while i < errors.len()
        invariant i <= errors.len(), forall|j: int| 0 <= j < i ==> (#[trigger] errors@[j]) == 0,
        decreases errors.len() - i,
    {
        if errors[i] != 0 { return false; }
        i += 1;
    }
    true
}
}
