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

/// Git indexes its inherited configuration with signed integers. Reserve one
/// additional slot without reusing any of the caller's entries.
#[allow(dead_code)]
pub fn next_git_count(count: u32) -> (next: Option<u32>)
    ensures
        count < i32::MAX ==> next == Some((count + 1) as u32),
        count >= i32::MAX ==> next == None::<u32>,
        next matches Some(n) ==> count < n && n <= i32::MAX,
{
    if count < i32::MAX as u32 { Some(count + 1) } else { None }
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
/// A revision cannot authorize the selector or variables of another release.
#[allow(dead_code)]
pub fn paired_inspector(source: &[u8], original: &[u8], reissued: &[u8],
    original_bound: bool, reissued_bound: bool) -> (ok: bool)
    ensures ok == ((source@ == original@ && original_bound)
        || (source@ == reissued@ && reissued_bound)),
{
    (same_bytes(source, original) && original_bound)
        || (same_bytes(source, reissued) && reissued_bound)
}

/// A projected interface must have one supported, declared source and the matching release identity.
#[allow(dead_code)]
pub fn authenticated_interface(legacy: bool, certified_git: bool, pinned: bool) -> (ok: bool)
    ensures ok == (pinned && ((legacy && !certified_git) || (certified_git && !legacy))),
{
    pinned && (legacy != certified_git)
}

/// A local Git checkout must always go through the live Git and Lake checks.
#[allow(dead_code)]
pub fn use_released_ledger(known_git: bool, absent: bool, overlay: bool) -> (use_release: bool)
    ensures use_release == (known_git && absent && !overlay),
{
    known_git && absent && !overlay
}

}
