//! The adapter encodes each module, path, source digest and ordered imports as a JSON tuple.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// A group moves as a whole when appending its new roots would exceed a nonempty batch's budget.
#[allow(dead_code)]
pub fn split_before_group(has_targets: bool, used: usize, extra: usize, limit: usize) -> (split: bool)
    ensures split == (has_targets && used as int + extra as int > limit as int),
{
    has_targets && (used > limit || extra > limit - used)
}

pub fn same_bytes(left: &[u8], right: &[u8]) -> (same: bool)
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

#[derive(Default)]
#[allow(dead_code)]
pub struct PreparationMember {
    pub requested: bool,
    pub dependency: bool,
    pub imported: bool,
    pub runtime: bool,
}

impl PreparationMember {
    pub open spec fn needed(self) -> bool {
        self.requested || (self.dependency && !self.imported) || self.runtime
    }
}

/// Mark exactly the required targets in the supplied module order.
#[allow(dead_code)]
pub fn preparation_mask(members: &[PreparationMember]) -> (out: Vec<bool>)
    ensures
        out.len() == members.len(),
        forall|i: int| 0 <= i < members.len() ==> (#[trigger] out@[i]) == members@[i].needed(),
{
    let mut out: Vec<bool> = Vec::new();
    while out.len() < members.len()
        invariant
            out.len() <= members.len(),
            forall|k: int| 0 <= k < out.len() ==> (#[trigger] out@[k]) == members@[k].needed(),
        decreases members.len() - out.len(),
    {
        let member = &members[out.len()];
        out.push(member.requested || (member.dependency && !member.imported) || member.runtime);
    }
    out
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
}
