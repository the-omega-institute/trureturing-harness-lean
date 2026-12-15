//! The adapter encodes each module, path, source digest and ordered imports as a JSON tuple.
#![allow(unexpected_cfgs)]
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
#[allow(dead_code)]
pub fn supplementary(code: u32) -> (pair: Option<(u32,u32)>)
    ensures
        pair.is_some() == (0x10000 <= code <= 0x10ffff),
        match pair {
            Some((high, low)) => 0xd800 <= high <= 0xdbff
                && 0xdc00 <= low <= 0xdfff
                && code as int == 0x10000 + (high as int - 0xd800) * 1024 + (low as int - 0xdc00),
            None => true,
        },
{
    if code < 0x10000 || code > 0x10ffff { return None; }
    let value = code - 0x10000;
    Some((0xd800 + value / 1024, 0xdc00 + value % 1024))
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

#[allow(dead_code)]
pub fn utility_matches(
    expected: Option<&[u8]>, observed: Option<&[u8]>,
) -> (accepted: bool)
    ensures accepted == match (expected, observed) {
        (Some(a), Some(b)) => a@ == b@,
        (None, None) => true,
        _ => false,
    },
{
    match (expected, observed) {
        (Some(a), Some(b)) => same_bytes(a, b),
        (None, None) => true,
        _ => false,
    }
}

#[allow(dead_code)]
pub fn matches_provenance(
    schema: &[u8], required_schema: &[u8], recorded_sha: &[u8], report_sha: &[u8],
    recorded: &[u8], current: &[u8], expected: Option<&[u8]>,
) -> (accepted: bool)
    ensures accepted == (schema@ == required_schema@ && recorded_sha@ == report_sha@
        && recorded@ == current@
        && match expected { Some(data) => data@ == current@, None => true }),
{
    same_bytes(schema, required_schema) && same_bytes(recorded_sha, report_sha)
        && same_bytes(recorded, current)
        && match expected { Some(data) => same_bytes(data, current), None => true }
}

/// A native trace may prefix the literal Lake caption with the producing checkout.
pub fn matches_file_caption(label: &[u8], literal: &[u8]) -> (valid: bool)
    ensures valid == (0 < literal.len() <= label.len()
        && (literal.len() == label.len() || label@[label.len() - literal.len() - 1] == 47)
        && forall|j: int| 0 <= j < literal.len() ==>
            label@[label.len() - literal.len() + j] == #[trigger] literal@[j]),
{
    if literal.is_empty() || literal.len() > label.len() { return false; }
    let start = label.len() - literal.len();
    if start > 0 && label[start - 1] != 47 { return false; }
    let mut i = 0;
    while i < literal.len()
        invariant i <= literal.len(), start == label.len() - literal.len(),
            forall|j: int| 0 <= j < i ==> label@[start + j] == #[trigger] literal@[j],
        decreases literal.len() - i,
    {
        if label[start + i] != literal[i] { return false; }
        i += 1;
    }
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
    lower_hex(revision, 40)
}

#[allow(dead_code)]
pub fn lower_hex(revision: &[u8], size: usize) -> (valid: bool)
    ensures valid == (revision.len() == size && forall|i: int| 0 <= i < revision.len()
        ==> (48 <= #[trigger] revision@[i] <= 57 || 97 <= revision@[i] <= 102)),
{
    if revision.len() != size { return false; }
    let mut i = 0;
    while i < revision.len()
        invariant i <= revision.len(), revision.len() == size,
            forall|j: int| 0 <= j < i ==> (48 <= #[trigger] revision@[j] <= 57 || 97 <= revision@[j] <= 102),
        decreases revision.len() - i,
    {
        let c = revision[i];
        if !(48 <= c && c <= 57 || 97 <= c && c <= 102) { return false; }
        i += 1;
    }
    true
}

#[allow(dead_code)]
pub fn valid_binding(module: &[u8], owner: &[u8], name: &[u8], fresh: bool) -> (ok: bool)
    ensures ok == (module@ == owner@ && name.len() > 0 && fresh),
{
    same_bytes(module, owner) && !name.is_empty() && fresh
}

#[allow(dead_code)]
pub fn matches_origin(
    module: &[u8], reported: &[u8], projected: &[u8], digest: &[u8], recorded: &[u8],
) -> (ok: bool)
    ensures ok == (module@ == reported@ && module@ == projected@ && digest@ == recorded@),
{
    same_bytes(module, reported) && same_bytes(module, projected) && same_bytes(digest, recorded)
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

#[derive(PartialEq, Eq)]
#[allow(dead_code)]
pub enum MaterialCheck {
    Reject,
    Full,
    Digest,
}

/// Only a matching protected row may omit material, and explicit roots require it.
#[allow(dead_code)]
pub fn protected_materials(
    selected: Option<&[u8]>,
    digest: &[u8],
    root: bool,
    missing: bool,
) -> (check: MaterialCheck)
    ensures
        match check {
            MaterialCheck::Reject => match selected {
                Some(expected) => expected@ != digest@ || (root && missing),
                None => missing,
            },
            MaterialCheck::Full => selected is None && !missing,
            MaterialCheck::Digest => match selected {
                Some(expected) => expected@ == digest@ && (!root || !missing),
                None => false,
            },
        },
{
    match selected {
        Some(expected) => {
            if !same_bytes(expected, digest) || (root && missing) {
                MaterialCheck::Reject
            } else {
                MaterialCheck::Digest
            }
        }
        None => if missing { MaterialCheck::Reject } else { MaterialCheck::Full },
    }
}
}
