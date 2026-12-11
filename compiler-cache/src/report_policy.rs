#![allow(unexpected_cfgs)]
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

#[cfg_attr(verus_keep_ghost, verus_spec(same => ensures same == (left@ == right@)))]
fn same_bytes(left: &[u8], right: &[u8]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= left.len(), left.len() == right.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] left@[j]) == right@[j],
        decreases left.len() - i,
    ))]
    while i < left.len() {
        if left[i] != right[i] {
            return false;
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(left@ =~= right@); }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(missing => ensures missing == (
    exit_code == 1 && http_status == Some(404u16) && github_status == Some(404u16)
    && message@ == "Not Found".spec_bytes()
)))]
pub fn missing_report_release(
    exit_code: i32,
    http_status: Option<u16>,
    github_status: Option<u16>,
    message: &[u8],
) -> bool {
    exit_code == 1
        && matches!(http_status, Some(404))
        && matches!(github_status, Some(404))
        && same_bytes(message, "Not Found".as_bytes())
}

#[cfg_attr(verus_keep_ghost, verus_spec(bound => ensures bound == (
    expected.len() == actual.len() &&
    (forall|i: int| 0 <= i < expected.len() ==> (#[trigger] expected@[i])@ == actual@[i]@)
)))]
pub fn bind_fields(expected: &[&[u8]], actual: &[&[u8]]) -> bool {
    if expected.len() != actual.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= expected.len(), expected.len() == actual.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] expected@[j])@ == actual@[j]@,
        decreases expected.len() - i,
    ))]
    while i < expected.len() {
        if !same_bytes(expected[i], actual[i]) {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(bound => ensures bound == (
    required_len > 0 && required_len == measured_len &&
    required_sha.len() == 64 && required_sha@ == measured_sha@
)))]
pub fn bind_archive(
    required_len: u64,
    required_sha: &[u8],
    measured_len: u64,
    measured_sha: &[u8],
) -> bool {
    required_len > 0
        && required_len == measured_len
        && required_sha.len() == 64
        && same_bytes(required_sha, measured_sha)
}

#[cfg_attr(verus_keep_ghost, verus_spec(selected => ensures selected == (
    (exists|i: int| 0 <= i < includes.len() && #[trigger] includes@[i]) &&
    !(exists|i: int| 0 <= i < excludes.len() && #[trigger] excludes@[i])
)))]
pub fn selected(includes: &[bool], excludes: &[bool]) -> bool {
    any_match(includes) && !any_match(excludes)
}

#[cfg_attr(verus_keep_ghost, verus_spec(found => ensures found == (
    exists|i: int| 0 <= i < matches.len() && #[trigger] matches@[i]
)))]
fn any_match(matches: &[bool]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= matches.len(), forall|j: int| 0 <= j < i ==> !(#[trigger] matches@[j]),
        decreases matches.len() - i,
    ))]
    while i < matches.len() {
        if matches[i] {
            return true;
        }
        i += 1;
    }
    false
}
#[cfg_attr(verus_keep_ghost, verus_spec(bound => ensures bound == (
    manifest == indexed && unpacked as int == 1 + 3 * indexed as int
)))]
pub fn bind_archive_members(indexed: usize, manifest: usize, unpacked: u64) -> bool {
    let count = manifest as u64;
    manifest == indexed && count <= (u64::MAX - 1) / 3 && unpacked == 1 + 3 * count
}
