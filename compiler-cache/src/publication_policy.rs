//! Admission rules shared by the addressed publication CLI and the Verus proof.
//!
//! The CLI decodes GitHub and compiler records and supplies their named fields.
//! Git/GitHub observations, JSON decoding, key computation and staged I/O are
//! outside this policy. Byte strings retain the identifiers from those records.
#![allow(unexpected_cfgs)]
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

pub(crate) use crate::publication_bytes::{equal_bytes, joined, lowercase_hex, report_digest};

#[cfg(not(verus_keep_ghost))]
pub(crate) const REPORT_OWNERS_ASSET: &str = "report-compiler-owners-v1.json";

#[cfg_attr(verus_keep_ghost, verus_spec(owners => ensures
    owners == (name@ == "report-compiler-owners-v1.json".spec_bytes()),
))]
pub(crate) fn is_report_owners_asset(name: &[u8]) -> bool {
    equal_bytes(name, "report-compiler-owners-v1.json".as_bytes())
}

#[cfg_attr(verus_keep_ghost, verus_spec(skip => ensures
    skip == (starter || (!exists && count >= 900))
))]
pub(crate) fn occupied_part(exists: bool, starter: bool, count: usize) -> bool {
    starter || (!exists && count >= 900)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (members && fingerprint),
))]
pub(crate) fn group_matches(members: bool, fingerprint: bool) -> bool {
    members && fingerprint
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (members && fingerprint && assembly && (!report || key)),
))]
fn receipt_matches(
    members: bool,
    fingerprint: bool,
    assembly: bool,
    report: bool,
    key: bool,
) -> bool {
    group_matches(members, fingerprint) && assembly && (!report || key)
}

// Physical identity is confirmed by the planner, independently of semantic
// reuse. A carried row may live in a much older publication.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn matches_plan(
    row: &serde_json::Value,
    shard: &serde_json::Value,
    report: bool,
) -> bool {
    receipt_matches(
        row["members"] == shard["members"],
        row["fingerprint"] == shard["fingerprint"],
        shard.get("assembly").is_none() || row["assembly"] == shard["assembly"],
        report,
        shard["key"].is_string() && row["key"] == shard["key"],
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (
    value@.len() == 40 && forall|j: int| 0 <= j < value@.len() ==>
        (('0' as u8) <= (#[trigger] value@[j]) <= ('9' as u8) || ('a' as u8) <= value@[j] <= ('f' as u8))
)))]
pub fn commit_id(value: &[u8]) -> bool {
    lowercase_hex(value, 40)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result is Some ==> (
        result->Some_0 < names.len()
        && names@[result->Some_0 as int]@ == "mathlib".spec_bytes()
        && forall|j: int| 0 <= j < names.len() && j != result->Some_0 ==>
            (#[trigger] names@[j])@ != "mathlib".spec_bytes()
    ),
))]
pub fn resolved_mathlib(names: &[&[u8]]) -> Option<usize> {
    let name = "mathlib".as_bytes();
    let mut found = names.len();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= names.len(), found == names.len() || found < i,
            name@ == "mathlib".spec_bytes(),
            forall|j: int| 0 <= j < i ==> ((#[trigger] names@[j])@ == name@) == (j == found),
        decreases names.len() - i,
    ))]
    while i < names.len() {
        if equal_bytes(names[i], name) {
            if found < names.len() {
                return None;
            }
            found = i;
        }
        i += 1;
    }
    if found < names.len() {
        #[cfg(verus_keep_ghost)]
        proof! { assert(names@[found as int]@ == name@); }
        Some(found)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == {
    let prefix = "lean-modules-".spec_bytes();
    let suffix = if report { "-report".spec_bytes() } else { "".spec_bytes() };
    let rest = version@.subrange(prefix.len() as int, version@.len() as int);
    source@.len() == 40
    && (forall|j: int| 0 <= j < source@.len() ==>
        (('0' as u8) <= (#[trigger] source@[j]) <= ('9' as u8) || ('a' as u8) <= source@[j] <= ('f' as u8)))
    && prefix.len() <= version@.len()
    && version@.subrange(0, prefix.len() as int) == prefix
    && rest.len() == source@.len() + suffix.len()
    && rest.subrange(0, source@.len() as int) == source@
    && rest.subrange(source@.len() as int, rest.len() as int) == suffix
}))]
pub fn addressed_tag(version: &[u8], source: &[u8], report: bool) -> bool {
    let prefix = "lean-modules-".as_bytes();
    if !commit_id(source) || version.len() < prefix.len() {
        return false;
    }
    let suffix = if report {
        "-report".as_bytes()
    } else {
        "".as_bytes()
    };
    equal_bytes(&version[0..prefix.len()], prefix)
        && joined(&version[prefix.len()..version.len()], source, suffix)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (
    expected_head@ == head@ && status@.len() == 0
)))]
pub fn clean_checkout(expected_head: &[u8], head: &[u8], status: &[u8]) -> bool {
    equal_bytes(expected_head, head) && status.is_empty()
}

pub struct Release<'a> {
    pub tag: &'a [u8],
    pub draft: bool,
    pub prerelease: bool,
    pub reference: &'a [u8],
    pub object_type: &'a [u8],
    pub object_sha: &'a [u8],
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (
    release.tag@ == version@ && !release.draft && !release.prerelease
    && release.reference@.len() == "refs/tags/".spec_bytes().len() + version@.len()
    && release.reference@.subrange(0, "refs/tags/".spec_bytes().len() as int) == "refs/tags/".spec_bytes()
    && release.reference@.subrange("refs/tags/".spec_bytes().len() as int,
        release.reference@.len() as int) == version@
    && release.object_type@ == "commit".spec_bytes() && release.object_sha@ == source@
)))]
pub fn release_matches(version: &[u8], source: &[u8], release: &Release<'_>) -> bool {
    equal_bytes(release.tag, version)
        && !release.draft
        && !release.prerelease
        && joined(release.reference, "refs/tags/".as_bytes(), version)
        && equal_bytes(release.object_type, "commit".as_bytes())
        && equal_bytes(release.object_sha, source)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (
    name@ == "index.json".spec_bytes()
    && label@ == if report { "verified-report-index".spec_bytes() } else { "verified-compiler-index".spec_bytes() }
)))]
pub fn verified_index(name: &[u8], label: &[u8], report: bool) -> bool {
    let expected = if report {
        "verified-report-index"
    } else {
        "verified-compiler-index"
    };
    equal_bytes(name, "index.json".as_bytes()) && equal_bytes(label, expected.as_bytes())
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (
    lean_path@.len() == 0 && lean_src_path@.len() == 0 && lean_sysroot@.len() == 0 && lean_opts@.len() == 0
)))]
pub fn unoverridden(
    lean_path: &[u8],
    lean_src_path: &[u8],
    lean_sysroot: &[u8],
    lean_opts: &[u8],
) -> bool {
    lean_path.is_empty()
        && lean_src_path.is_empty()
        && lean_sysroot.is_empty()
        && lean_opts.is_empty()
}

/// Metadata and provenance are obtained from the consuming checkout's pinned reader.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (
    physical && requested_scope@ == manifest_scope@ && (!strict || head@ != producer@)
)))]
pub fn inspect_sparse_base(
    physical: bool,
    requested_scope: &[u8],
    manifest_scope: &[u8],
    strict: bool,
    head: &[u8],
    producer: &[u8],
) -> bool {
    physical
        && equal_bytes(requested_scope, manifest_scope)
        && (!strict || !equal_bytes(head, producer))
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (
    verified && (!indexed || manifest_lake@ == current_lake@)
)))]
pub fn accept_verification_base(
    verified: bool,
    indexed: bool,
    manifest_lake: &[u8],
    current_lake: &[u8],
) -> bool {
    verified && (!indexed || equal_bytes(manifest_lake, current_lake))
}

/// The compatibility reader authenticates each supported layout against its own partition.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (
    supported && (!strict || head@ != producer@)
)))]
pub fn inspect_compatible_base(
    supported: bool,
    strict: bool,
    head: &[u8],
    producer: &[u8],
) -> bool {
    supported && (!strict || !equal_bytes(head, producer))
}

/// Compare the downloaded manifest identity with the checkout's selected Release.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (
    selected_producer@ == manifest_producer@ && selected_digest@ == downloaded_digest@
)))]
pub fn selected_verification_base(
    selected_producer: &[u8],
    manifest_producer: &[u8],
    selected_digest: &[u8],
    downloaded_digest: &[u8],
) -> bool {
    equal_bytes(selected_producer, manifest_producer)
        && equal_bytes(selected_digest, downloaded_digest)
}

/// The protected installer can plan a sparse restore only from native physical volumes.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (physical && native && requested)))]
pub fn sparse_verification_install(physical: bool, native: bool, requested: bool) -> bool {
    physical && native && requested
}

/// The authenticated draft locator must refer to the staged tag before it supplies recovery inputs.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (id > 0 && draft && expected@ == actual@)))]
pub fn verification_draft(expected: &[u8], actual: &[u8], id: u64, draft: bool) -> bool {
    id > 0 && draft && equal_bytes(expected, actual)
}

/// Both independent recoveries must finish before the indexed verification draft becomes public.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (
    identified && modules > 0 && bytes > 0 && bytes < archive && identical && installed
)))]
pub fn promote_verification(
    identified: bool,
    modules: u64,
    bytes: u64,
    archive: u64,
    identical: bool,
    installed: bool,
) -> bool {
    identified && modules > 0 && bytes > 0 && bytes < archive && identical && installed
}

/// Retirement is only available for physical publications after the current immutable snapshot was read back.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (
    expected@ == actual@ && !draft && confirmed && physical && previous@.len() > 0
)))]
pub fn retire_verification(
    expected: &[u8],
    actual: &[u8],
    draft: bool,
    confirmed: bool,
    physical: bool,
    previous: &[u8],
) -> bool {
    equal_bytes(expected, actual) && !draft && confirmed && physical && !previous.is_empty()
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (archive || registered),
))]
pub fn guard_public_install(archive: bool, registered: bool) -> bool {
    archive || registered
}

pub enum PublicPreflight {
    WrongDestination,
    ExplicitSource,
    ReadManifest,
    MalformedPackages,
    InvalidMathlib,
    SharedPublication,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result is WrongDestination) == !shared,
    (result is ExplicitSource) == (shared && explicit),
    (result is ReadManifest) == (shared && !explicit && !read),
    (result is MalformedPackages) == (shared && !explicit && read && !packages),
    (result is InvalidMathlib) == (shared && !explicit && read && packages && !revision),
    (result is SharedPublication) == (shared && !explicit && read && packages && revision),
))]
pub fn public_preflight(
    shared: bool,
    explicit: bool,
    read: bool,
    packages: bool,
    revision: bool,
) -> PublicPreflight {
    if !shared {
        PublicPreflight::WrongDestination
    } else if explicit {
        PublicPreflight::ExplicitSource
    } else if !read {
        PublicPreflight::ReadManifest
    } else if !packages {
        PublicPreflight::MalformedPackages
    } else if !revision {
        PublicPreflight::InvalidMathlib
    } else {
        PublicPreflight::SharedPublication
    }
}

/// Each Release observation advances only the operation that requested it.
pub enum CustomAction {
    CheckSource,
    Inspect,
    RefuseDraft,
    RefuseExisting,
    ValidateExisting,
    Exists,
    Pack,
    Create,
    Upload,
    Promote,
    ReadBack,
    Recover,
    Recovered,
    Prune,
    Invalid,
}

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(rename_all = "snake_case"))]
pub enum CustomObservation {
    Source,
    Missing,
    Draft,
    Existing,
    Validated,
    Packed,
    Created,
    Uploaded,
    Promoted,
    Confirmed,
    Failed,
    Installed,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result is Inspect) == (previous is CheckSource && observation is Source),
    (result is RefuseDraft) == (previous is Inspect && observation is Draft),
    (result is ValidateExisting) == (!candidate && previous is Inspect && observation is Existing),
    (result is RefuseExisting) == (candidate && previous is Inspect && observation is Existing),
    (result is Exists) == (previous is ValidateExisting && observation is Validated),
    (result is Pack) == (previous is Inspect && observation is Missing),
    (result is Create) == (previous is Pack && observation is Packed),
    (result is Upload) == (previous is Create && observation is Created),
    (result is Promote) == (previous is Upload && observation is Uploaded),
    (result is ReadBack) == (!candidate && previous is Promote && observation is Promoted),
    (result is Recover) == (candidate && previous is Promote && observation is Promoted),
    (result is Recovered) == (candidate && previous is Recover && observation is Installed),
    (result is Prune) == (!candidate && previous is ReadBack && observation is Confirmed),
))]
pub fn custom_v4_next(
    previous: &CustomAction,
    observation: &CustomObservation,
    candidate: bool,
) -> CustomAction {
    use CustomAction as A;
    use CustomObservation as O;
    match (previous, observation) {
        (A::CheckSource, O::Source) => A::Inspect,
        (A::Inspect, O::Draft) => A::RefuseDraft,
        (A::Inspect, O::Existing) => {
            if candidate {
                A::RefuseExisting
            } else {
                A::ValidateExisting
            }
        }
        (A::ValidateExisting, O::Validated) => A::Exists,
        (A::Inspect, O::Missing) => A::Pack,
        (A::Pack, O::Packed) => A::Create,
        (A::Create, O::Created) => A::Upload,
        (A::Upload, O::Uploaded) => A::Promote,
        (A::Promote, O::Promoted) => {
            if candidate {
                A::Recover
            } else {
                A::ReadBack
            }
        }
        (A::Recover, O::Installed) if candidate => A::Recovered,
        (A::ReadBack, O::Confirmed) if !candidate => A::Prune,
        _ => A::Invalid,
    }
}

/// Remote errors after local admission are optional. Encoding and local observation errors remain hard.
#[cfg_attr(verus_keep_ghost, verus_spec(code => ensures code == if candidate { 1u8 } else if phase is CheckSource || phase is Pack { 2u8 } else { 0u8 }))]
pub fn custom_v4_failure(phase: &CustomAction, candidate: bool) -> u8 {
    if candidate {
        return 1;
    }
    match phase {
        CustomAction::CheckSource | CustomAction::Pack => 2,
        _ => 0,
    }
}
