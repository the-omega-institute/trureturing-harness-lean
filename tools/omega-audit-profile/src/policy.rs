#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};
#[path = "../../omega-release/src/bytes.rs"]
mod bytes;

// Each count comes from a separate import basis in the batch.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (hosted as int * 32 + paired as int * 60 >= 3840),
))]
pub fn mixed_large(hosted: usize, paired: usize) -> bool {
    hosted >= 120 || paired >= 64 || hosted * 32 + paired * 60 >= 3840
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == 2) == (hosted >= 120 || paired >= 64 || mixed),
    (result == 0) == (hosted < 60 && paired < 32 && !mixed),
    result <= 2,
))]
pub fn audit_stage(hosted: usize, paired: usize, mixed: bool) -> u8 {
    if hosted >= 120 || paired >= 64 || mixed {
        2
    } else if hosted >= 60 || paired >= 32 {
        1
    } else {
        0
    }
}

// Positive finite binary64 encodings have the same unsigned ordering as their values.
// 0x40bc200000000000 is 7,200 seconds.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (0 < bits && bits <= 0x40bc200000000000u64),
))]
pub fn admitted_allowance(bits: u64) -> bool {
    bits > 0 && bits <= 0x40bc200000000000u64
}

// Each accepted share is taken from the unassigned part of the same plan allowance.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result.is_some() == (0 < seconds <= remaining && stage <= 2
        && (stage == 0 || audit_wave) && (!deferred || (!has_deferred && stage == 0))),
    match result { Some(left) => left as int + seconds as int == remaining && left < remaining,
                   None => true },
))]
pub fn accept_share(
    remaining: u32,
    seconds: u32,
    stage: u8,
    deferred: bool,
    has_deferred: bool,
    audit_wave: bool,
) -> Option<u32> {
    if seconds == 0
        || seconds > remaining
        || stage > 2
        || (stage != 0 && !audit_wave)
        || (deferred && (has_deferred || stage != 0))
    {
        None
    } else {
        Some(remaining - seconds)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (matching_plan && matching_artifact && 1 <= plan_attempt <= current_attempt),
))]
pub fn admit_charge_origin(
    matching_plan: bool,
    matching_artifact: bool,
    plan_attempt: u64,
    current_attempt: u64,
) -> bool {
    matching_plan && matching_artifact && plan_attempt > 0 && plan_attempt <= current_attempt
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (0 < limit <= 7200 && remaining <= limit),
))]
pub fn admit_usage_balance(remaining: u32, limit: u32) -> bool {
    limit > 0 && limit <= 7200 && remaining <= limit
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result.is_some() == (0 < limit <= 7200 && unused <= limit && limit as int - unused <= balance),
    match result {
        Some(after) => after <= balance && after as int + limit == balance as int + unused,
        None => true,
    },
))]
pub fn deduct_usage(balance: u32, limit: u32, unused: u32) -> Option<u32> {
    if !admit_usage_balance(unused, limit) {
        return None;
    }
    balance.checked_sub(limit - unused)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (48 <= byte <= 57 || 97 <= byte <= 102),
))]
pub fn lowercase_hex_digit(byte: u8) -> bool {
    (48 <= byte && byte <= 57) || (97 <= byte && byte <= 102)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result.is_some() == (remaining > 0 && assigned && planned && positive_bytes
        && digest_length == 64 && lowercase_hex && version_length > 0),
    match result { Some(left) => left as int + 1 == remaining, None => true },
))]
pub fn accept_worker_result(
    remaining: usize,
    assigned: bool,
    planned: bool,
    positive_bytes: bool,
    digest_length: usize,
    lowercase_hex: bool,
    version_length: usize,
) -> Option<usize> {
    if remaining > 0
        && assigned
        && planned
        && positive_bytes
        && digest_length == 64
        && lowercase_hex
        && version_length > 0
    {
        Some(remaining - 1)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (matching && 1 <= plan_attempt <= producing <= current),
))]
pub fn admit_worker_receipt(
    matching: bool,
    plan_attempt: u64,
    producing: u64,
    current: u64,
) -> bool {
    matching && plan_attempt > 0 && plan_attempt <= producing && producing <= current
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result.is_some() == (remaining > 0 && matches_plan),
    match result { Some(left) => left as int + 1 == remaining, None => true },
))]
pub fn accept_official_identity(remaining: usize, matches_plan: bool) -> Option<usize> {
    if remaining > 0 && matches_plan {
        Some(remaining - 1)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (length_matches && declared@ == observed@),
))]
pub fn official_report_digest(length_matches: bool, declared: &[u8], observed: &[u8]) -> bool {
    length_matches && bytes::same(declared, observed)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (backend@ == "mathlib".spec_bytes() && exclusions_in_report
        && (if basis_only { members == 0 } else { members == 1 && includes_module })),
))]
pub fn official_report_members(
    backend: &[u8],
    basis_only: bool,
    members: usize,
    includes_module: bool,
    exclusions_in_report: bool,
) -> bool {
    bytes::same(backend, "mathlib".as_bytes())
        && exclusions_in_report
        && if basis_only {
            members == 0
        } else {
            members == 1 && includes_module
        }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (positive_integer && digest.len() == 64
        && (forall|i: int| 0 <= i < digest.len() ==> (48 <= #[trigger] digest@[i] <= 57 || 97 <= digest@[i] <= 102))
        && match outcome { Some(value) => value@ == kind@ ||
            (kind@ == "compile".spec_bytes() && value@ == "skipped".spec_bytes()), None => false }),
))]
pub fn official_receipt_metadata(
    kind: &[u8],
    outcome: Option<&[u8]>,
    positive_integer: bool,
    digest: &[u8],
) -> bool {
    let Some(outcome) = outcome else {
        return false;
    };
    if !(bytes::same(kind, outcome)
        || (bytes::same(kind, "compile".as_bytes()) && bytes::same(outcome, "skipped".as_bytes())))
        || !positive_integer
        || digest.len() != 64
    {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= digest.len(),
            forall|j: int| 0 <= j < i ==> (48 <= #[trigger] digest@[j] <= 57 || 97 <= digest@[j] <= 102),
        decreases digest.len() - i,
    ))]
    while i < digest.len() {
        if !lowercase_hex_digit(digest[i]) {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (match declared { Some(value) => value@ == expected@, None => false }),
))]
pub fn official_cache_id(declared: Option<&[u8]>, expected: &[u8]) -> bool {
    match declared {
        Some(value) => bytes::same(value, expected),
        None => false,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (root@ == "D5".spec_bytes() || root@ == "Reg".spec_bytes() || root@ == "Trureturing".spec_bytes()),
))]
pub fn is_project_root(root: &[u8]) -> bool {
    bytes::same(root, "D5".as_bytes())
        || bytes::same(root, "Reg".as_bytes())
        || bytes::same(root, "Trureturing".as_bytes())
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (audit || backend@ == "strict".spec_bytes() || backend@ == "reference".spec_bytes()),
))]
pub fn uses_omega_cache(audit: bool, backend: &[u8]) -> bool {
    audit
        || bytes::same(backend, "strict".as_bytes())
        || bytes::same(backend, "reference".as_bytes())
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (prefix@ == "lean-modules-".spec_bytes() && revision.len() == 40
        && forall|j: int| 0 <= j < revision.len() ==> (48 <= #[trigger] revision@[j] <= 57 || 97 <= revision@[j] <= 102)),
))]
pub fn compiler_cache_version(prefix: &[u8], revision: &[u8]) -> bool {
    if !bytes::same(prefix, "lean-modules-".as_bytes()) || revision.len() != 40 {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= revision.len(),
            forall|j: int| 0 <= j < i ==> (48 <= #[trigger] revision@[j] <= 57 || 97 <= revision@[j] <= 102),
        decreases revision.len() - i,
    ))]
    while i < revision.len() {
        if !lowercase_hex_digit(revision[i]) {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (kind@ == "compile".spec_bytes() && backend@ == "product".spec_bytes()
        && facet@ == "olean".spec_bytes()
        && (root@ == "D5".spec_bytes() || root@ == "Reg".spec_bytes())),
))]
pub fn local_compiler_product(kind: &[u8], backend: &[u8], facet: &[u8], root: &[u8]) -> bool {
    bytes::same(kind, "compile".as_bytes())
        && bytes::same(backend, "product".as_bytes())
        && bytes::same(facet, "olean".as_bytes())
        && (bytes::same(root, "D5".as_bytes()) || bytes::same(root, "Reg".as_bytes()))
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (if wave == 0 { Some(deferred) } else { None }),
))]
pub fn first_wave_tail(wave: u64, deferred: bool) -> Option<bool> {
    if wave == 0 {
        Some(deferred)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (if deferred { 3u32 } else { audit_stage }),
))]
pub fn worker_stage(deferred: bool, audit_stage: u32) -> u32 {
    if deferred {
        3
    } else {
        audit_stage
    }
}

/// Required Lake library facets for a local compiler trace (olean server, private, ir, signature).
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == ((!split || (server && private)) && (!has_ir || ir) && (!has_signature || signature)),
))]
pub fn traced_libraries(
    split: bool,
    server: bool,
    private: bool,
    has_ir: bool,
    ir: bool,
    has_signature: bool,
    signature: bool,
) -> bool {
    (!split || (server && private)) && (!has_ir || ir) && (!has_signature || signature)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (core && trace_outputs && sidecars && !bitcode),
))]
pub fn packable_seed(core: bool, trace_outputs: bool, sidecars: bool, bitcode: bool) -> bool {
    core && trace_outputs && sidecars && !bitcode
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (0 < plan && plan <= producer && producer <= current),
))]
pub fn belongs_to_attempt(plan: u64, producer: u64, current: u64) -> bool {
    plan > 0 && plan <= producer && producer <= current
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (same_build && !plugin && !bitcode),
))]
pub fn restores_local_seed(same_build: bool, plugin: bool, bitcode: bool) -> bool {
    same_build && !plugin && !bitcode
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (0 < size <= 134217728 && digest.len() == 64 &&
        forall|i: int| 0 <= i < digest.len() ==> (48 <= #[trigger] digest@[i] <= 57 || 97 <= digest@[i] <= 102)),
))]
pub fn compiler_index_metadata(size: u64, digest: &[u8]) -> bool {
    if size == 0 || size > 134217728 || digest.len() != 64 {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= digest.len(),
            forall|j: int| 0 <= j < i ==> (48 <= #[trigger] digest@[j] <= 57 || 97 <= digest@[j] <= 102),
        decreases digest.len() - i,
    ))]
    while i < digest.len() {
        if !lowercase_hex_digit(digest[i]) {
            return false;
        }
        i += 1;
    }
    true
}

pub enum CompilerEvidence {
    Published,
    CheckMarker,
    InvalidPromotion,
}

#[cfg_attr(verus_keep_ghost, verus_spec(choice => ensures
    (choice is Published) == (verified || (uploaded && expected@ == observed@)),
    (choice is CheckMarker) == (!verified && !uploaded),
    (choice is InvalidPromotion) == (!verified && uploaded && expected@ != observed@),
))]
pub fn compiler_evidence(
    verified: bool,
    uploaded: bool,
    expected: &[u8],
    observed: &[u8],
) -> CompilerEvidence {
    if verified {
        CompilerEvidence::Published
    } else if !uploaded {
        CompilerEvidence::CheckMarker
    } else if bytes::same(expected, observed) {
        CompilerEvidence::Published
    } else {
        CompilerEvidence::InvalidPromotion
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid == (1 <= seconds <= 21600),
))]
pub fn compiler_discovery_budget(seconds: u64) -> bool {
    seconds > 0 && seconds <= 21600
}

#[cfg_attr(verus_keep_ghost, verus_spec(admitted => ensures
    admitted == (push && protected && branch && publish_ref),
))]
pub fn publish_audit(push: bool, protected: bool, branch: bool, publish_ref: bool) -> bool {
    push && protected && branch && publish_ref
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (other_fields_match && 0 < supplied && supplied < current),
))]
pub fn earlier_audit_attempt(other_fields_match: bool, supplied: u64, current: u64) -> bool {
    other_fields_match && 0 < supplied && supplied < current
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures valid == (0 < bytes <= 1024)))]
pub fn audit_producer_manifest(bytes: u64) -> bool {
    bytes > 0 && bytes <= 1024
}

// SHA-256 consumes these slices in order. External encoders supply the three JSON values.
#[cfg_attr(verus_keep_ghost, verus_spec(parts => ensures
    parts[0]@ == "[\"lean-compiler-unit-v3\",".spec_bytes(), parts[1]@ == toolchain@,
    parts[2]@ == ",".spec_bytes(), parts[3]@ == sources@, parts[4]@ == ",".spec_bytes(),
    parts[5]@ == context@, parts[6]@ == "]".spec_bytes(),
))]
pub fn compiler_unit_frame<'a>(
    toolchain: &'a [u8],
    sources: &'a [u8],
    context: &'a [u8],
) -> [&'a [u8]; 7] {
    [
        "[\"lean-compiler-unit-v3\",".as_bytes(),
        toolchain,
        ",".as_bytes(),
        sources,
        ",".as_bytes(),
        context,
        "]".as_bytes(),
    ]
}

/// Context order is product, reference overlay, strict, hosted and audit.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == Some(0usize)) == (stage == 1),
    (result == Some(1usize)) == (stage == 2 || stage == 4),
    (result == Some(2usize)) == (stage == 3),
    (result == None::<usize>) == (stage == 0 || stage >= 5),
    match result { Some(parent) => parent < stage, None => true },
))]
pub fn context_parent(stage: usize) -> Option<usize> {
    match stage {
        1 => Some(0),
        2 | 4 => Some(1),
        3 => Some(2),
        _ => None,
    }
}
