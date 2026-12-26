#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The default only applies to an absent variable. An empty byte string
/// is a present override and must pass the same exact-name check.
#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid == (!present || lake || direct)))]
pub fn valid_driver(present: bool, lake: bool, direct: bool) -> bool {
    !present || lake || direct
}

pub enum Route {
    Host,
    Frozen,
    Reject,
}

/// Only an absent runtime permits the independent host producer path.
#[cfg_attr(verus_keep_ghost, verus_spec(route => ensures
    (route == Route::Host) == !selected,
    (route == Route::Frozen) == (selected && runtime_ok && selector_ok),
    (route == Route::Reject) == (selected && !(runtime_ok && selector_ok))))]
pub fn route(selected: bool, runtime_ok: bool, selector_ok: bool) -> Route {
    if !selected {
        Route::Host
    } else if runtime_ok && selector_ok {
        Route::Frozen
    } else {
        Route::Reject
    }
}

/// Unset and empty producer selections both request the host's default build.
#[cfg_attr(verus_keep_ghost, verus_spec(build => ensures
    build == (selection.len() == 0)))]
pub fn needs_producer_build(selection: &[u8]) -> bool {
    selection.is_empty()
}

/// POSIX wait observations supplied by the process runner are either an exit
/// code or a terminating signal, just as in Python's subprocess.returncode.
#[cfg_attr(verus_keep_ghost, verus_spec(code => requires
    -127 <= wait_result && wait_result <= 255,
    ensures 0 <= code && code <= 255,
            wait_result >= 0 ==> code == wait_result,
            wait_result < 0 ==> code as int == 128 - wait_result as int))]
pub fn process_code(wait_result: i32) -> i32 {
    if wait_result < 0 {
        128 - wait_result
    } else {
        wait_result
    }
}

/// One observation for every name in the union of request, reports and dependencies.
/// Parsing, keyed lookup, file checks and row comparisons supply the observations.
pub struct Member {
    pub requested: bool,
    pub registered: bool,
    pub report: bool,
    pub dependency: bool,
    pub same_row: bool,
    pub registered_path: bool,
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (forall|i: int| 0 <= i < rows.len() ==>
        ((#[trigger] rows@[i]).requested ==> rows@[i].report) &&
        (rows@[i].report == (rows@[i].dependency && rows@[i].registered)) &&
        (rows@[i].report ==> rows@[i].same_row && rows@[i].registered_path))))]
pub fn complete_membership(rows: &[Member]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= rows.len(),
            forall|j: int| 0 <= j < i ==>
                ((#[trigger] rows@[j]).requested ==> rows@[j].report) &&
                (rows@[j].report == (rows@[j].dependency && rows@[j].registered)) &&
                (rows@[j].report ==> rows@[j].same_row && rows@[j].registered_path),
        decreases rows.len() - i))]
    while i < rows.len() {
        let row = &rows[i];
        if (row.requested && !row.report)
            || row.report != (row.dependency && row.registered)
            || (row.report && !(row.same_row && row.registered_path))
        {
            return false;
        }
        i += 1;
    }
    true
}

/// A skipped import can still be selected as an explicit utility target.
/// An already traversed module never needs a second header.
#[cfg_attr(verus_keep_ghost, verus_spec(ask => ensures
    ask == (!visited && (required || !excluded))))]
pub fn query_module(visited: bool, required: bool, excluded: bool) -> bool {
    !visited && (required || !excluded)
}

pub enum Resolution {
    Skip,
    Traverse,
    Reject,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == Resolution::Skip) == (!required && !member),
    (result == Resolution::Traverse) == ((required || member) && target && compiled && source && matched),
    (result == Resolution::Reject) == ((required || member) && !(target && compiled && source && matched))))]
pub fn resolve_module(
    required: bool,
    member: bool,
    target: bool,
    compiled: bool,
    source: bool,
    matched: bool,
) -> Resolution {
    if !required && !member {
        Resolution::Skip
    } else if target && compiled && source && matched {
        Resolution::Traverse
    } else {
        Resolution::Reject
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (requests > 0 && requests <= 128 && requests == replies)))]
pub fn scope_batch(requests: usize, replies: usize) -> bool {
    requests > 0 && requests <= 128 && requests == replies
}

/// The reader may change its environment while it is answering, or
/// replace an input while handling EOF. Neither observation suffices alone.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (live && collected && final_snapshot)))]
pub fn complete_read(live: bool, collected: bool, final_snapshot: bool) -> bool {
    live && collected && final_snapshot
}

/// Recheck the reader every time. Only the other two programs can use a
/// matching (file identity, output hash) observation from an earlier request.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (fresh_match || (!reader && memo_match))))]
pub fn program_matched(reader: bool, memo_match: bool, fresh_match: bool) -> bool {
    fresh_match || (!reader && memo_match)
}

/// The live reader must have verified all three programs on one
/// snapshot. The bootstrap executable never contributes a memo entry.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (programs == 3 && memo_entries == 2 && unchanged)))]
pub fn checked_programs(programs: usize, memo_entries: usize, unchanged: bool) -> bool {
    programs == 3 && memo_entries == 2 && unchanged
}

/// Every checked native program contributes exactly once. No partial result
/// survives a failed workspace reader or a changed snapshot.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (programs == 3 && memo_entries == 2 && reader_success && unchanged)))]
pub fn publish_programs(
    programs: usize,
    memo_entries: usize,
    reader_success: bool,
    unchanged: bool,
) -> bool {
    reader_success && checked_programs(programs, memo_entries, unchanged)
}

// Lake descriptors use 16 lower-case hex digits. File digests use 64.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (key.len() == length && forall|i: int| 0 <= i < key.len() ==>
        (48 <= #[trigger] key@[i] <= 57 || 97 <= key@[i] <= 102)),
))]
pub fn lower_hex(key: &[u8], length: usize) -> bool {
    if key.len() != length {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= key.len(),
            forall|j: int| 0 <= j < i ==> (48 <= #[trigger] key@[j] <= 57 || 97 <= key@[j] <= 102),
        decreases key.len() - i,
    ))]
    while i < key.len() {
        let c = key[i];
        if !(48 <= c && c <= 57 || 97 <= c && c <= 102) {
            return false;
        }
        i += 1;
    }
    true
}

// Same Lake descriptor grammar as the installed report trace reader.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (key.len() == 16 && forall|i: int| 0 <= i < key.len() ==>
        (48 <= #[trigger] key@[i] <= 57 || 97 <= key@[i] <= 102)),
))]
pub fn lake_hash(key: &[u8]) -> bool {
    lower_hex(key, 16)
}

#[derive(Clone, Copy)]
pub enum ImportKind {
    Legacy,
    Public,
    Meta,
    All,
}

/// A legacy module always consumes the legacy export. A modern importAll
/// takes precedence over the meta bit.
#[cfg_attr(verus_keep_ghost, verus_spec(kind => ensures
    (kind == ImportKind::Legacy) == !modern,
    (kind == ImportKind::All) == (modern && all),
    (kind == ImportKind::Meta) == (modern && !all && meta),
    (kind == ImportKind::Public) == (modern && !all && !meta)))]
pub fn import_kind(modern: bool, meta: bool, all: bool) -> ImportKind {
    if !modern {
        ImportKind::Legacy
    } else if all {
        ImportKind::All
    } else if meta {
        ImportKind::Meta
    } else {
        ImportKind::Public
    }
}

/// The hash does not cover labels. A full trace must have the expected tree.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (hash_matches && ((synthetic && empty) || (!synthetic && same_tree)))))]
pub fn native_matches(hash_matches: bool, synthetic: bool, empty: bool, same_tree: bool) -> bool {
    hash_matches && if synthetic { empty } else { same_tree }
}

/// A failed child ends the writer request immediately. The recorder is only
/// reachable after all four successful results, in order.
#[derive(Clone, Copy)]
pub enum Phase {
    Utility,
    Discovery,
    Selector,
    Build,
    Record,
    Failed(i32),
}

#[cfg_attr(verus_keep_ghost, verus_spec(next => ensures
    code != 0 ==> next == Phase::Failed(code),
    code == 0 ==> next == match current {
        Phase::Utility => Phase::Discovery,
        Phase::Discovery => Phase::Selector,
        Phase::Selector => Phase::Build,
        Phase::Build => Phase::Record,
        _ => current,
    }))]
pub fn after(current: Phase, code: i32) -> Phase {
    if code != 0 {
        return Phase::Failed(code);
    }
    match current {
        Phase::Utility => Phase::Discovery,
        Phase::Discovery => Phase::Selector,
        Phase::Selector => Phase::Build,
        Phase::Build => Phase::Record,
        _ => current,
    }
}

/// Only success permits another report phase. Reserved statuses and signals
/// are ordinary report failures, unlike the independent writer command.
#[cfg_attr(verus_keep_ghost, verus_spec(code => requires
    -127 <= observed && observed <= 255,
    ensures (code == 0) == (observed == 0),
            0 <= code && code < 126,
            0 < observed && observed < 126 ==> code == observed,
            observed < 0 || observed >= 126 ==> code == 1))]
pub fn report_exit(observed: i32) -> i32 {
    if observed < 0 || observed >= 126 {
        1
    } else {
        observed
    }
}

/// A successful prebuilt phase and two equivalent observations are both
/// required. A missing observation cannot authorize an aggregate.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (code == 0 && unchanged && equal)))]
pub fn accept_capture(code: i32, unchanged: bool, equal: bool) -> bool {
    code == 0 && unchanged && equal
}

pub enum Material {
    Copy,
    Reuse,
    Reject,
}

/// The producer has already checked the address. Reuse the first compressed
/// representation only for matching CRC and uncompressed length.
#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    (action == Material::Copy) == previous.is_none(),
    (action == Material::Reuse) == (previous == Some((crc,size))),
    (action == Material::Reject) == (previous.is_some() && previous != Some((crc,size)))))]
pub fn material(previous: Option<(u32, u64)>, crc: u32, size: u64) -> Material {
    match previous {
        None => Material::Copy,
        Some((x, y)) if x == crc && y == size => Material::Reuse,
        _ => Material::Reject,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (count==expected && (expected==3 || expected==5) && !duplicates && regular && !encrypted && matches_name)))]
pub fn archive_member(
    count: usize,
    expected: usize,
    duplicates: bool,
    regular: bool,
    encrypted: bool,
    matches_name: bool,
) -> bool {
    count == expected
        && (expected == 3 || expected == 5)
        && !duplicates
        && regular
        && !encrypted
        && matches_name
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (expected>0 && expected==origins && replies && assembled && written && stable)))]
pub fn assembled_bundle(
    expected: usize,
    origins: usize,
    replies: bool,
    assembled: bool,
    written: bool,
    stable: bool,
) -> bool {
    expected > 0 && expected == origins && replies && assembled && written && stable
}

/// The ordinary producer has no protected-row exemptions. Each independently
/// selected module needs a matching origin in addition to the capture checks.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (selected>0 && selected==origins && recorded && expected)))]
pub fn provenance_matches(selected: usize, origins: usize, recorded: bool, expected: bool) -> bool {
    selected > 0 && selected == origins && recorded && expected
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (success && acknowledged && stable)))]
pub fn provenance_checked(success: bool, acknowledged: bool, stable: bool) -> bool {
    success && acknowledged && stable
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (key.len() == 64 && forall|i: int| 0 <= i < key.len() ==>
        (48 <= #[trigger] key@[i] <= 57 || 97 <= key@[i] <= 102)),
))]
pub fn report_digest(key: &[u8]) -> bool {
    lower_hex(key, 64)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (!directory && !link && !encrypted && named)))]
pub fn material_member(directory: bool, link: bool, encrypted: bool, named: bool) -> bool {
    !directory && !link && !encrypted && named
}

// Each used address was read from the unique Inspector ZIP directory.
// Both readers must terminate successfully with no extra bytes.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (used == entries && canonical && verified)))]
pub fn rows_complete(used: usize, entries: usize, canonical: bool, verified: bool) -> bool {
    used == entries && canonical && verified
}

/// Install sidecars 1 through 4 before the raw report at position 0.
#[cfg_attr(verus_keep_ghost, verus_spec(index => requires
    step < 5,
    ensures index < 5, (index==0)==(step==4), step<4 ==> index==step+1))]
pub fn install_member(step: usize) -> usize {
    if step == 4 {
        0
    } else {
        step + 1
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (stable && !protected)))]
pub fn batch_candidate(stable: bool, protected: bool) -> bool {
    stable && !protected
}

/// A successful exit is the only way to advance the report producer.
#[cfg_attr(verus_keep_ghost, verus_spec(advance => ensures advance == (code == 0)))]
pub fn advance_report(code: i32) -> bool {
    code == 0
}

/// A successful caption counts only when its target is a known project
/// output with the default or Lean facet. Extraction uses a separate log.
#[cfg_attr(verus_keep_ghost, verus_spec(count => ensures
    count == (known && (default || lean))))]
pub fn count_compiled(known: bool, default: bool, lean: bool) -> bool {
    known && (default || lean)
}

/// An invalid explicit selection must fail even if another executable exists.
#[cfg_attr(verus_keep_ghost, verus_spec(search => ensures
    search == (configured_len == 0)))]
pub fn search_lake(configured_len: usize) -> bool {
    configured_len == 0
}

pub enum WorkEvent {
    Extract,
    Classify,
    Ignore,
}

/// The explicit Lake report counts discoveries independently of
/// extraction. The ordinary producer keeps its five-field record.
#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    (action == WorkEvent::Extract) == extract,
    (action == WorkEvent::Classify) == (!extract && explicit_lake && discover),
    (action == WorkEvent::Ignore) == (!extract && !(explicit_lake && discover))))]
pub fn work_event(explicit_lake: bool, extract: bool, discover: bool) -> WorkEvent {
    if extract {
        WorkEvent::Extract
    } else if explicit_lake && discover {
        WorkEvent::Classify
    } else {
        WorkEvent::Ignore
    }
}

/// A utility can extend the explicit roots only from an original root.
/// The second pass may additionally follow the first pass's inputs.
#[cfg_attr(verus_keep_ghost, verus_spec(take => ensures
    take == (original || (traversal && first_input))))]
pub fn utility_owner(original: bool, first_input: bool, traversal: bool) -> bool {
    original || (traversal && first_input)
}

// The public Inspector's addressed-fact check, shared here by address
// selection and origin comparison. No case folding or string normalization.
#[cfg_attr(verus_keep_ghost, verus_spec(same => ensures same == (left@ == right@)))]
pub fn same_fact_bytes(left: &[u8], right: &[u8]) -> bool {
    if left.len() != right.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= left.len(), left.len() == right.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] left@[j]) == right@[j],
        decreases left.len() - i))]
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

/// Bind the export to the resolved report source and all required parts.
/// The caller resolves both paths and verifies each artifact against Lake.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (report@ == compiled@ && (parts == 1 || parts == 5) && exported == parts)))]
pub fn complete_export(report: &[u8], compiled: &[u8], parts: usize, exported: usize) -> bool {
    (parts == 1 || parts == 5) && exported == parts && same_fact_bytes(report, compiled)
}

pub enum Projection {
    Direct,
    LakeZero,
    Miss,
}

/// A present receipt has sole authority. The count-only path can
/// establish the complete projection only when it is empty.
#[cfg_attr(verus_keep_ghost, verus_spec(choice => ensures
    (choice == Projection::Direct) == (receipt && matches),
    (choice == Projection::LakeZero) == (!receipt && empty && trace && sidecar && zero),
    (choice == Projection::Miss) == (!(receipt && matches) &&
        !(!receipt && empty && trace && sidecar && zero))))]
pub fn live_projection(
    receipt: bool,
    matches: bool,
    empty: bool,
    trace: bool,
    sidecar: bool,
    zero: bool,
) -> Projection {
    if receipt {
        if matches {
            Projection::Direct
        } else {
            Projection::Miss
        }
    } else if empty && trace && sidecar && zero {
        Projection::LakeZero
    } else {
        Projection::Miss
    }
}

pub enum Recovery {
    Miss,
    Keep,
    Replace,
}

/// Require the four Lake fields. Newer proofs also bind the discovery program.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (exact_fields && key && module && algorithm && projection &&
           (program.is_none() || program.unwrap()))))]
pub fn recovery_evidence(
    exact_fields: bool,
    key: bool,
    module: bool,
    algorithm: bool,
    projection: bool,
    program: Option<bool>,
) -> bool {
    exact_fields && key && module && algorithm && projection && program != Some(false)
}

/// Only a missing or successfully parsed document permits replacement.
#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    (action == Recovery::Miss) == (!readable),
    (action == Recovery::Keep) == (readable && same),
    (action == Recovery::Replace) == (readable && !same)))]
pub fn recovery(readable: bool, same: bool) -> Recovery {
    if !readable {
        Recovery::Miss
    } else if same {
        Recovery::Keep
    } else {
        Recovery::Replace
    }
}

pub enum InputPass {
    Skip,
    All,
    Missing,
}

/// An addressed hit can contribute zero members. Only covered members
/// restrict the initial production pass.
#[cfg_attr(verus_keep_ghost, verus_spec(pass => ensures
    (pass == InputPass::Skip) == (missing == 0),
    (pass == InputPass::All) == (missing > 0 && covered == 0),
    (pass == InputPass::Missing) == (missing > 0 && covered > 0)))]
pub fn input_pass(missing: usize, covered: usize) -> InputPass {
    if missing == 0 {
        InputPass::Skip
    } else if covered == 0 {
        InputPass::All
    } else {
        InputPass::Missing
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(write => ensures
    write == (current.is_none() || current.unwrap()@ != expected@)))]
pub fn replace_input(current: Option<&[u8]>, expected: &[u8]) -> bool {
    match current {
        None => true,
        Some(bytes) => !same_fact_bytes(bytes, expected),
    }
}

pub enum Address {
    Incomplete,
    Miss,
    Hit,
}

// Match the producer's short circuit: a stale schema or input is a miss
// even if later fields are absent. A needed but absent field is malformed.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == Address::Incomplete) == (
        schema.is_none() ||
        (schema == Some(true) && (input.is_none() ||
            (input.is_some() && input.unwrap()@ == key@ && module.is_none())))),
    (result == Address::Hit) == (
        schema == Some(true) && input.is_some() && input.unwrap()@ == key@ &&
        module.is_some() && module.unwrap()@ == name@),
    (result == Address::Miss) == (
        schema == Some(false) ||
        (schema == Some(true) && input.is_some() &&
            (input.unwrap()@ != key@ || (module.is_some() && module.unwrap()@ != name@))))))]
pub fn fact_address(
    schema: Option<bool>,
    input: Option<&[u8]>,
    key: &[u8],
    module: Option<&[u8]>,
    name: &[u8],
) -> Address {
    match schema {
        None => Address::Incomplete,
        Some(false) => Address::Miss,
        Some(true) => match input {
            None => Address::Incomplete,
            Some(value) if !same_fact_bytes(value, key) => Address::Miss,
            Some(_) => match module {
                None => Address::Incomplete,
                Some(value) if same_fact_bytes(value, name) => Address::Hit,
                Some(_) => Address::Miss,
            },
        },
    }
}
