#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

pub enum Command<'a> {
    Prepare(&'a [u8]),
    Compile(&'a [u8]),
    Produce(&'a [u8], &'a [u8]),
    Usage(i32),
}

#[cfg_attr(verus_keep_ghost, verus_spec(equal => ensures equal == (arg@ == spelling@)))]
fn word(arg: &[u8], spelling: &[u8]) -> bool {
    if arg.len() != spelling.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= arg.len(), spelling.len() == arg.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] arg@[j] == spelling@[j],
        decreases arg.len() - i,
    ))]
    while i < arg.len() {
        if arg[i] != spelling[i] {
            return false;
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(arg@ =~= spelling@); }
    true
}

// Only command words have a prescribed spelling. Roots and paths are opaque OS bytes.
#[cfg_attr(verus_keep_ghost, verus_spec(command => ensures
    (command is Prepare) == (args.len() == 2
        && args@[0]@ == "--targets".spec_bytes() && args@[1].len() > 0),
    (command is Compile) == (args.len() == 3
        && args@[0]@ == "compile-scope-with-writer".spec_bytes()
        && args@[1]@ == "--targets".spec_bytes() && args@[2].len() > 0),
    (command is Produce) == (args.len() == 3
        && args@[0]@ == "produce-scoped-report".spec_bytes()
        && args@[1].len() > 0 && args@[2].len() > 0),
    match command {
        Command::Prepare(roots) => roots == args@[1],
        Command::Compile(roots) => roots == args@[2],
        Command::Produce(roots, batch) => roots == args@[1] && batch == args@[2],
        Command::Usage(code) => code == 64,
    },
))]
pub fn command<'a>(args: &[&'a [u8]]) -> Command<'a> {
    #[cfg(verus_keep_ghost)]
    proof! {
        reveal_strlit("compile-scope-with-writer");
        reveal_strlit("produce-scoped-report");
        assert("compile-scope-with-writer".is_ascii());
        assert("produce-scoped-report".is_ascii());
        vstd::string::is_ascii_spec_bytes("compile-scope-with-writer");
        vstd::string::is_ascii_spec_bytes("produce-scoped-report");
        assert("compile-scope-with-writer".spec_bytes().len() != "produce-scoped-report".spec_bytes().len());
    }
    if args.len() == 2 && word(args[0], "--targets".as_bytes()) && !args[1].is_empty() {
        return Command::Prepare(args[1]);
    }
    if args.len() == 3 && !args[2].is_empty() {
        if word(args[0], "compile-scope-with-writer".as_bytes())
            && word(args[1], "--targets".as_bytes())
        {
            return Command::Compile(args[2]);
        }
        if word(args[0], "produce-scoped-report".as_bytes()) && !args[1].is_empty() {
            return Command::Produce(args[1], args[2]);
        }
    }
    Command::Usage(64)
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

/// A selected private view keeps the host-relative package depth and must be
/// a physical directory. The caller retains ownership of its lifetime.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (absolute && named && located && private && directories && physical)))]
pub fn private_report_workspace(
    absolute: bool,
    named: bool,
    located: bool,
    private: bool,
    directories: bool,
    physical: bool,
) -> bool {
    absolute && named && located && private && directories && physical
}

/// Lake must identify the expected source. Private stages contain physical
/// copies, while the host installation may resolve through its existing links.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (resolved@ == reported@ && (!private || selected@ == resolved@))))]
pub fn program_source_matches(
    private: bool,
    selected: &[u8],
    resolved: &[u8],
    reported: &[u8],
) -> bool {
    word(resolved, reported) && (!private || word(selected, resolved))
}

/// Both Lake requests require a strictly ordered workspace and a successful
/// lookup for every independently supplied root.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (ordered && present.len() > 0 &&
        forall|j: int| 0 <= j < present.len() ==> #[trigger] present@[j])))]
pub fn workspace_covers_roots(ordered: bool, present: &[bool]) -> bool {
    if !ordered || present.is_empty() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= present.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] present@[j],
        decreases present.len() - i))]
    while i < present.len() {
        if !present[i] {
            return false;
        }
        i += 1;
    }
    true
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

/// An invalid explicit selection must fail even if another executable exists.
#[cfg_attr(verus_keep_ghost, verus_spec(search => ensures
    search == (configured_len == 0)))]
pub fn search_lake(configured_len: usize) -> bool {
    configured_len == 0
}

/// Other events do not contribute to the extraction count. A missing
/// module on a real extraction must stop publication of the work summary.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result.is_ok() == (!extraction || named),
    result.is_ok() ==> (result.unwrap() == extraction)))]
pub fn count_extraction(extraction: bool, named: bool) -> Result<bool, ()> {
    if extraction && !named {
        Err(())
    } else {
        Ok(extraction)
    }
}
