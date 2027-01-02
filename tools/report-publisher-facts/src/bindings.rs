//! Choose the protected Report readers before the host starts the selected operation.
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[derive(Clone, Copy)]
pub(crate) enum Operation {
    Coordinate,
    Publish,
    Reuse,
    Backfill,
    Finalize,
}

struct Readers {
    worker: bool,
    backfill: bool,
    lanes: bool,
    owners: bool,
    repair: bool,
    discovery: bool,
    facts: bool,
    paired: bool,
    coordinator: bool,
    wave: bool,
    assigned: bool,
    composer: bool,
    compiler: bool,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    r.worker <==> op == Operation::Publish || op == Operation::Reuse,
    r.backfill <==> op == Operation::Backfill,
    r.lanes <==> op == Operation::Coordinate || op == Operation::Publish || op == Operation::Backfill,
    r.owners <==> op == Operation::Coordinate || op == Operation::Backfill,
    r.repair <==> op == Operation::Finalize && missing && members,
    r.discovery <==> op == Operation::Finalize,
    r.facts <==> op != Operation::Finalize,
    r.paired <==> paired && (op == Operation::Coordinate || op == Operation::Publish || op == Operation::Backfill),
    r.coordinator <==> op == Operation::Coordinate,
    r.wave <==> op == Operation::Publish,
    r.assigned <==> op == Operation::Reuse,
    r.composer <==> op == Operation::Publish || op == Operation::Reuse || op == Operation::Backfill,
    r.compiler <==> op == Operation::Coordinate || (op == Operation::Backfill && !published)
        || ((op == Operation::Publish || op == Operation::Reuse || op == Operation::Backfill)
            && advertised(words@, "report-save-units".spec_bytes())),
))]
fn readers(
    op: Operation,
    published: bool,
    words: &[&[u8]],
    missing: bool,
    members: bool,
    paired: bool,
) -> Readers {
    let coordinator = matches!(op, Operation::Coordinate);
    let wave = matches!(op, Operation::Publish);
    let assigned = matches!(op, Operation::Reuse);
    let backfill = matches!(op, Operation::Backfill);
    let finalize = matches!(op, Operation::Finalize);
    let owners = coordinator || backfill;
    let lanes = owners || wave;
    // The native unit writer uses the compiler to pack Report archives.
    let writer: &[&[u8]] = &["report-save-units".as_bytes()];
    let native_writer = first_missing(writer, words).is_none();
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(native_writer <==> advertised(words@, writer@[0]@));
    }
    Readers {
        worker: wave || assigned,
        backfill,
        lanes,
        owners,
        repair: finalize && missing && members,
        discovery: finalize,
        facts: !finalize,
        paired: lanes && paired,
        coordinator,
        wave,
        assigned,
        composer: !finalize && !coordinator,
        compiler: coordinator || (backfill && !published) || (writes_units(op) && native_writer),
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn advertised(words: Seq<&[u8]>, name: Seq<u8>) -> bool {
        exists|j: int| 0 <= j < words.len() && (#[trigger] words[j])@ == name
    }
}

// The first missing word is the diagnostic. A suffix or prefix never counts.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    match result {
        Some(i) => i < required.len()
            && (forall|k: int| 0 <= k < i ==> advertised(words@, (#[trigger] required@[k])@))
            && !advertised(words@, required@[i as int]@),
        None => forall|k: int| 0 <= k < required.len() ==> advertised(words@, (#[trigger] required@[k])@),
    },
))]
fn first_missing(required: &[&[u8]], words: &[&[u8]]) -> Option<usize> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= required.len(),
            forall|k: int| 0 <= k < i ==> advertised(words@, (#[trigger] required@[k])@),
        decreases required.len() - i,
    ))]
    while i < required.len() {
        let query = [required[i]];
        let found = crate::selection::command(&query, words);
        if found.is_none() {
            return Some(i);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(words@[found.unwrap() as int]@ == required@[i as int]@);
            assert(advertised(words@, required@[i as int]@));
        }
        i += 1;
    }
    None
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> op == Operation::Publish || op == Operation::Reuse || op == Operation::Backfill,
))]
fn writes_units(op: Operation) -> bool {
    matches!(
        op,
        Operation::Publish | Operation::Reuse | Operation::Backfill
    )
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn operation(name: &str) -> Result<Operation, Box<dyn std::error::Error>> {
    Ok(match name {
        "coordinate" => Operation::Coordinate,
        "publish" => Operation::Publish,
        "reuse" => Operation::Reuse,
        "backfill" => Operation::Backfill,
        "finalize-lane" => Operation::Finalize,
        _ => return Err("unknown Report publisher operation".into()),
    })
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn require_unit_writer(name: &str) -> Result<(), Box<dyn std::error::Error>> {
    if !writes_units(operation(name)?) {
        return Err("This Report operation cannot publish units".into());
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
#[derive(serde::Serialize)]
pub(crate) struct Bindings {
    pub(crate) set: Vec<&'static str>,
    pub(crate) clear: Vec<&'static str>,
    pub(crate) compiler: bool,
    pub(crate) scribe: bool,
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn run() -> Result<(), Box<dyn std::error::Error>> {
    use std::io;
    let (name, commands, published): (String, Vec<String>, bool) =
        serde_json::from_reader(io::stdin().lock())?;
    let words: Vec<_> = commands.iter().map(String::as_bytes).collect();
    let out = io::stdout().lock();
    match select(operation(&name)?, &words, published) {
        Ok(reply) => serde_json::to_writer(out, &reply)?,
        Err(missing) => serde_json::to_writer(out, &serde_json::json!({"missing": missing}))?,
    }
    Ok(())
}

// The native action and the versioned JSON interface use one binding table.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn select(
    op: Operation,
    words: &[&[u8]],
    published: bool,
) -> Result<Bindings, &'static str> {
    let has = |name: &str| first_missing(&[name.as_bytes()], words).is_none();
    let r = readers(
        op,
        published,
        words,
        has("report-repair-missing"),
        has("report-repair-members"),
        has("report-paired-shard"),
    );
    let mut set = Vec::new();
    let mut clear = Vec::new();
    let mut required = Vec::new();
    let mut bind = |key: &'static str, active: bool, names: &[&'static str]| {
        if active {
            set.push(key);
            required.extend_from_slice(names);
        } else {
            clear.push(key);
        }
    };
    // Preserve the action's order, including the order within a multi-command reader.
    bind("UNIT_ROW", true, &["report-unit-row"]);
    // All writers now invoke the unit planner internally. Clear both legacy
    // variables in the versioned binding protocol, even in a reused job.
    bind("UNIT_WRITES", false, &[]);
    bind("BACKFILL_UNITS", false, &[]);
    bind(
        "LANES",
        r.lanes,
        &[
            "report-lanes",
            "report-owner-layout",
            "report-checkout",
            "report-compiler-availability",
            "report-inherited-compilers",
        ],
    );
    bind(
        "OWNER_LANES",
        r.owners,
        &[
            "report-owner-lanes",
            "report-ensure-owners",
            "report-cache-listing",
        ],
    );
    bind("PUBLICATION", true, &["report-publication"]);
    bind("REPAIR", r.repair, &[]);
    bind("FACT_INPUTS", r.facts, &["report-fact-inputs"]);
    bind("ARCHIVE", r.facts, &["report-archive-checks"]);
    bind("SHARD", r.facts, &["report-shard"]);
    bind("CONFLICTS", r.facts, &["report-conflicts"]);
    bind("TRACE", r.facts, &["report-traces"]);
    bind("FINGERPRINT", r.facts, &["report-fingerprint"]);
    bind("SOURCE", r.facts, &["report-source"]);
    bind("INSTALL", r.facts, &["report-install"]);
    bind("ROW", r.facts, &["report-row"]);
    bind("PAIRED_SHARD", r.paired, &[]);
    bind("HASH_STREAM", r.facts, &["report-hash-stream"]);
    bind("INDEX", r.facts, &["report-index"]);
    bind("OWNERS", r.facts, &["report-owners"]);
    bind("PROJECTIONS", r.facts, &["report-projections"]);
    bind(
        "DISPATCH",
        r.coordinator,
        &[
            "report-dispatch",
            "report-workers",
            "report-assignment-name",
            "report-dispatch-batch",
            "report-poll-workers",
            "report-coordinate",
            "report-compiler-session",
        ],
    );
    bind("PHASE", r.coordinator, &["report-phase"]);
    bind(
        "PLAN",
        r.coordinator,
        &["report-plan-job", "report-plan-source"],
    );
    bind(
        "SESSION",
        r.coordinator,
        &["report-session", "report-writer", "report-plan-artifact"],
    );
    bind(
        "WORKER_OWNER",
        r.worker,
        &["report-worker-owner", "report-verify-worker"],
    );
    // The worker validates its wave directly. Clear the former script
    // binding so an inherited environment cannot select an older reader.
    bind("WAVE", false, &[]);
    bind(
        "READY_WAVE",
        r.coordinator,
        &["report-prepare-wave", "report-wave-evidence"],
    );
    bind("ASSIGNED_FACTS", r.assigned, &["report-assigned-facts"]);
    bind("COMPOSER", r.composer, &["report-compose-facts"]);
    if r.assigned {
        required.push("report-reuse");
    }

    // Both catalog writers use the existing UNIT_ROW executable.
    if r.owners {
        required.push("report-merge-catalog");
    }
    if r.discovery {
        required.push("report-discover-units");
    }
    // The three lane planners project compiler receipts with the UNIT_ROW binary.
    if r.lanes {
        required.push("report-select-units");
    }
    if r.wave {
        required.extend_from_slice(&["report-publish", "report-publish-operand"]);
    }
    let names: Vec<_> = required.iter().map(|s| s.as_bytes()).collect();
    match first_missing(&names, words) {
        Some(i) => Err(required[i]),
        None => Ok(Bindings {
            set,
            clear,
            compiler: r.compiler,
            scribe: r.backfill,
        }),
    }
}
