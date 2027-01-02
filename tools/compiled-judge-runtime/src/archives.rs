use std::collections::{BTreeMap, HashMap};
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[cfg(verus_keep_ghost)]
use vstd::{laws_cmp::obeys_cmp, prelude::*};

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result <==> (source && clean && mathlib && (lane.is_none() || lane.unwrap() < lanes)),
))]
fn publication_inputs(
    source: bool,
    clean: bool,
    mathlib: bool,
    lane: Option<usize>,
    lanes: usize,
) -> bool {
    source
        && clean
        && mathlib
        && match lane {
            None => true,
            Some(index) => index < lanes,
        }
}

// The caller decodes rows in module-name order. Each published target
// supplies its key, physical shard and (for combined indexes) Report flag.
type IndexRow = (Option<String>, Option<(String, String, bool)>);

struct ReportIndex {
    order: Vec<String>,
    groups: HashMap<String, Vec<String>>,
    candidates: Vec<String>,
    reasons: BTreeMap<String, &'static str>,
}

#[cfg(verus_keep_ghost)]
verus! {
    struct IndexView {
        order: Seq<String>,
        groups: Map<String, Seq<String>>,
        candidates: Seq<String>,
        reasons: Map<String, &'static str>,
    }

    impl ReportIndex {
        spec fn view(&self) -> IndexView {
            IndexView {
                order: self.order@,
                groups: self.groups@.map_values(|members: Vec<String>| members@),
                candidates: self.candidates@,
                reasons: self.reasons@,
            }
        }

        spec fn ordered(&self) -> bool {
            self.order@.no_duplicates() && self.order@.to_set() == self.groups@.dom()
        }
    }

    spec fn select_row(before: IndexView, name: String, row: IndexRow, separate: bool, capture: bool)
        -> IndexView
    {
        let available = row.0.is_some() && row.0.unwrap()@.len() > 0;
        let hit = row.1.is_some() && available && (separate || row.1.unwrap().2)
            && row.0.unwrap()@ == row.1.unwrap().0@;
        let candidate = row.1.is_some() && available && separate && capture
            && row.0.unwrap()@ != row.1.unwrap().0@;
        // Only a hit or an explicit projection can consult this owner.
        let owner = row.1.unwrap().1;
        let known = before.groups.contains_key(owner);
        let members = if known { before.groups[owner] } else { Seq::empty() };
        IndexView {
            order: if (hit || candidate) && !known { before.order.push(owner) } else { before.order },
            groups: if hit || candidate { before.groups.insert(owner, members.push(name)) }
                else { before.groups },
            candidates: if candidate { before.candidates.push(name) } else { before.candidates },
            reasons: if row.1.is_none() {
                before.reasons.insert(name, "published-target-unavailable")
            } else if !available || (!separate && !row.1.unwrap().2) {
                before.reasons.insert(name, "missing-key")
            } else if !hit {
                before.reasons.insert(name, "report-key-mismatch")
            } else { before.reasons },
        }
    }

    spec fn selected(rows: Seq<(String, IndexRow)>, end: nat, separate: bool, capture: bool)
        -> IndexView
        decreases end
    {
        if end == 0 {
            IndexView { order: Seq::empty(), groups: Map::empty(),
                candidates: Seq::empty(), reasons: Map::empty() }
        } else {
            let i = end - 1;
            select_row(selected(rows, i as nat, separate, capture), rows[i].0, rows[i].1, separate, capture)
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(plan =>
    requires obeys_cmp::<String>(), vstd::std_specs::hash::obeys_key_model::<String>(),
    ensures plan.ordered(), plan.view() == selected(rows@, rows.len() as nat, separate, capture),
))]
fn report_plan(rows: Vec<(String, IndexRow)>, separate: bool, capture: bool) -> ReportIndex {
    let mut plan = ReportIndex {
        order: Vec::new(),
        groups: HashMap::new(),
        candidates: Vec::new(),
        reasons: BTreeMap::new(),
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(plan.view().groups =~= Map::empty());
        assert(plan.order@.to_set() =~= plan.groups@.dom());
    }
    let mut inputs = rows.into_iter();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            plan.ordered(), obeys_cmp::<String>(), vstd::std_specs::hash::obeys_key_model::<String>(),
            inputs@.1 == rows@, 0 <= inputs@.0 <= rows.len(),
            plan.view() == selected(rows@, inputs@.0 as nat, separate, capture),
        decreases rows.len() - inputs@.0,
    ))]
    loop {
        let Some((name, row)) = inputs.next() else {
            return plan;
        };
        plan.select(name, row, separate, capture);
    }
}

impl ReportIndex {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).ordered(), obeys_cmp::<String>(), vstd::std_specs::hash::obeys_key_model::<String>(),
        ensures self.ordered(), self.view() == select_row(old(self).view(), name, row, separate, capture),
    ))]
    fn select(&mut self, name: String, row: IndexRow, separate: bool, capture: bool) {
        let Some((key, owner, reports)) = row.1 else {
            self.reasons.insert(name, "published-target-unavailable");
            return;
        };
        let current = match row.0 {
            Some(value) if !value.as_str().is_empty() && (separate || reports) => value,
            _ => {
                self.reasons.insert(name, "missing-key");
                return;
            }
        };
        if current != key {
            self.reasons.insert(name.clone(), "report-key-mismatch");
            if !separate || !capture {
                return;
            }
            self.candidates.push(name.clone());
        }
        // Take the bucket by value to prove the append without a mutable alias.
        // Only its first selected member determines its download position.
        let mut members = match self.groups.remove(&owner) {
            Some(members) => members,
            None => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    self.order@.lemma_push_to_set_commute(owner);
                    assert(!self.order@.contains(owner));
                }
                self.order.push(owner.clone());
                Vec::new()
            }
        };
        members.push(name);
        self.groups.insert(owner, members);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(self.order@.to_set() =~= self.groups@.dom());
            assert(self.view().groups =~= select_row(old(self).view(), name, row, separate, capture).groups);
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(result =>
        requires self.ordered(), vstd::std_specs::hash::obeys_key_model::<String>(),
        ensures
            result.len() == self.order.len(),
            forall|i: int| 0 <= i < result.len() ==> {
                let pair = #[trigger] result@[i];
                *pair.0 == self.order@[i] && *pair.1 == self.groups@[self.order@[i]]
            },
    ))]
    fn ordered_groups(&self) -> Vec<(&String, &Vec<String>)> {
        let mut groups: Vec<(&String, &Vec<String>)> = Vec::with_capacity(self.order.len());
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.ordered(), vstd::std_specs::hash::obeys_key_model::<String>(),
                i <= self.order.len(), groups.len() == i,
                forall|j: int| 0 <= j < i ==> {
                    let pair = #[trigger] groups@[j];
                    *pair.0 == self.order@[j] && *pair.1 == self.groups@[self.order@[j]]
                },
            decreases self.order.len() - i,
        ))]
        while i < self.order.len() {
            let owner = &self.order[i];
            #[cfg(verus_keep_ghost)]
            proof! { assert(self.order@.contains(*owner)); }
            groups.push((owner, self.groups.get(owner).unwrap()));
            i += 1;
        }
        groups
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed <==> (0 < free <= 64 && count <= free),
))]
pub(crate) fn dispatch_capacity(free: usize, count: usize) -> bool {
    free > 0 && free <= 64 && count <= free
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed <==> (count > 0 && !overlap),
))]
fn dispatch_lane(count: usize, overlap: bool) -> bool {
    count > 0 && !overlap
}

#[cfg_attr(verus_keep_ghost, verus_spec(free => ensures
    free.is_some() <==> (0 < cap <= 64 && active + pending <= cap),
    free.is_some() ==> free.unwrap() == if published { 0int } else { cap - active - pending },
))]
fn worker_slots(cap: usize, active: usize, pending: usize, published: bool) -> Option<usize> {
    if cap == 0 || cap > 64 || active > cap || pending > cap - active {
        None
    } else if published {
        Some(0)
    } else {
        Some(cap - active - pending)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(done => ensures
    done <==> (published && active == 0),
))]
fn worker_handoff(published: bool, active: usize) -> bool {
    published && active == 0
}

#[cfg_attr(verus_keep_ghost, verus_spec(wait => ensures
    wait == if success { 60000000000int } else { 300000000000int },
))]
fn worker_cooldown(success: bool) -> u64 {
    if success {
        60_000_000_000
    } else {
        300_000_000_000
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(hold => ensures
    hold <==> (until > now),
))]
fn worker_reserved(until: u64, now: u64) -> bool {
    until > now
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed <==> (canonical && 0 < count <= 64),
))]
fn wave_layout(canonical: bool, count: usize) -> bool {
    canonical && count > 0 && count <= 64
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed <==> (count > 0 && all_available && owners_unique),
))]
fn wave_lane(count: usize, all_available: bool, owners_unique: bool) -> bool {
    count > 0 && all_available && owners_unique
}

// Durable progress lanes can be empty as a collection, unlike a live wave.
#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid <==> (count <= 256 && all_nonempty),
))]
pub(crate) fn progress_layout(count: usize, all_nonempty: bool) -> bool {
    count <= 256 && all_nonempty
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid <==> (assigned == groups && same_names),
))]
fn progress_coverage(assigned: usize, groups: usize, same_names: bool) -> bool {
    assigned == groups && same_names
}

#[cfg_attr(verus_keep_ghost, verus_spec(paired => ensures
    paired <==> ((exists|j: int| 0 <= j < members@.len() && #[trigger] members@[j].0)
        && (forall|j: int| 0 <= j < members@.len() ==> #[trigger] members@[j].1)),
))]
pub(crate) fn paired_shard(members: &[(bool, bool)]) -> bool {
    let mut owned = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= members@.len(),
            owned <==> (exists|j: int| 0 <= j < i && #[trigger] members@[j].0),
            forall|j: int| 0 <= j < i ==> #[trigger] members@[j].1,
        decreases members@.len() - i
    ))]
    while i < members.len() {
        let (is_owned_report, receipt_matches) = members[i];
        if !receipt_matches {
            return false;
        }
        owned = owned || is_owned_report;
        i += 1;
    }
    owned
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(crate) const REPAIR_PREFIX: &'static str = "published compiler prerequisite unavailable: ";

// The final lane queries the compiler index only for this exact diagnostic.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures ({
    let prefix = REPAIR_PREFIX.spec_bytes();
    let start = prefix.len() as int;
    if start < message@.len() && message@.subrange(0, start) == prefix {
        let suffix = message@.subrange(start, message@.len() as int);
        (result.is_some() <==> crate::inputs::names::valid(suffix))
            && (result.is_some() ==> result.unwrap()@ == suffix)
    } else {
        result.is_none()
    }
})))]
pub(crate) fn repair_name(message: &[u8]) -> Option<&[u8]> {
    let prefix = REPAIR_PREFIX.as_bytes();
    let start = prefix.len();
    if start >= message.len() || !crate::inspector_rows::equal_bytes(&message[0..start], prefix) {
        return None;
    }
    let name = &message[start..message.len()];
    if crate::inputs::names::shard_name(name) {
        Some(name)
    } else {
        None
    }
}

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) open spec fn repair_names(members: Seq<(String, bool, bool)>, end: nat) -> Seq<String>
    decreases end
{
    if end == 0 {
        Seq::empty()
    } else {
        let j = end - 1;
        let prefix = repair_names(members, j as nat);
        if members[j].1 && members[j].2 { prefix.push(members[j].0) } else { prefix }
    }
}
}

// The host supplies independent observations for required and same shard.
// Keep the complete row order, including repeats after the missing name.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result.is_some() <==> (exists|j: int| 0 <= j < members@.len() &&
        (#[trigger] members@[j]).1 && members@[j].2 && members@[j].0@ == missing@),
    result.is_some() ==> result.unwrap()@ == repair_names(members@, members@.len()),
    result.is_some() ==> result.unwrap()@.map_values(|s: String| s@).to_set().contains(missing@),
))]
pub(crate) fn repair_selection(
    missing: String,
    members: Vec<(String, bool, bool)>,
) -> Option<Vec<String>> {
    let mut selected = Vec::<String>::new();
    let mut found = false;
    let mut rows = members.into_iter();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant rows@.1 == members@, 0 <= rows@.0 <= members@.len(),
            selected@ == repair_names(members@, rows@.0 as nat),
            found <==> selected@.map_values(|s: String| s@).to_set().contains(missing@),
            found <==> (exists|j: int| 0 <= j < rows@.0 &&
                (#[trigger] members@[j]).1 && members@[j].2 && members@[j].0@ == missing@),
        decreases members@.len() - rows@.0
    ))]
    loop {
        let Some((name, required, same_shard)) = rows.next() else {
            return if found { Some(selected) } else { None };
        };
        if required && same_shard {
            found = found || name == missing;
            #[cfg(verus_keep_ghost)]
            proof! {
                selected@.map_values(|s: String| s@).lemma_push_to_set_commute(name@);
                assert(selected@.push(name).map_values(|s: String| s@)
                    =~= selected@.map_values(|s: String| s@).push(name@));
            }
            selected.push(name);
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed <==> (run > 0 && run == observed && 0 < produced <= current),
))]
fn plan_attempt(run: u64, current: u64, observed: u64, produced: u64) -> bool {
    run != 0 && run == observed && produced > 0 && produced <= current
}

enum PlanDecision {
    Wait,
    Ambiguous,
    Invalid,
    CheckConsumer(usize),
}

// Only the all-jobs history pass rejects bad attempts before resolving ties.
// A current, unsuccessful plan must still wait even if its identity is bad.
#[cfg_attr(verus_keep_ghost, verus_spec(decision => ensures
    (decision == PlanDecision::Ambiguous) <==> duplicate,
    (decision == PlanDecision::Wait) <==>
        (!duplicate && (first.is_none() || !first.unwrap().3)),
    (decision == PlanDecision::Invalid) <==>
        (!duplicate && first.is_some() && first.unwrap().3 &&
         !(0 < run == first.unwrap().1 && 0 < first.unwrap().2 <= current)),
    (!duplicate && first.is_some() && first.unwrap().3 &&
        0 < run == first.unwrap().1 && 0 < first.unwrap().2 <= current)
        ==> decision == PlanDecision::CheckConsumer(first.unwrap().0),
))]
fn plan_decision(
    run: u64,
    current: u64,
    first: Option<(usize, u64, u64, bool)>,
    duplicate: bool,
) -> PlanDecision {
    if duplicate {
        return PlanDecision::Ambiguous;
    }
    match first {
        Some((index, id, produced, true)) if plan_attempt(run, current, id, produced) => {
            PlanDecision::CheckConsumer(index)
        }
        Some((_, _, _, true)) => PlanDecision::Invalid,
        _ => PlanDecision::Wait,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed <==> (0 < produced <= current && (produced == current || active)),
))]
fn plan_consumed(current: u64, produced: u64, active: bool) -> bool {
    produced > 0 && (produced == current || (produced < current && active))
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed <==> (schema@ == "lean-module-shards-v1".spec_bytes()
        && source@ == expected@
        && version@ == "lean-modules-".spec_bytes() + expected@
        && kind@ == "compiler".spec_bytes()),
))]
pub(crate) fn compiler_header(
    expected: &[u8],
    schema: &[u8],
    source: &[u8],
    version: &[u8],
    kind: &[u8],
) -> bool {
    use crate::inspector_rows::equal_bytes;

    let prefix = "lean-modules-".as_bytes();
    if version.len() < prefix.len() {
        return false;
    }
    let (tag, revision) = version.split_at(prefix.len());
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(version@ =~= tag@ + revision@);
        if version@ == prefix@ + expected@ {
            assert(tag@ =~= prefix@);
            assert(revision@ =~= expected@);
        }
    }
    equal_bytes(schema, "lean-module-shards-v1".as_bytes())
        && equal_bytes(source, expected)
        && equal_bytes(tag, prefix)
        && equal_bytes(revision, expected)
        && equal_bytes(kind, "compiler".as_bytes())
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed <==> (header && dag),
))]
fn plan_bound(header: bool, dag: bool) -> bool {
    header && dag
}

#[cfg_attr(verus_keep_ghost, verus_spec(same => ensures
    same <==> (0 < run == observed && 0 < attempt == current),
))]
pub(crate) fn same_session(run: u64, attempt: u64, observed: u64, current: u64) -> bool {
    run > 0 && run == observed && attempt > 0 && attempt == current
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed <==> (same && protected && running && revision && trigger),
))]
fn report_parent(
    same: bool,
    protected: bool,
    running: bool,
    revision: bool,
    trigger: bool,
) -> bool {
    same && protected && running && revision && trigger
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed <==> (bound && named && source && !expired && digest),
))]
fn report_assignment(bound: bool, named: bool, source: bool, expired: bool, digest: bool) -> bool {
    bound && named && source && !expired && digest
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed <==> (same && phase && running && started <= created),
))]
fn report_coordinator(same: bool, phase: bool, running: bool, started: i64, created: i64) -> bool {
    same && phase && running && started <= created
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed <==> (coordinators == 1 && revisions == 1),
))]
fn report_owner(coordinators: usize, revisions: usize) -> bool {
    coordinators == 1 && revisions == 1
}

#[cfg_attr(verus_keep_ghost, verus_spec(active => ensures
    active <==> (same && live && !concluded),
))]
fn active_session(same: bool, live: bool, concluded: bool) -> bool {
    same && live && !concluded
}

#[cfg_attr(verus_keep_ghost, verus_spec(started => ensures
    started <==> (same && writer && runner > 0),
))]
fn writer_started(same: bool, writer: bool, runner: u64) -> bool {
    same && writer && runner > 0
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid <==> (count == 1 && id > 0 && !expired && digest && start <= created <= end),
))]
fn plan_lifetime(
    count: usize,
    id: u64,
    expired: bool,
    digest: bool,
    start: i64,
    created: i64,
    end: i64,
) -> bool {
    count == 1 && id > 0 && !expired && digest && start <= created && created <= end
}

#[cfg_attr(verus_keep_ghost, verus_spec(keep => ensures
    keep <==> (has_tag && !marker),
))]
fn backlog_candidate(has_tag: bool, marker: bool) -> bool {
    has_tag && !marker
}

enum Publication {
    Absent,
    Published,
    Unfinished,
    Legacy,
    Unknown,
}

enum ReleaseAction {
    Skip,
    Plan,
    Ready,
    Parent,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == Some(ReleaseAction::Skip)) <==> (report == Publication::Published && !planned && compiler == Publication::Absent),
    (result == Some(ReleaseAction::Plan)) <==> (report == Publication::Unfinished && !planned && compiler == Publication::Absent),
    (result == Some(ReleaseAction::Ready)) <==> (report == Publication::Unfinished && planned && compiler == Publication::Published),
    (result == Some(ReleaseAction::Parent)) <==> (report == Publication::Unfinished && planned &&
        (compiler == Publication::Unfinished || compiler == Publication::Legacy)),
))]
fn release_action(
    report: Publication,
    planned: bool,
    compiler: Publication,
) -> Option<ReleaseAction> {
    use Publication::*;
    match (report, planned, compiler) {
        (Published, false, Absent) => Some(ReleaseAction::Skip),
        (Unfinished, false, Absent) => Some(ReleaseAction::Plan),
        (Unfinished, true, Published) => Some(ReleaseAction::Ready),
        (Unfinished, true, Unfinished | Legacy) => Some(ReleaseAction::Parent),
        _ => None,
    }
}

enum PendingReason {
    Stale,
    Active,
    Failed,
    Compiler,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result.is_some() <==> (compiler == Publication::Unfinished || compiler == Publication::Legacy),
    result.is_some() ==> ((result == Some(PendingReason::Stale)) <==> !valid),
    result.is_some() ==> ((result == Some(PendingReason::Active)) <==> (valid && live)),
    result.is_some() ==> ((result == Some(PendingReason::Failed)) <==> (valid && !live && failed)),
    result.is_some() ==> ((result == Some(PendingReason::Compiler)) <==> (valid && !live && !failed)),
))]
fn pending_reason(
    compiler: Publication,
    valid: bool,
    live: bool,
    failed: bool,
) -> Option<PendingReason> {
    if !matches!(compiler, Publication::Unfinished | Publication::Legacy) {
        return None;
    }
    Some(if !valid {
        PendingReason::Stale
    } else if live {
        PendingReason::Active
    } else if failed {
        PendingReason::Failed
    } else {
        PendingReason::Compiler
    })
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid <==> (forall|j: int| 0 <= j < rows@.len() ==>
        (#[trigger] rows@[j]).0@.len() > 0 && rows@[j].1 > 0 && rows@[j].2 > 0),
))]
fn current_identities(rows: &[(String, u64, u64)]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= rows@.len(),
            forall|j: int| 0 <= j < i ==>
                (#[trigger] rows@[j]).0@.len() > 0 && rows@[j].1 > 0 && rows@[j].2 > 0,
        decreases rows@.len() - i
    ))]
    while i < rows.len() {
        let (start, run, attempt) = &rows[i];
        if start.as_str().is_empty() || *run == 0 || *attempt == 0 {
            return false;
        }
        i += 1;
    }
    true
}

// Attempts must be valid but never break ties between otherwise equal runs.
#[cfg_attr(verus_keep_ghost, verus_spec(key => ensures
    key.0@ == row.0@ && key.1 == row.1,
))]
fn current_key(row: &(String, u64, u64)) -> (&String, u64) {
    (&row.0, row.1)
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid <==> (run > 0 && attempt > 0 && (run != saved || attempt >= minimum)),
))]
fn parent_attempt(run: u64, attempt: u64, saved: u64, minimum: u64) -> bool {
    run > 0 && attempt > 0 && (run != saved || attempt >= minimum)
}

#[cfg_attr(verus_keep_ghost, verus_spec(admitted => ensures
    admitted <==> (attempt == 1 && pinned && current),
))]
fn durable_writer(attempt: u64, pinned: bool, current: bool) -> bool {
    attempt == 1 && pinned && current
}

enum WriterAction {
    Pin,
    Session,
    Admit,
    Jobs,
    Await,
    Next,
}

#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    (action == WriterAction::Pin) <==> (started.is_none() && attempt == 1 && pinned.is_none() && current.is_none()),
    (action == WriterAction::Session) <==> (started.is_none() && attempt == 1 && pinned == Some(true) && current.is_none()),
    (action == WriterAction::Admit) <==> (started.is_none() && attempt == 1 && pinned == Some(true) && current == Some(true)),
    (action == WriterAction::Jobs) <==> (started.is_none() && (attempt != 1 || pinned == Some(false)
        || (pinned.is_none() && current.is_some()) || (pinned == Some(true) && current == Some(false)))),
    (action == WriterAction::Await) <==> (started == Some(true)),
    (action == WriterAction::Next) <==> (started == Some(false)),
))]
fn writer_action(
    attempt: u64,
    pinned: Option<bool>,
    current: Option<bool>,
    started: Option<bool>,
) -> WriterAction {
    match (attempt, pinned, current, started) {
        (1, None, None, None) => WriterAction::Pin,
        (1, Some(true), None, None) => WriterAction::Session,
        (_, Some(pin), Some(active), None) if durable_writer(attempt, pin, active) => {
            WriterAction::Admit
        }
        (_, _, _, None) => WriterAction::Jobs,
        (_, _, _, Some(true)) => WriterAction::Await,
        (_, _, _, Some(false)) => WriterAction::Next,
    }
}

enum Mirror<'a> {
    Missing,
    Selected(&'a str, u64, &'a str),
    Conflict,
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn eligible_mirror(state: Option<&str>, size: Option<u64>, digest: Option<&str>) -> bool {
    state.is_some() && state.unwrap().spec_bytes() == "uploaded".spec_bytes()
        && size.is_some() && size.unwrap() >= 75
        && digest.is_some() && {
            let bytes = digest.unwrap().spec_bytes();
            let prefix = "sha256:".spec_bytes();
            let start = prefix.len() as int;
            bytes.len() == start + 64 && bytes.subrange(0, start) == prefix && {
                let key = bytes.subrange(start, bytes.len() as int);
                forall|i: int| 0 <= i < 64 ==>
                    (48 <= #[trigger] key[i] <= 57 || 97 <= key[i] <= 102)
            }
        }
}
}

// The first admissible tag keeps priority. A disagreement retires the group for this request.
#[cfg_attr(verus_keep_ghost, verus_spec(ensures ({
    let prior = *old(choice);
    let next = *choice;
    if !eligible_mirror(state, size, digest) {
        next == prior
    } else {
        let bytes = digest.unwrap().spec_bytes();
        let key = bytes.subrange("sha256:".spec_bytes().len() as int, bytes.len() as int);
        match prior {
            Mirror::Missing => next matches Mirror::Selected(first, n, k)
                && first == tag && n == size.unwrap() && k.spec_bytes() == key,
            Mirror::Selected(_, n, k) =>
                if n == size.unwrap() && k.spec_bytes() == key { next == prior }
                else { next == Mirror::Conflict },
            Mirror::Conflict => next == Mirror::Conflict,
        }
    }
})))]
fn observe_mirror<'a>(
    choice: &mut Mirror<'a>,
    tag: &'a str,
    state: Option<&str>,
    size: Option<u64>,
    digest: Option<&'a str>,
) {
    use crate::inspector_rows::equal_bytes;

    let (Some(state), Some(size), Some(digest)) = (state, size, digest) else {
        return;
    };
    if size < 75 || !equal_bytes(state.as_bytes(), "uploaded".as_bytes()) {
        return;
    }
    let bytes = digest.as_bytes();
    let prefix = "sha256:".as_bytes();
    let start = prefix.len();
    if bytes.len() < start || !equal_bytes(&bytes[0..start], prefix) {
        return;
    }
    let key = &bytes[start..bytes.len()];
    if !crate::policy::report_digest(key) {
        return;
    }
    match *choice {
        Mirror::Missing => {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(key@[0] < 128);
                vstd::utf8::encode_utf8_valid_utf8(digest@);
                vstd::utf8::is_char_boundary_iff_not_is_continuation_byte(bytes@, start as int);
            }
            *choice = Mirror::Selected(tag, size, digest.split_at(start).1);
        }
        Mirror::Selected(_, n, previous) => {
            if n != size || !equal_bytes(previous.as_bytes(), key) {
                *choice = Mirror::Conflict;
            }
        }
        Mirror::Conflict => {}
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::*;

#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::policy;
    use serde_json::{json, value::RawValue, Value};
    use std::collections::{BTreeMap, BTreeSet};
    use std::error::Error;
    use std::fs::File;
    use std::io::{self, BufRead, Read, Write};

    pub(crate) type Candidate = (String, String, Value, Value, Value);

    pub(crate) fn release_version(version: &str) -> bool {
        let Some(version) = version.strip_prefix('v') else {
            return false;
        };
        let core = match version.split_once('-') {
            Some((core, suffix))
                if !suffix.is_empty()
                    && suffix
                        .bytes()
                        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'.' | b'-')) =>
            {
                core
            }
            Some(_) => return false,
            None => version,
        };
        let mut parts = core.split('.');
        (0..3).all(|_| {
            parts
                .next()
                .is_some_and(|v| !v.is_empty() && v.bytes().all(|b| b.is_ascii_digit()))
        }) && parts.next().is_none()
    }

    pub(crate) fn dispatch(request: Value) -> Result<Value, Box<dyn Error>> {
        type Modules = BTreeSet<String>;
        let (free, mut occupied, lanes): (usize, Modules, Vec<Modules>) =
            serde_json::from_value(request)?;
        if !super::dispatch_capacity(free, lanes.len()) {
            return Ok(json!("capacity"));
        }
        for names in lanes {
            if !super::dispatch_lane(names.len(), !occupied.is_disjoint(&names)) {
                return Ok(json!("conflict"));
            }
            occupied.extend(names);
        }
        Ok(json!("admit"))
    }

    pub(crate) fn workers(request: Value) -> Result<Value, Box<dyn Error>> {
        // The host supplies filtered GitHub observations and monotonic nanoseconds.
        // An absent conclusion means that the run is still live.
        type Assignment = (Vec<String>, String);
        type Poll = (
            usize,
            bool,
            u64,
            Vec<(u64, Assignment)>,
            BTreeMap<String, Assignment>,
            BTreeMap<String, u64>,
            Vec<(u64, String, Option<String>)>,
        );
        let (cap, published, now, mut active, mut pending, mut cooldown, rows): Poll =
            serde_json::from_value(request)?;
        super::worker_slots(cap, active.len(), pending.len(), false)
            .ok_or("invalid reservations")?;
        let mut seen = BTreeSet::new();
        for (modules, _) in active
            .iter()
            .map(|(_, assignment)| assignment)
            .chain(pending.values())
        {
            if modules.is_empty() || modules.iter().any(|m| m.is_empty() || !seen.insert(m)) {
                return Err("empty or overlapping worker assignment".into());
            }
        }
        let mut runs = BTreeMap::new();
        let mut matches = BTreeMap::new();
        for (id, title, conclusion) in rows {
            if id == 0 || runs.insert(id, conclusion).is_some() {
                return Err("duplicate report run".into());
            }
            if pending.contains_key(&title) && matches.insert(title, id).is_some() {
                return Err("duplicate report dispatch".into());
            }
        }
        for (title, id) in &matches {
            active.push((*id, pending.remove(title).ok_or("missing reservation")?));
        }
        cooldown.retain(|_, until| super::worker_reserved(*until, now));
        let mut live = Vec::new();
        let mut completed = Vec::new();
        for (id, assignment) in active {
            // Consuming a row once also rejects a late confirmation sharing an active id.
            if let Some(conclusion) = runs.remove(&id).ok_or("missing or reused report run")? {
                let delay = super::worker_cooldown(conclusion == "success");
                let until = now.checked_add(delay).ok_or("invalid worker clock")?;
                for module in assignment.0 {
                    cooldown.insert(module, until);
                }
                completed.push((id, conclusion));
            } else {
                live.push((id, assignment));
            }
        }
        let free = super::worker_slots(cap, live.len(), pending.len(), published)
            .ok_or("invalid worker capacity")?;
        let done = super::worker_handoff(published, live.len());
        let mut occupied: BTreeSet<_> = cooldown.keys().collect();
        for (modules, _) in live
            .iter()
            .map(|(_, assignment)| assignment)
            .chain(pending.values())
        {
            occupied.extend(modules);
        }
        Ok(
            json!({"active": live, "pending": pending, "cooldown": cooldown,
            "confirmed": matches, "completed": completed,
            "free": free, "occupied": occupied, "done": done}),
        )
    }

    fn repair_missing(request: Value) -> Value {
        let Value::String(message) = request else {
            return Value::Null;
        };
        match super::repair_name(message.as_bytes()) {
            Some(name) => {
                Value::String(String::from_utf8(name.to_vec()).expect("ASCII report name"))
            }
            None => Value::Bool(false),
        }
    }

    fn repair_members(request: Value) -> Result<Value, Box<dyn Error>> {
        let (missing, members) = serde_json::from_value(request)?;
        Ok(match super::repair_selection(missing, members) {
            Some(names) => Value::Array(names.into_iter().map(Value::String).collect()),
            None => Value::Bool(false),
        })
    }

    pub(crate) fn owner_lanes(request: Value) -> Result<Value, Box<dyn Error>> {
        let (workers, groups): (usize, BTreeMap<String, u64>) = serde_json::from_value(request)?;
        let weights = groups
            .into_iter()
            .map(|(owner, count)| (std::cmp::Reverse(count), owner))
            .collect();
        Ok(json!(crate::lane_distribution::distribute(
            weights, workers
        )?))
    }

    pub(crate) fn progress_lanes(request: Value) -> Result<Value, Box<dyn Error>> {
        let (known, lanes): (BTreeSet<String>, Vec<Vec<String>>) = serde_json::from_value(request)?;
        if !super::progress_layout(lanes.len(), lanes.iter().all(|lane| !lane.is_empty())) {
            return Ok(json!("layout"));
        }
        let assigned = lanes.iter().map(Vec::len).sum::<usize>();
        let same_names = assigned == known.len()
            && lanes.into_iter().flatten().collect::<BTreeSet<_>>() == known;
        Ok(
            if super::progress_coverage(assigned, known.len(), same_names) {
                json!("admit")
            } else {
                json!("assignment")
            },
        )
    }

    pub(crate) fn wave(request: Value) -> Result<Value, Box<dyn Error>> {
        type Lane = (Vec<String>, Vec<String>);
        let (canonical, mut available, lanes): (bool, BTreeSet<String>, Vec<Lane>) =
            serde_json::from_value(request)?;
        if !super::wave_layout(canonical, lanes.len()) {
            return Ok(json!("layout"));
        }
        let mut claimed = BTreeSet::new();
        for (names, owners) in lanes {
            // Each known module and physical owner can be claimed only once per wave.
            let modules_ok = names.iter().all(|name| available.remove(name));
            let owners_ok = owners.into_iter().all(|owner| claimed.insert(owner));
            if !super::wave_lane(names.len(), modules_ok, owners_ok) {
                return Ok(json!("conflict"));
            }
        }
        Ok(json!("admit"))
    }

    fn plan_job(request: Value) -> Result<Value, Box<dyn Error>> {
        type Job = (String, u64, u64, Option<String>, Option<String>);
        let (run, attempt, history, jobs): (u64, u64, bool, Vec<Job>) =
            serde_json::from_value(request)?;
        // The all-jobs fallback needs the latest attempt per name. A tie
        // must remain visible so it cannot conceal an ambiguous plan.
        let mut newest = BTreeMap::new();
        if history {
            for (name, id, produced, ..) in &jobs {
                if !super::plan_attempt(run, attempt, *id, *produced) {
                    return Ok(json!("invalid"));
                }
                let latest = newest.entry(name).or_insert(0);
                *latest = (*latest).max(*produced);
            }
        }
        let mut plans = jobs
            .iter()
            .enumerate()
            .filter(|(_, (name, _, produced, ..))| {
                matches!(name.as_str(), "publish / plan" | "writer / publish / plan")
                    && (!history || newest.get(name) == Some(produced))
            });
        let first = plans.next();
        let duplicate = first.is_some() && plans.next().is_some();
        let observation = first.map(|(index, (_, id, produced, conclusion, _))| {
            (
                index,
                *id,
                *produced,
                !duplicate && conclusion.as_deref() == Some("success"),
            )
        });
        let index = match super::plan_decision(run, attempt, observation, duplicate) {
            super::PlanDecision::Wait => return Ok(json!("wait")),
            super::PlanDecision::Ambiguous => return Ok(json!("ambiguous")),
            super::PlanDecision::Invalid => return Ok(json!("invalid")),
            super::PlanDecision::CheckConsumer(index) => index,
        };
        let (name, _, produced, ..) = &jobs[index];
        let consumer = format!("{}coordinate", name.trim_end_matches("plan"));
        let active = jobs.iter().any(|(job, id, current, _, status)| {
            job == &consumer
                && *id == run
                && *current == attempt
                && status.as_deref() == Some("in_progress")
        });
        if super::plan_consumed(attempt, *produced, active) {
            Ok(json!(index))
        } else {
            Ok(json!("wait"))
        }
    }

    pub(crate) fn report_phase_prefix(phase: &str) -> String {
        format!("report-work-{phase}-")
    }

    pub(crate) fn report_assignment_prefix(phase: &str, attempt: u64, batch: u64) -> String {
        format!("{}{attempt}-{batch}", report_phase_prefix(phase))
    }

    pub(crate) fn worker_owner(request: Value) -> Result<Value, Box<dyn Error>> {
        const REPO: &str = "the-omega-institute/trureturing";
        type Job = (String, u64, u64, String, Option<i64>);
        type Batch = (String, Option<String>, bool, u64, String, String, i64);
        type Request = (
            u64,
            u64,
            String,
            u64,
            Option<String>,
            Value,
            Option<Batch>,
            Option<Vec<Job>>,
        );
        let (run, attempt, phase, batch, source, parent, artifact, jobs): Request =
            serde_json::from_value(request)?;
        let revision = |sha: &str| {
            sha.len() == 40
                && sha
                    .bytes()
                    .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
        };
        let number = |key: &str| parent[key].as_u64().unwrap_or(0);
        let event = &parent["event"];
        let trigger = event == "schedule"
            || event == "workflow_run"
            || (event == "workflow_dispatch"
                && parent["actor"]["login"] == "loning"
                && parent["triggering_actor"]["login"] == "loning");
        let protected = parent["path"] == ".github/workflows/report-release-publish.yml"
            && parent["repository"]["full_name"] == REPO
            && parent["head_repository"]["full_name"] == REPO
            && parent["head_branch"] == "dev";
        let head = parent["head_sha"]
            .as_str()
            .ok_or("missing owner revision")?;
        if batch == 0
            || !matches!(phase.as_str(), "current" | "backlog")
            || !super::report_parent(
                super::same_session(run, attempt, number("id"), number("run_attempt")),
                protected,
                parent["status"] == "in_progress",
                revision(head),
                trigger,
            )
        {
            return Err("invalid report publisher".into());
        }
        // Validate in fetch order. A partial response cannot authorize publication.
        let Some((prefix, annotation, expired, owner, sha, digest, created)) = artifact else {
            if jobs.is_some() {
                return Err("missing report assignment".into());
            }
            return Ok(json!("parent"));
        };
        if !super::report_assignment(
            owner == run && sha == head,
            prefix == report_assignment_prefix(&phase, attempt, batch),
            annotation.is_none() || annotation == source,
            expired,
            digest
                .strip_prefix("sha256:")
                .is_some_and(|s| policy::report_digest(s.as_bytes())),
        ) {
            return Err("invalid report assignment".into());
        }
        let Some(jobs) = jobs else {
            return Ok(json!("artifact"));
        };
        let workflow = format!("{REPO}/.github/workflows/ci-lean-report-source.yml@");
        let revisions: BTreeSet<_> = parent["referenced_workflows"]
            .as_array()
            .ok_or("missing workflows")?
            .iter()
            .filter_map(|item| {
                let sha = item["sha"].as_str()?;
                (revision(sha)
                    && item["ref"] == "refs/heads/dev"
                    && item["path"] == format!("{workflow}{sha}"))
                .then_some(sha)
            })
            .collect();
        let job = format!("{phase} / coordinate");
        let owners = jobs
            .iter()
            .filter(|(name, id, current, status, start)| {
                start.is_some_and(|started| {
                    super::report_coordinator(
                        super::same_session(run, attempt, *id, *current),
                        name.strip_prefix("writer / ").unwrap_or(name) == job,
                        status == "in_progress",
                        started,
                        created,
                    )
                })
            })
            .count();
        if !super::report_owner(owners, revisions.len()) {
            return Err("ambiguous report ownership".into());
        }
        Ok(json!(revisions.first()))
    }

    fn publication_status(value: Option<&str>) -> super::Publication {
        use super::Publication::*;
        match value {
            None => Absent,
            Some("published") => Published,
            Some("missing" | "staged") => Unfinished,
            Some("legacy") => Legacy,
            Some(_) => Unknown,
        }
    }

    // Drive lazy GitHub reads. Only inspect a younger release after ruling
    // out every older one, and never advance past a writer acquiring its pin.
    fn phase(request: Value) -> Result<Value, Box<dyn Error>> {
        let (step, observations): (String, Value) = serde_json::from_value(request)?;
        match step.as_str() {
            "backlog" => {
                let (history, tags, marker): (Vec<String>, BTreeSet<String>, Option<String>) =
                    serde_json::from_value(observations)?;
                let mut order = Vec::new();
                for source in history.into_iter().rev() {
                    if super::backlog_candidate(
                        tags.contains(&source),
                        marker.as_ref() == Some(&source),
                    ) {
                        order.push(source);
                    }
                }
                Ok(json!(order))
            }
            "release" => {
                let (report, planned, compiler): (String, bool, Option<String>) =
                    serde_json::from_value(observations)?;
                use super::ReleaseAction;
                let action = super::release_action(
                    publication_status(Some(&report)),
                    planned,
                    publication_status(compiler.as_deref()),
                );
                Ok(json!(match action {
                    Some(ReleaseAction::Skip) => "skip",
                    Some(ReleaseAction::Plan) => "plan",
                    Some(ReleaseAction::Ready) => "ready",
                    Some(ReleaseAction::Parent) => "parent",
                    None => return Err("invalid report publication".into()),
                }))
            }
            "pending" => {
                type Parent = (u64, u64, String, Option<String>);
                let (compiler, saved, parent): (String, Option<(u64, u64)>, Option<Parent>) =
                    serde_json::from_value(observations)?;
                use super::PendingReason;
                let (saved, minimum) = saved.unwrap_or((0, 0));
                let (valid, live, failed) = match parent {
                    None => (true, false, false),
                    Some((run, attempt, status, conclusion)) => (
                        super::parent_attempt(run, attempt, saved, minimum),
                        live_session(&status, conclusion.is_some()),
                        status == "completed" && conclusion.as_deref() != Some("success"),
                    ),
                };
                match super::pending_reason(
                    publication_status(Some(&compiler)),
                    valid,
                    live,
                    failed,
                ) {
                    Some(PendingReason::Stale) => Ok(json!("stale")),
                    Some(PendingReason::Active) => Ok(json!("compiler-active")),
                    Some(PendingReason::Failed) => Ok(json!("compiler-failed")),
                    Some(PendingReason::Compiler) => Ok(json!(format!("compiler-{compiler}"))),
                    None => Err("invalid pending compiler".into()),
                }
            }
            "current" => {
                let rows: Vec<(String, u64, u64)> = serde_json::from_value(observations)?;
                if rows.is_empty() {
                    return Ok(json!("published"));
                }
                let mut order: Vec<_> = (0..rows.len()).collect();
                if !super::current_identities(&rows) {
                    return Err("invalid compiler identity".into());
                }
                order.sort_by_key(|&i| std::cmp::Reverse(super::current_key(&rows[i])));
                Ok(json!(order))
            }
            "writer" => {
                let (attempt, pinned, current, started): (
                    u64,
                    Option<bool>,
                    Option<bool>,
                    Option<bool>,
                ) = serde_json::from_value(observations)?;
                if attempt == 0 {
                    return Err("missing attempt".into());
                }
                use super::WriterAction;
                Ok(json!(
                    match super::writer_action(attempt, pinned, current, started) {
                        WriterAction::Pin => "pin",
                        WriterAction::Session => "session",
                        WriterAction::Admit => "admit",
                        WriterAction::Jobs => "jobs",
                        WriterAction::Await => "await",
                        WriterAction::Next => "next",
                    }
                ))
            }
            _ => Err("invalid report phase".into()),
        }
    }

    fn live_session(status: &str, concluded: bool) -> bool {
        let live = matches!(
            status,
            "in_progress" | "waiting" | "pending" | "queued" | "requested"
        );
        super::active_session(true, live, concluded)
    }

    fn session(request: Value) -> Result<Value, Box<dyn Error>> {
        type State = (u64, u64, u64, u64, String, Option<String>);
        let (run, attempt, observed, current, status, conclusion): State =
            serde_json::from_value(request)?;
        let same = super::same_session(run, attempt, observed, current);
        Ok(json!(
            if same && live_session(&status, conclusion.is_some()) {
                "active"
            } else if same {
                "ended"
            } else {
                "changed"
            }
        ))
    }

    fn writer(request: Value) -> Result<Value, Box<dyn Error>> {
        type Job = (u64, u64, String, Option<u64>);
        let (run, attempt, jobs): (u64, u64, Vec<Job>) = serde_json::from_value(request)?;
        Ok(json!(jobs.iter().any(
            |(observed, current, name, runner)| {
                let name = name.strip_prefix("writer / ").unwrap_or(name);
                let role =
                    matches!(name, "pin" | "deployment / status") || name.starts_with("publish / ");
                super::writer_started(
                    super::same_session(run, attempt, *observed, *current),
                    role,
                    runner.unwrap_or(0),
                )
            }
        )))
    }

    fn plan_artifact(request: Value) -> Result<Value, Box<dyn Error>> {
        // The caller normalizes GitHub timestamps to UTC microseconds.
        let (run, start, end, rows): (u64, i64, i64, Vec<Value>) = serde_json::from_value(request)?;
        if run == 0 {
            return Err("missing compiler run".into());
        }
        let name = format!("module-plan-{run}");
        let matching: Vec<_> = rows.iter().filter(|r| r["name"] == name).collect();
        let Some(row) = matching.first() else {
            return Ok(json!("wait"));
        };
        let id = row["id"].as_u64().ok_or("missing artifact id")?;
        let digest = row["digest"].as_str().ok_or("missing digest")?;
        let expired = row["expired"].as_bool().ok_or("missing expiry")?;
        let created = row["created"].as_i64().ok_or("missing creation time")?;
        if !super::plan_lifetime(
            matching.len(),
            id,
            expired,
            digest
                .strip_prefix("sha256:")
                .is_some_and(|s| policy::report_digest(s.as_bytes())),
            start,
            created,
            end,
        ) {
            return Err("invalid compiler plan artifact".into());
        }
        Ok(json!({"artifact_id":id,"digest":digest}))
    }

    fn plan_source(request: Value) -> Result<Value, Box<dyn Error>> {
        let (expected, schema, source, version, kind, dag): (
            String,
            String,
            String,
            String,
            String,
            bool,
        ) = serde_json::from_value(request)?;
        Ok(json!(super::plan_bound(
            super::compiler_header(
                expected.as_bytes(),
                schema.as_bytes(),
                source.as_bytes(),
                version.as_bytes(),
                kind.as_bytes(),
            ),
            dag,
        )))
    }

    pub(crate) fn publication(request: Value) -> Result<Value, Box<dyn Error>> {
        publication_with(request, |root, args| {
            let output = std::process::Command::new("git")
                .current_dir(&root)
                .args(args)
                .output()?;
            if !output.status.success() {
                return Err(io::Error::other("cannot inspect report checkout"));
            }
            Ok(output.stdout)
        })
    }

    pub(crate) fn publication_with(
        request: Value,
        git: impl Fn(&std::path::Path, &[&str]) -> io::Result<Vec<u8>>,
    ) -> Result<Value, Box<dyn Error>> {
        type Request = (
            std::path::PathBuf,
            String,
            String,
            String,
            Option<(usize, usize)>,
        );
        let (root, source, revision, release, lane): Request = serde_json::from_value(request)?;
        let head = git(&root, &["rev-parse", "--verify", "HEAD"])?;
        let dirty = git(
            &root,
            &[
                "status",
                "--porcelain=v1",
                "--untracked-files=all",
                "--",
                "*.lean",
                "lean-toolchain",
                "*lake-manifest.json",
                "*lakefile.toml",
                "Meta/tools-release.json",
                "lean-report-inputs.json",
                "src/D5Checks/*.py",
                "src/OmegaChecks/*.py",
            ],
        )?;
        let manifest: Value =
            serde_json::from_reader(File::open(root.join("lake-manifest.json"))?)?;
        let mut packages = manifest["packages"]
            .as_array()
            .ok_or("missing packages")?
            .iter()
            .filter(|row| row["name"] == "mathlib");
        let mathlib = packages.next().ok_or("missing mathlib")?;
        let pinned = packages.next().is_none()
            && revision.len() == 40
            && revision
                .bytes()
                .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
            && release_version(&release)
            && mathlib["rev"] == revision
            && mathlib["inputRev"] == release;
        if !super::publication_inputs(
            std::str::from_utf8(&head)?.trim() == source,
            dirty.is_empty(),
            pinned,
            lane.map(|(i, _)| i),
            lane.map_or(0, |(_, n)| n),
        ) {
            return Err("report checkout differs from publication plan".into());
        }
        Ok(Value::String(source))
    }

    // Combined indexes also require report_inputs. Both formats select exact
    // hits in order of the first selected member of each physical shard.
    pub(crate) fn final_groups(
        rows: Vec<(String, super::IndexRow)>,
        separate: bool,
    ) -> Vec<(String, Vec<String>)> {
        super::report_plan(rows, separate, false)
            .ordered_groups()
            .into_iter()
            .map(|(name, members)| (name.clone(), members.clone()))
            .collect()
    }

    pub(crate) fn published_reports(request: Value) -> Result<Value, Box<dyn Error>> {
        let (separate, capture, rows): (bool, bool, BTreeMap<String, super::IndexRow>) =
            serde_json::from_value(request)?;
        // Preserve the BTreeMap's module order across the decoding boundary.
        let plan = super::report_plan(rows.into_iter().collect(), separate, capture);
        let groups = plan.ordered_groups();
        Ok(json!([groups, plan.candidates, plan.reasons]))
    }

    #[test]
    fn first_selected_member_orders_report_shards() {
        // Missing and mismatched rows cannot reserve a shard ahead of a hit.
        let rows = json!({
            "A": ["", ["", "B", true]],
            "B": ["x", ["y", "B", true]],
            "C": ["k", ["k", "Z", false]],
            "D": ["é", ["e\u{301}", "C", true]],
            "E": ["y", ["y", "B", true]],
            "F": ["x", ["x", "Z", true]],
            "G": [null, null],
            "H": [null, ["k", "C", true]],
        });
        let mut reasons = json!({
            "A": "missing-key", "B": "report-key-mismatch", "D": "report-key-mismatch",
            "G": "published-target-unavailable", "H": "missing-key",
        });
        let select = |separate: bool, capture: bool| {
            published_reports(json!([separate, capture, rows])).unwrap()
        };
        assert_eq!(
            select(true, false),
            json!([[["Z", ["C", "F"]], ["B", ["E"]]], [], reasons])
        );
        assert_eq!(
            select(true, true),
            json!([
                [["B", ["B", "E"]], ["Z", ["C", "F"]], ["C", ["D"]]],
                ["B", "D"],
                reasons
            ])
        );
        reasons["C"] = json!("missing-key");
        for capture in [false, true] {
            assert_eq!(
                select(false, capture),
                json!([[["B", ["E"]], ["Z", ["F"]]], [], reasons])
            );
        }
        assert!(published_reports(json!([true, false, {"A": [1, null]}])).is_err());
        assert_eq!(
            published_reports(json!([true, false, {}])).unwrap(),
            json!([[], [], {}])
        );
    }

    pub(crate) fn compiler_owners(request: Value) -> Result<Value, Box<dyn Error>> {
        type Groups = BTreeMap<String, Value>;
        type Current = BTreeMap<String, Option<String>>;
        let (mathlib, version, groups, current): (String, String, Groups, Current) =
            serde_json::from_value(request)?;
        let mut keys = BTreeMap::new();
        let mut requested = BTreeSet::new();
        let mut prefixes = BTreeSet::new();
        for (owner, group) in groups {
            if !crate::inputs::report_name(&owner) {
                return Err("invalid report owner".into());
            }
            let members = group["members"]
                .as_object()
                .ok_or("missing owner members")?;
            for (name, value) in members {
                let key = value.as_str().ok_or("invalid owner key")?;
                let matching = current.get(name).and_then(|v| v.as_deref()) == Some(key);
                let selected = policy::owner_member(
                    crate::inputs::report_name(name),
                    !keys.contains_key(name),
                    key.as_bytes(),
                    matching,
                )
                .ok_or("invalid canonical report member inputs")?;
                keys.insert(name.clone(), key.to_owned());
                if selected {
                    requested.insert(name.clone());
                    prefixes.insert(owner.clone());
                    // Physical shards can split the planned owner at any namespace boundary.
                    let mut prefix = name.as_str();
                    loop {
                        prefixes.insert(prefix.to_owned());
                        let Some((parent, _)) = prefix.rsplit_once('.') else {
                            break;
                        };
                        prefix = parent;
                    }
                }
            }
        }
        let mut expected = BTreeSet::new();
        for prefix in prefixes {
            expected.insert(format!("{version}-{prefix}.tar.gz-report"));
            expected.insert(format!("{mathlib}-{prefix}.tar.gz-report"));
            expected.insert(format!("{mathlib}-{prefix}-report"));
        }
        Ok(json!([keys, requested, expected]))
    }

    pub(crate) fn candidates(rows: &[Candidate]) -> (BTreeMap<&str, (&str, u64, &str)>, Vec<&str>) {
        use super::Mirror;

        let mut groups = BTreeMap::new();
        for (group, tag, state, size, digest) in rows {
            super::observe_mirror(
                groups.entry(group.as_str()).or_insert(Mirror::Missing),
                tag,
                state.as_str(),
                size.as_u64(),
                digest.as_str(),
            );
        }
        let mut selected = BTreeMap::new();
        let mut conflicts = Vec::new();
        for (group, choice) in groups {
            match choice {
                Mirror::Missing => {}
                Mirror::Selected(tag, size, key) => {
                    selected.insert(group, (tag, size, key));
                }
                Mirror::Conflict => conflicts.push(group),
            }
        }
        (selected, conflicts)
    }

    fn fingerprint(path: &str, key: &str) -> bool {
        let mut header = [0; 75];
        File::open(path)
            .and_then(|mut file| file.read_exact(&mut header))
            .is_ok()
            && policy::report_header(&header, key.as_bytes())
    }

    // Extensions have no bearing on the saved keys. Borrow their raw JSON
    // so that deep metadata never enters the recursive Value decoder.
    pub(crate) fn select_rows(raw: &RawValue, names: &[&str]) -> Result<Value, Box<dyn Error>> {
        if !raw.get().starts_with('{') {
            return Ok(Value::Null);
        }
        let rows: BTreeMap<String, &RawValue> = serde_json::from_str(raw.get())?;
        let mut result = serde_json::Map::new();
        for (id, row) in rows {
            let mut selected = Value::Null;
            if row.get().starts_with('{') {
                let fields: BTreeMap<String, &RawValue> = serde_json::from_str(row.get())?;
                selected = json!({});
                for &name in names {
                    if let Some(value) = fields.get(name) {
                        selected[name] = serde_json::from_str(value.get())?;
                    }
                }
            }
            result.insert(id, selected);
        }
        Ok(Value::Object(result))
    }

    fn archive_frame(line: &str) -> serde_json::Result<(String, Value)> {
        // Keep the ordinary archive protocol intact. Historical owner groups
        // may carry metadata outside the recursive Value decoder's range.
        let error = match serde_json::from_str(line) {
            Ok(frame) => return Ok(frame),
            Err(error) => error,
        };
        let (op, raw): (String, &RawValue) = serde_json::from_str(line)?;
        if op != "report-owners" {
            return Err(error);
        }
        let Ok((mathlib, version, groups, current)) =
            serde_json::from_str::<(String, String, &RawValue, Value)>(raw.get())
        else {
            return Ok((op, Value::Null));
        };
        let selected = select_rows(groups, &["members"]).unwrap_or(Value::Null);
        Ok((op, json!([mathlib, version, selected, current])))
    }

    pub fn run() -> Result<(), Box<dyn Error>> {
        let mut output = io::stdout().lock();
        let mut reader = None;
        for line in io::stdin().lock().lines() {
            let (op, request) = archive_frame(&line?)?;
            let result = match op.as_str() {
                "candidates" | "report-mirrors" => {
                    let rows: Vec<Candidate> = serde_json::from_value(request)?;
                    let (selected, conflicts) = candidates(&rows);
                    if op == "candidates" {
                        json!(selected)
                    } else {
                        json!([selected, conflicts])
                    }
                }
                "report-early-groups" => crate::inputs::early_groups(request)
                    .unwrap_or_else(|error| json!({"error":error})),
                "report-fingerprint" => {
                    crate::inputs::shard_fingerprint(request).unwrap_or(Value::Null)
                }
                "report-traces" => crate::report_trace::inspect(request).unwrap_or(Value::Null),
                "report-row" => crate::inputs::shard_row(request).unwrap_or(Value::Null),
                "report-unit-row" => crate::inputs::unit_row(request).unwrap_or(Value::Null),
                "report-unit-writes" => crate::inputs::unit_writes(request).unwrap_or(Value::Null),
                "report-backfill-units" => {
                    crate::inputs::backfill_units(request).unwrap_or(Value::Null)
                }
                "report-publication" => publication(request).unwrap_or(Value::Null),
                "report-dispatch" => dispatch(request).unwrap_or(Value::Null),
                "report-workers" => workers(request).unwrap_or(Value::Null),
                "report-wave" => wave(request).unwrap_or(Value::Null),
                "report-lanes" => progress_lanes(request).unwrap_or(Value::Null),
                "report-owner-lanes" => owner_lanes(request).unwrap_or(Value::Null),
                "report-paired-shard" => serde_json::from_value::<Vec<(bool, bool)>>(request)
                    .map(|members| Value::Bool(super::paired_shard(&members)))
                    .unwrap_or(Value::Null),
                "report-prebuilt-misses" => crate::prebuilt::classify(request),
                "report-repair-missing" => repair_missing(request),
                "report-repair-members" => repair_members(request).unwrap_or(Value::Null),
                "report-ready-wave" => crate::report_ready::assign(request).unwrap_or(Value::Null),
                "report-address-page" => {
                    crate::report_inventory::addresses(request).unwrap_or(Value::Null)
                }
                "report-group-reads" => {
                    crate::report_ready::group_reads(request).unwrap_or(Value::Null)
                }
                "report-plan-job" => plan_job(request).unwrap_or(Value::Null),
                "report-session" => session(request).unwrap_or(Value::Null),
                "report-phase" => phase(request).unwrap_or(Value::Null),
                "report-worker-owner" => worker_owner(request).unwrap_or(Value::Null),
                "report-writer" => writer(request).unwrap_or(Value::Null),
                "report-plan-artifact" => plan_artifact(request).unwrap_or(Value::Null),
                "report-plan-source" => plan_source(request).unwrap_or(Value::Null),
                "report-index" => published_reports(request).unwrap_or(Value::Null),
                "report-owners" => compiler_owners(request).unwrap_or(Value::Null),
                "report-hash-stream" => {
                    crate::report_trace::read(&mut reader, request).unwrap_or(Value::Null)
                }
                "report-source" => {
                    json!(crate::report_source::verify(request).unwrap_or(false))
                }
                "report-members" => crate::report_shard::members(request).unwrap_or(Value::Null),
                "report-conflicts" => {
                    crate::report_shard::conflicts(request, false).unwrap_or(Value::Null)
                }
                "report-install" => {
                    crate::report_shard::conflicts(request, true).unwrap_or(Value::Null)
                }
                "report-projections" => {
                    crate::report_shard::project(request).unwrap_or(Value::Null)
                }
                "report-shard" | "report-projection-shard" => {
                    match crate::report_shard::verify(request, op == "report-projection-shard") {
                        Ok(result) => result,
                        Err(_) => json!({"error":"invalid report shard"}),
                    }
                }
                "fingerprint" => {
                    let (path, key): (String, String) = serde_json::from_value(request)?;
                    json!(fingerprint(&path, &key))
                }
                _ => return Err("unknown report archive operation".into()),
            };
            writeln!(output, "{result}")?;
            output.flush()?;
        }
        Ok(())
    }
}
