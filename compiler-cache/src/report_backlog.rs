//! Resolve exact releases and drain Report work in the order returned by report-phase.
use crate::publication_policy::equal_bytes;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

enum Choice {
    Next,
    Select(Option<u64>),
}

type Pick = Option<(String, Option<u64>)>;

// Both walks are lazy. A compiler walk uses first-parent order, while Report
// order comes from the phase reader. Neither may pass an error or a selection.
#[cfg(verus_keep_ghost)]
verus! {
    spec fn passed<E, F: Fn(&String) -> Result<Choice, E>>(
        rows: Seq<String>, read: F, end: int,
    ) -> bool {
        forall|i: int| #![trigger rows[i]] 0 <= i < end ==>
            read.ensures((&rows[i],), Ok::<Choice, E>(Choice::Next))
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires forall|s: &String| #[trigger] read.requires((s,)),
    ensures result is Ok ==> match result->Ok_0 {
        None => passed(rows@, read, rows@.len() as int),
        Some((source, parent)) => exists|i: int| 0 <= i < rows.len()
            && source == (#[trigger] rows@[i]) && passed(rows@, read, i)
            && read.ensures((&rows@[i],), Ok::<Choice, E>(Choice::Select(parent))),
    },
))]
fn first<E, F>(rows: &[String], read: F) -> Result<Pick, E>
where
    F: Fn(&String) -> Result<Choice, E>,
{
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= rows.len(), passed(rows@, read, i as int),
            forall|s: &String| #[trigger] read.requires((s,)),
        decreases rows.len() - i,
    ))]
    while i < rows.len() {
        let source = &rows[i];
        let fact = read(source);
        match fact? {
            Choice::Select(run) => {
                #[cfg(verus_keep_ghost)]
                proof! { assert(fact == Ok::<Choice, E>(Choice::Select(run))); }
                return Ok(Some((source.clone(), run)));
            }
            Choice::Next => {
                #[cfg(verus_keep_ghost)]
                proof! { assert(fact == Ok::<Choice, E>(Choice::Next)); }
            }
        }
        i += 1;
    }
    Ok(None)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == Choice::Select(None)) == (state.spec_bytes() == "published".spec_bytes()),
    (result is Next) == (state.spec_bytes() != "published".spec_bytes()),
))]
fn compiler_choice(state: &str) -> Choice {
    if equal_bytes(state.as_bytes(), "published".as_bytes()) {
        Choice::Select(None)
    } else {
        Choice::Next
    }
}

// The phase reader owns the publication policy. Decode only outcomes for
// the current call, without predicting them from the publication states.
enum Release {
    Done(Choice),
    More,
    Reject,
}

#[cfg_attr(verus_keep_ghost, verus_spec(step => ensures
    step == if planned {
        if reply@ == "ready".spec_bytes() { Release::Done(Choice::Select(None)) }
        else if reply@ == "parent".spec_bytes() { Release::More }
        else { Release::Reject }
    } else {
        if reply@ == "skip".spec_bytes() { Release::Done(Choice::Next) }
        else if reply@ == "plan".spec_bytes() { Release::More }
        else { Release::Reject }
    },
))]
fn release_step(reply: &[u8], planned: bool) -> Release {
    if !planned && equal_bytes(reply, "skip".as_bytes()) {
        Release::Done(Choice::Next)
    } else if planned && equal_bytes(reply, "ready".as_bytes()) {
        Release::Done(Choice::Select(None))
    } else if equal_bytes(
        reply,
        if planned {
            "parent".as_bytes()
        } else {
            "plan".as_bytes()
        },
    ) {
        Release::More
    } else {
        Release::Reject
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(choice => ensures
    (choice is Some) == (reply@ != "stale".spec_bytes() && (reply@ == "compiler-active".spec_bytes()
        || reply@ == "compiler-failed".spec_bytes() || reply@ == "compiler-legacy".spec_bytes()
        || reply@ == "compiler-missing".spec_bytes() || reply@ == "compiler-staged".spec_bytes())),
    choice is Some ==> choice == Some(Choice::Select(run)),
    reply@ == "stale".spec_bytes() ==> choice is None,
))]
fn pending_choice(reply: &[u8], run: Option<u64>) -> Option<Choice> {
    if equal_bytes(reply, "stale".as_bytes()) {
        return None;
    }
    if equal_bytes(reply, "compiler-active".as_bytes())
        || equal_bytes(reply, "compiler-failed".as_bytes())
        || equal_bytes(reply, "compiler-legacy".as_bytes())
        || equal_bytes(reply, "compiler-missing".as_bytes())
        || equal_bytes(reply, "compiler-staged".as_bytes())
    {
        Some(Choice::Select(run))
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (
    !report && absent_kind && schema@ == "lean-module-shards-v1".spec_bytes()
    && version@ == tag@ && recorded@ == source@
)))]
fn legacy(
    report: bool,
    absent_kind: bool,
    schema: &[u8],
    version: &[u8],
    recorded: &[u8],
    tag: &[u8],
    source: &[u8],
) -> bool {
    !report
        && absent_kind
        && equal_bytes(schema, "lean-module-shards-v1".as_bytes())
        && equal_bytes(version, tag)
        && equal_bytes(recorded, source)
}

// A promoted document with an invalid identity is never an unfinished release.
#[cfg_attr(verus_keep_ghost, verus_spec(state => ensures
    state == match promoted {
        None => if index || candidate { Some("staged") } else { Some("missing") },
        Some((valid, old)) => if valid { Some("published") }
            else if old { Some("legacy") } else { None },
    },
))]
fn classify(index: bool, candidate: bool, promoted: Option<(bool, bool)>) -> Option<&'static str> {
    match promoted {
        Some((true, _)) => Some("published"),
        Some((false, true)) => Some("legacy"),
        Some((false, false)) => None,
        None if index || candidate => Some("staged"),
        None => Some("missing"),
    }
}

#[derive(Clone, Copy)]
enum Plan {
    Index,
    Layout,
    Owners,
    Progress,
}

// Each present slot holds its metadata check, including errors. A corrupt
// higher priority plan cannot fall through to a different asset.
#[cfg_attr(verus_keep_ghost, verus_spec(pick => ensures
    if candidate is Some { pick == Some((Plan::Index, candidate->Some_0)) }
    else if index is Some { pick == Some((Plan::Index, index->Some_0)) }
    else if layout is Some { pick == Some((Plan::Layout, layout->Some_0)) }
    else if owners is Some { pick == Some((Plan::Owners, owners->Some_0)) }
    else if progress is Some { pick == Some((Plan::Progress, progress->Some_0)) }
    else { pick is None }
))]
fn first_plan<T>(
    candidate: Option<T>,
    index: Option<T>,
    layout: Option<T>,
    owners: Option<T>,
    progress: Option<T>,
) -> Option<(Plan, T)> {
    match (candidate, index, layout, owners, progress) {
        (Some(row), _, _, _, _) | (_, Some(row), _, _, _) => Some((Plan::Index, row)),
        (_, _, Some(row), _, _) => Some((Plan::Layout, row)),
        (_, _, _, Some(row), _) => Some((Plan::Owners, row)),
        (_, _, _, _, Some(row)) => Some((Plan::Progress, row)),
        _ => None,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures valid == match plan {
    Plan::Index => valid_index,
    Plan::Layout => kind@ == "report".spec_bytes() && version@ == tag@,
    Plan::Owners | Plan::Progress => schema@ == "report-progress-v1".spec_bytes()
        && recorded@ == source@,
}))]
fn valid_plan(
    plan: Plan,
    valid_index: bool,
    kind: &[u8],
    version: &[u8],
    schema: &[u8],
    recorded: &[u8],
    tag: &[u8],
    source: &[u8],
) -> bool {
    match plan {
        Plan::Index => valid_index,
        Plan::Layout => equal_bytes(kind, "report".as_bytes()) && equal_bytes(version, tag),
        Plan::Owners | Plan::Progress => {
            equal_bytes(schema, "report-progress-v1".as_bytes()) && equal_bytes(recorded, source)
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(next => ensures
    (next is None) == (if has_owners { selected is Owners } else { selected is Progress }),
    next is Some ==> next == Some(if has_owners { Plan::Owners } else { Plan::Progress }),
))]
fn progress_read(selected: Plan, has_owners: bool) -> Option<Plan> {
    match (selected, has_owners) {
        (Plan::Owners, true) | (Plan::Progress, false) => None,
        (_, true) => Some(Plan::Owners),
        (_, false) => Some(Plan::Progress),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(saved => ensures
    (saved is Some) == (run is Some && run->Some_0 > 0 && attempt is Some && attempt->Some_0 > 0),
    saved is Some ==> saved == Some((run->Some_0, attempt->Some_0)),
))]
fn saved_parent(run: Option<u64>, attempt: Option<u64>) -> Option<(u64, u64)> {
    match (run, attempt) {
        (Some(id), Some(n)) if id > 0 && n > 0 => Some((id, n)),
        _ => None,
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::INDEX_ASSET;
    use crate::compiler_pin::runtime::{PinResult, Reads, dev_tip};
    use crate::module_promotion::runtime::field;
    use crate::pin_selection::runtime::{
        exact_release, marker_source, promoted_index, publication_refs, read_asset_with_owner_wire,
        uploaded,
    };
    use crate::publication_policy::REPORT_OWNERS_ASSET;
    use crate::publication_policy::addressed_tag;
    use crate::report_parents::runtime::matching;
    use crate::report_pin::runtime::{ReportReads, Selection};
    use crate::report_publication::runtime::{exact_object, valid_index};
    use serde::Deserialize;
    use serde_json::{
        Value, json,
        value::{RawValue, to_raw_value},
    };
    use std::cell::{Cell, RefCell};
    use std::collections::BTreeMap;

    const CANDIDATE: &str = "candidate-index.json";
    const LAYOUT: &str = "publication-layout.json";
    const PROGRESS: &str = "report-progress-v1.json";
    type Assets = BTreeMap<String, Value>;

    fn bytes(value: &Value) -> &[u8] {
        value.as_str().unwrap_or_default().as_bytes()
    }

    fn index_status(
        reads: &impl Reads,
        tag: &str,
        source: &str,
        assets: &Assets,
        marker: Option<&str>,
        report: bool,
    ) -> PinResult<&'static str> {
        let index = uploaded(assets, INDEX_ASSET)?.is_some();
        let candidate = !index && uploaded(assets, CANDIDATE)?.is_some();
        let promoted = if index {
            promoted_index(reads, tag, source, assets, marker, report)?.map(|doc| {
                let old = legacy(
                    report,
                    doc.get("kind").is_none(),
                    bytes(&doc["schema"]),
                    bytes(&doc["version"]),
                    bytes(&doc["source"]),
                    tag.as_bytes(),
                    source.as_bytes(),
                );
                (valid_index(&doc, report, source, tag), old)
            })
        } else {
            None
        };
        classify(index, candidate, promoted)
            .ok_or_else(|| format!("index differs from its publication source for {tag}").into())
    }

    // Pinning and its subsequent confirmation observe separate release snapshots.
    pub(crate) fn status(
        reads: &impl ReportReads,
        source: &str,
        report: bool,
    ) -> PinResult<&'static str> {
        let suffix = if report { "-report" } else { "" };
        let tag = format!("lean-modules-{source}{suffix}");
        if !addressed_tag(tag.as_bytes(), source.as_bytes(), report) {
            return Err("invalid publication source".into());
        }
        let Some(object) = exact_object(reads, &tag)? else {
            return Ok("missing");
        };
        let assets = exact_release(reads, &tag, source, &object)?;
        let marker = if uploaded(&assets, INDEX_ASSET)?.is_some() {
            marker_source(reads, report)?
        } else {
            None
        };
        index_status(reads, &tag, source, &assets, marker.as_deref(), report)
    }

    pub(crate) fn published_compiler(reads: &impl ReportReads) -> PinResult<Option<String>> {
        let marker = marker_source(reads, false)?;
        let tags = publication_refs(reads)?;
        if tags.is_empty() {
            return Ok(None);
        }
        let tip = dev_tip(reads)?;
        let mut recent = reads.history(&tip, marker.as_deref())?;
        recent.extend(marker.iter().cloned());

        // Consume each tagged observation once, including failures. A legacy
        // combined index cannot supply a split Report publisher.
        let remaining = Cell::new(tags.len());
        let tags = RefCell::new(tags);
        let inspect = |source: &String| -> PinResult<Choice> {
            let Some(object) = tags.borrow_mut().get_mut(source).map(Option::take) else {
                return Ok(Choice::Next);
            };
            let object = object.ok_or("compiler tag already inspected")?;
            remaining.set(remaining.get() - 1);
            let tag = format!("lean-modules-{source}");
            let assets = exact_release(reads, &tag, source, &object)?;
            let state = index_status(reads, &tag, source, &assets, marker.as_deref(), false)?;
            Ok(compiler_choice(state))
        };
        if let Some((source, _)) = first(&recent, &inspect)? {
            return Ok(Some(source));
        }
        if let Some(boundary) = marker.as_deref().filter(|_| remaining.get() > 0) {
            let older = reads.history(boundary, None)?;
            let (_, before) = older
                .split_first()
                .ok_or("missing publication marker in older history")?;
            return Ok(first(before, inspect)?.map(|(source, _)| source));
        }
        Ok(None)
    }

    fn read_plan_parent(
        reads: &impl Reads,
        tag: &str,
        source: &str,
        role: Plan,
        row: &Value,
    ) -> PinResult<Option<(u64, u64)>> {
        let (doc, wire) = read_asset_with_owner_wire(reads, row)?;
        if !valid_plan(
            role,
            valid_index(&doc, true, source, tag),
            bytes(&doc["kind"]),
            bytes(&doc["version"]),
            bytes(&doc["schema"]),
            bytes(&doc["source"]),
            tag.as_bytes(),
            source.as_bytes(),
        ) {
            return Err(
                format!("Report plan {tag}/{} differs from its source", row["name"]).into(),
            );
        }
        if !matches!(role, Plan::Progress | Plan::Owners) {
            return Ok(None);
        }
        // Validate a selected progress document before either compiler state
        // can authorize its use. A number outside Value's range is not null.
        if let Some(wire) = wire {
            let fields: BTreeMap<String, &RawValue> = serde_json::from_str(wire.get())?;
            return exact_parent(fields.get("compiler_parent").copied());
        }
        let raw = doc.get("compiler_parent").map(to_raw_value).transpose()?;
        exact_parent(raw.as_deref())
    }

    fn exact_parent(raw: Option<&RawValue>) -> PinResult<Option<(u64, u64)>> {
        const INVALID: &str = "invalid compiler parent in Report progress";
        let Some(parent) = raw.filter(|p| p.get() != "null") else {
            return Ok(None);
        };
        if !parent.get().starts_with('{') {
            return Err(INVALID.into());
        }
        #[derive(Deserialize)]
        struct Parent {
            run: u64,
            attempt: u64,
        }
        let Parent { run, attempt } = serde_json::from_str(parent.get()).map_err(|_| INVALID)?;
        Ok(Some(saved_parent(Some(run), Some(attempt)).ok_or(INVALID)?))
    }

    fn phase(reads: &impl ReportReads, step: &str, observations: Value) -> PinResult<Value> {
        reads.checks("report-phase", json!([step, observations]))
    }

    fn release(
        reads: &impl ReportReads,
        report: &str,
        compiler: Option<&str>,
    ) -> PinResult<Option<Choice>> {
        let planned = compiler.is_some();
        let reply = phase(reads, "release", json!([report, planned, compiler]))?;
        match release_step(bytes(&reply), planned) {
            Release::Done(choice) => Ok(Some(choice)),
            Release::More => Ok(None),
            Release::Reject => Err("invalid Report release decision".into()),
        }
    }

    fn inspect_report(
        reads: &impl ReportReads,
        source: &str,
        object: &Value,
        marker: Option<&str>,
    ) -> PinResult<Choice> {
        let tag = format!("lean-modules-{source}-report");
        let assets = exact_release(reads, &tag, source, object)?;
        let report = index_status(reads, &tag, source, &assets, marker, true)?;
        if let Some(choice) = release(reads, report, None)? {
            return Ok(choice);
        }
        let slot = |name| uploaded(&assets, name).transpose();
        let Some((role, row)) = first_plan(
            slot(CANDIDATE),
            slot(INDEX_ASSET),
            slot(LAYOUT),
            slot(REPORT_OWNERS_ASSET),
            slot(PROGRESS),
        ) else {
            return Ok(Choice::Next);
        };
        let plan_parent = read_plan_parent(reads, &tag, source, role, row?)?;
        let compiler = status(reads, source, false)?;
        if let Some(choice) = release(reads, report, Some(compiler))? {
            return Ok(choice);
        }

        // The owners slot takes precedence even while its upload is starting.
        let saved = match progress_read(role, assets.contains_key(REPORT_OWNERS_ASSET)) {
            None => plan_parent,
            Some(kind) => {
                let name = if matches!(kind, Plan::Owners) {
                    REPORT_OWNERS_ASSET
                } else {
                    PROGRESS
                };
                uploaded(&assets, name)?
                    .map(|row| read_plan_parent(reads, &tag, source, kind, row))
                    .transpose()?
                    .flatten()
            }
        };
        let parent = matching(reads, source, saved.map(|(run, _)| run))?;
        let current = parent
            .as_ref()
            .map(|p| (p.run, p.attempt, &p.status, &p.conclusion));
        let reason = phase(reads, "pending", json!([compiler, saved, current]))?;
        pending_choice(bytes(&reason), parent.map(|p| p.run)).ok_or_else(|| {
            format!("stale or invalid compiler attempt for Report source {source}").into()
        })
    }

    pub(crate) fn backlog(reads: &impl ReportReads) -> PinResult<Selection> {
        let marker = marker_source(reads, true)?;
        let listing = reads.api("git/matching-refs/tags/lean-modules-")?;
        let mut refs = BTreeMap::new();
        let mut reports = Vec::new();
        for row in listing.as_array().ok_or("invalid Report tag listing")? {
            let name = field(row, "ref")?;
            let object = row.get("object").ok_or("missing tag object")?;
            let tag = name.strip_prefix("refs/tags/").unwrap_or(name);
            let Some(source) = tag
                .strip_prefix("lean-modules-")
                .and_then(|s| s.strip_suffix("-report"))
            else {
                continue;
            };
            if addressed_tag(tag.as_bytes(), source.as_bytes(), true)
                && refs.insert(source, Cell::new(Some(object))).is_none()
            {
                reports.push(source);
            }
        }
        let tip = dev_tip(reads)?;
        let history = if marker.is_some() || !reports.is_empty() {
            reads.history(&tip, marker.as_deref())?
        } else {
            Vec::new()
        };
        let order: Vec<String> =
            serde_json::from_value(phase(reads, "backlog", json!([history, reports, marker]))?)?;
        let selected = first(&order, |source| {
            let object = refs
                .get(source.as_str())
                .and_then(Cell::take)
                .ok_or("unknown or repeated Report source in backlog order")?;
            inspect_report(reads, source, object, marker.as_deref())
        })?;
        Ok(match selected {
            Some((source, parent_run)) => Selection { source, parent_run },
            None => Selection::default(),
        })
    }
}
