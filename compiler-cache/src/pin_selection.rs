//! Select a compiler publication on the first-parent chain of a fixed dev tip.
use crate::publication_policy::{equal_bytes, lowercase_hex, verified_index};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

// History is newest first. Move the requested candidate to the front of the
// oldest-first walk without swapping it with (or repeating) the oldest entry.
#[cfg_attr(verus_keep_ghost, verus_spec(index =>
    requires step < count,
    ensures
        index < count,
        if preferred is Some && preferred->Some_0 < count {
            let first = preferred->Some_0;
            (index == first) == (step == 0)
            && (step > 0 ==> index == if count - step > first { count - step } else { count - step - 1 })
        } else { index == count - 1 - step },
))]
fn resume_index(count: usize, preferred: Option<usize>, step: usize) -> usize {
    let first = match preferred {
        Some(index) if index < count => index,
        _ => return count - 1 - step,
    };
    if step == 0 {
        first
    } else if count - step > first {
        count - step
    } else {
        count - step - 1
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (kind@ == "commit".spec_bytes() && sha@ == source@)
))]
fn direct_tag(kind: &[u8], sha: &[u8], source: &[u8]) -> bool {
    equal_bytes(kind, "commit".as_bytes()) && equal_bytes(sha, source)
}

#[cfg_attr(verus_keep_ghost, verus_spec(needed => ensures
    needed == (!(marker is Some && marker->Some_0@ == source@)
        && label@ != (if report { "verified-report-index".spec_bytes() } else { "verified-compiler-index".spec_bytes() }))
))]
fn needs_receipt(marker: Option<&[u8]>, source: &[u8], label: &[u8], report: bool) -> bool {
    let marked = match marker {
        Some(sha) => equal_bytes(sha, source),
        None => false,
    };
    !marked && !verified_index("index.json".as_bytes(), label, report)
}

// Report consumers must also authenticate a receipt supplied alongside a
// verified index. A labeled compiler index is already authoritative.
#[cfg_attr(verus_keep_ghost, verus_spec(read => ensures read == (report || required)))]
fn check_receipt(report: bool, required: bool) -> bool {
    report || required
}

enum Admission {
    Accept,
    Skip,
    Reject,
}

#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    (action is Accept) == (valid == Some(true) || (valid is None && !required)),
    (action is Skip) == (valid is None && required),
    (action is Reject) == (valid == Some(false)),
))]
fn receipt_status(required: bool, valid: Option<bool>) -> Admission {
    match valid {
        Some(false) => Admission::Reject,
        None if required => Admission::Skip,
        _ => Admission::Accept,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    (action is Accept) == (tag@ == expected@ && draft == Some(false) && prerelease == Some(false)),
    (action is Skip) == (tag@ == expected@ && (draft == Some(true)
        || (draft == Some(false) && prerelease == Some(true)))),
))]
fn release_state(
    tag: &[u8],
    expected: &[u8],
    draft: Option<bool>,
    prerelease: Option<bool>,
) -> Admission {
    if !equal_bytes(tag, expected) {
        return Admission::Reject;
    }
    match (draft, prerelease) {
        (Some(true), _) | (Some(false), Some(true)) => Admission::Skip,
        (Some(false), Some(false)) => Admission::Accept,
        _ => Admission::Reject,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    (action is Skip) == (state@ == "starter".spec_bytes() && size == Some(0u64)),
    (action is Accept) == (
        state@ == "uploaded".spec_bytes() && size is Some && 0 < size->Some_0 <= 134217728
        && digest@.len() == 71 && digest@.subrange(0, 7) == "sha256:".spec_bytes()
        && { let hex = digest@.subrange(7, 71);
             forall|i: int| 0 <= i < 64 ==>
                (('0' as u8) <= (#[trigger] hex[i]) <= ('9' as u8)
                 || ('a' as u8) <= hex[i] <= ('f' as u8)) }
    ),
))]
fn asset_metadata(state: &[u8], size: Option<u64>, digest: &[u8]) -> Admission {
    let Some(size) = size else {
        return Admission::Reject;
    };
    if size == 0 && equal_bytes(state, "starter".as_bytes()) {
        return Admission::Skip;
    }
    if equal_bytes(state, "uploaded".as_bytes())
        && size > 0
        && size <= 128 * 1024 * 1024
        && digest.len() == 71
        && equal_bytes(&digest[0..7], "sha256:".as_bytes())
        && lowercase_hex(&digest[7..71], 64)
    {
        Admission::Accept
    } else {
        Admission::Reject
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (size == actual && expected@ == digest@)
))]
fn matches_bytes(size: u64, actual: u64, expected: &[u8], digest: &[u8]) -> bool {
    size == actual && equal_bytes(expected, digest)
}

// The I/O adapter authenticates the original bytes and decodes these fields.
// A missing kind is distinct from an invalid or null kind.
struct Document {
    kind: Option<Vec<u8>>,
    version: Vec<u8>,
    source: Vec<u8>,
    schema: Vec<u8>,
}

enum Role {
    Published,
    Candidate,
    PendingIndex,
    Layout,
    Plan,
}

// An invalid row occupies its slot. Only a missing or unstarted upload can
// yield to a lower priority asset in the same release.
struct Pending<T> {
    candidate: Option<T>,
    layout: Option<T>,
    plan: Option<T>,
    index: Option<T>,
}

#[cfg_attr(verus_keep_ghost, verus_spec(selected => ensures
    if rows.candidate is Some {
        selected == Some((Role::Candidate, rows.candidate->Some_0))
    } else if rows.layout is Some {
        selected == Some((Role::Layout, rows.layout->Some_0))
    } else if rows.plan is Some {
        selected == Some((Role::Plan, rows.plan->Some_0))
    } else if rows.index is Some {
        selected == Some((Role::PendingIndex, rows.index->Some_0))
    } else {
        selected is None
    }
))]
fn first_pending<T>(rows: Pending<T>) -> Option<(Role, T)> {
    match (rows.candidate, rows.layout, rows.plan, rows.index) {
        (Some(row), _, _, _) => Some((Role::Candidate, row)),
        (_, Some(row), _, _) => Some((Role::Layout, row)),
        (_, _, Some(row), _) => Some((Role::Plan, row)),
        (_, _, _, Some(row)) => Some((Role::PendingIndex, row)),
        _ => None,
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn wire(s: String) -> Seq<u8> {
        vstd::utf8::encode_utf8(s@)
    }

    spec fn accepts(doc: Document, role: Role, source: String) -> bool {
        let n = "lean-modules-".spec_bytes().len() as int;
        &&& n <= doc.version@.len()
        &&& doc.version@.subrange(0, n) == "lean-modules-".spec_bytes()
        &&& doc.version@.subrange(n, doc.version@.len() as int) == wire(source)
        &&& (if doc.kind is Some { doc.kind->Some_0@ == "compiler".spec_bytes() }
             else { role is Published })
        &&& (role is Layout || (doc.source@ == wire(source)
            && doc.schema@ == "lean-module-shards-v1".spec_bytes()))
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    (action is Skip) == (role is PendingIndex && doc.kind is None),
    (action is Accept) == accepts(*doc, *role, *source),
))]
fn bound_document(doc: &Document, role: &Role, source: &String) -> Admission {
    let compiler = match &doc.kind {
        Some(kind) => equal_bytes(kind.as_slice(), "compiler".as_bytes()),
        None if matches!(role, Role::PendingIndex) => return Admission::Skip,
        None => matches!(role, Role::Published),
    };
    let tag = doc.version.as_slice();
    let prefix = "lean-modules-".as_bytes();
    let sha = source.as_str().as_bytes();
    if compiler
        && tag.len() >= prefix.len()
        && equal_bytes(&tag[0..prefix.len()], prefix)
        && equal_bytes(&tag[prefix.len()..tag.len()], sha)
        && (matches!(role, Role::Layout)
            || equal_bytes(doc.source.as_slice(), sha)
                && equal_bytes(doc.schema.as_slice(), "lean-module-shards-v1".as_bytes()))
    {
        Admission::Accept
    } else {
        Admission::Reject
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn located(rows: Seq<String>, requested: Option<&str>, first: Option<usize>) -> bool {
        match first {
            Some(i) => requested is Some && i < rows.len()
                && wire(rows[i as int]) == requested->Some_0.spec_bytes()
                && forall|j: int| 0 <= j < i ==>
                    wire(#[trigger] rows[j]) != requested->Some_0.spec_bytes(),
            None => requested is None || forall|j: int| 0 <= j < rows.len() ==>
                wire(#[trigger] rows[j]) != requested->Some_0.spec_bytes(),
        }
    }

    spec fn position(count: int, first: Option<usize>, step: int, publishing: bool) -> int {
        if publishing { step }
        else if first is None { count - step - 1 }
        else if step == 0 { first->Some_0 as int }
        else if count - step > first->Some_0 { count - step }
        else { count - step - 1 }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(first => ensures located(rows@, requested, first)))]
fn locate(rows: &[String], requested: Option<&str>) -> Option<usize> {
    let Some(sha) = requested else { return None };
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= rows.len(), requested == Some(sha),
            forall|j: int| 0 <= j < i ==> wire(#[trigger] rows@[j]) != sha.spec_bytes(),
        decreases rows.len() - i,
    ))]
    while i < rows.len() {
        if equal_bytes(rows[i].as_str().as_bytes(), sha.as_bytes()) {
            return Some(i);
        }
        i += 1;
    }
    None
}

// Each query consumes a single tag from the current listing. The snapshot
// contains the first applicable authenticated document or the read error.
struct Query<'a> {
    source: &'a String,
    publishing: bool,
}

type Snapshot = Option<(Role, Document)>;

enum Decision {
    Take,
    Skip,
    Invalid(Role),
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn decides(snapshot: Snapshot, source: String, publishing: bool, take: bool) -> bool {
        match snapshot {
            None => !take,
            Some((role, doc)) => if role is PendingIndex && doc.kind is None { !take }
                else { accepts(doc, role, source) && take == (publishing == (role is Published)) },
        }
    }
}

// Consume the actual observation, including failures. There is no callback
// here that could replace it with another observation of the same source.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    match snapshot {
        Err(e) => result == Err::<Decision, E>(e),
        Ok(fact) => result is Ok
            && ((result->Ok_0 is Take) == decides(fact, *source, publishing, true))
            && ((result->Ok_0 is Skip) == decides(fact, *source, publishing, false)),
    }
))]
fn eligible<E>(
    source: &String,
    publishing: bool,
    snapshot: Result<Snapshot, E>,
) -> Result<Decision, E> {
    let Some((role, doc)) = snapshot? else {
        return Ok(Decision::Skip);
    };
    let published = matches!(role, Role::Published);
    match bound_document(&doc, &role, source) {
        Admission::Reject => Ok(Decision::Invalid(role)),
        Admission::Skip => Ok(Decision::Skip),
        Admission::Accept if published == publishing => Ok(Decision::Take),
        Admission::Accept => Ok(Decision::Skip),
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn observed<E, F: Fn(Query) -> Result<Snapshot, E>>(
        read: F, source: String, publishing: bool, take: bool,
    ) -> bool {
        exists|r| #[trigger] read.ensures((Query { source: &source, publishing },), r)
            && r is Ok && decides(r->Ok_0, source, publishing, take)
    }

    spec fn skipped<E, F: Fn(Query) -> Result<Snapshot, E>>(
        rows: Seq<String>, publishing: bool, first: Option<usize>, read: F, n: int,
    ) -> bool {
        forall|j: int| 0 <= j < n ==> {
            let i = #[trigger] position(rows.len() as int, first, j, publishing);
            0 <= i < rows.len() && observed(read, rows[i], publishing, false)
        }
    }

    spec fn walked<E, F: Fn(Query) -> Result<Snapshot, E>>(
        rows: Seq<String>, publishing: bool, request: Option<&str>, read: F, out: Option<String>,
    ) -> bool {
        exists|first| #[trigger] located(rows, request, first) && match out {
            None => skipped(rows, publishing, first, read, rows.len() as int),
            Some(source) => exists|step: int| 0 <= step < rows.len()
                && #[trigger] skipped(rows, publishing, first, read, step)
                && {
                    let i = position(rows.len() as int, first, step, publishing);
                    0 <= i < rows.len() && source == rows[i]
                        && observed(read, source, publishing, true)
                },
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        forall|q: Query| #[trigger] read.requires((q,)),
        forall|s: &String, k: &Role| #[trigger] reject.requires((s, k)),
    ensures result is Ok ==> walked(rows@, publishing, request, *read, result->Ok_0),
))]
fn walk<E, F, R>(
    rows: &[String],
    publishing: bool,
    request: Option<&str>,
    read: &F,
    reject: &R,
) -> Result<Option<String>, E>
where
    F: Fn(Query) -> Result<Snapshot, E>,
    R: Fn(&String, &Role) -> E,
{
    let first = locate(rows, request);
    let mut step = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            step <= rows.len(), located(rows@, request, first),
            skipped(rows@, publishing, first, *read, step as int),
            forall|q: Query| #[trigger] read.requires((q,)),
            forall|s: &String, k: &Role| #[trigger] reject.requires((s, k)),
        decreases rows.len() - step,
    ))]
    while step < rows.len() {
        let index = if publishing {
            step
        } else {
            resume_index(rows.len(), first, step)
        };
        let source = &rows[index];
        let query = Query { source, publishing };
        let snapshot = read(query);
        let decision = eligible(source, publishing, snapshot)?;
        // Both exits must agree with this read, even if another read of the
        // same source could return a different fact or an error.
        match decision {
            Decision::Take => {
                #[cfg(verus_keep_ghost)]
                proof! { assert(snapshot is Ok && decides(snapshot->Ok_0, *source, publishing, true)); }
                return Ok(Some(source.clone()));
            }
            Decision::Skip => {}
            Decision::Invalid(role) => return Err(reject(source, &role)),
        }
        #[cfg(verus_keep_ghost)]
        proof! { assert(snapshot is Ok && decides(snapshot->Ok_0, *source, publishing, false)); }
        step += 1;
    }
    Ok(None)
}

// The adapter supplies first-parent history, tag membership, authenticated
// bytes decoded into fields, and errors. No callback selects a winner.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        older.requires(()),
        bad_request.requires(()),
        forall|m: &Option<String>| #[trigger] refresh.requires((m,)),
        forall|q: Query| #[trigger] read.requires((q,)),
        forall|s: &String, k: &Role| #[trigger] reject.requires((s, k)),
    ensures result is Ok ==> {
        preferred is Some && preferred->Some_0.spec_bytes().len() > 0 ==> {
            let sha = preferred->Some_0.spec_bytes();
            sha.len() == 40 && forall|i: int| 0 <= i < 40 ==>
                (('0' as u8) <= (#[trigger] sha[i]) <= ('9' as u8)
                    || ('a' as u8) <= sha[i] <= ('f' as u8))
        }
    },
    result is Ok ==> {
        let marker = result->Ok_0.0;
        (marker is Some && walked(recent@, true, None, read, marker))
            || (walked(recent@, true, None, read, None)
                && exists|prev| #[trigger] older.ensures((), prev) && prev is Ok
                    && walked(prev->Ok_0@, true, None, read, marker))
    },
    result is Ok ==> {
        let (marker, selected) = result->Ok_0;
        let hint = if preferred is Some && preferred->Some_0.spec_bytes().len() > 0 { preferred } else { None };
        if marker is Some && wire(marker->Some_0) == tip.spec_bytes() {
            selected@ == tip@
        } else {
            exists|next| #[trigger] refresh.ensures((&marker,), next) && next is Ok
                && (walked(next->Ok_0@, false, hint, read, Some(selected))
                    || (walked(next->Ok_0@, false, hint, read, None) && selected@ == tip@))
        }
    },
))]
fn choose<E, F, R, H, T, B>(
    tip: &str,
    preferred: Option<&str>,
    recent: &[String],
    older: H,
    refresh: T,
    read: F,
    reject: R,
    bad_request: B,
) -> Result<(Option<String>, String), E>
where
    F: Fn(Query) -> Result<Snapshot, E>,
    R: Fn(&String, &Role) -> E,
    H: FnOnce() -> Result<Vec<String>, E>,
    T: FnOnce(&Option<String>) -> Result<Vec<String>, E>,
    B: FnOnce() -> E,
{
    let mut marker = walk(recent, true, None, &read, &reject)?;
    if marker.is_none() {
        let before = older()?;
        marker = walk(before.as_slice(), true, None, &read, &reject)?;
    }
    let request = match preferred {
        Some(sha) if !sha.as_bytes().is_empty() => {
            if !crate::publication_policy::commit_id(sha.as_bytes()) {
                return Err(bad_request());
            }
            Some(sha)
        }
        _ => None,
    };
    if let Some(sha) = &marker {
        if equal_bytes(sha.as_str().as_bytes(), tip.as_bytes()) {
            return Ok((marker, tip.to_owned()));
        }
    }
    let rows = refresh(&marker)?;
    let selected = match walk(rows.as_slice(), false, request, &read, &reject)? {
        Some(source) => source,
        None => tip.to_owned(),
    };
    Ok((marker, selected))
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::compiler_pin::runtime::{PinResult, Reads};
    use crate::module_promotion::runtime::field;
    use crate::publication_policy::commit_id;
    use crate::sparse_manifest::runtime::decode;
    use crate::{INDEX_ASSET, PLAN_ASSET};
    use serde_json::{Value, json, value::RawValue};
    use sha2::{Digest, Sha256};
    use std::collections::BTreeMap;

    const CANDIDATE: &str = "candidate-index.json";
    const LAYOUT: &str = "publication-layout.json";
    const RECEIPT: &str = "published.json";

    type Rows = BTreeMap<String, Value>;

    pub(crate) fn marker_source(reads: &impl Reads, report: bool) -> PinResult<Option<String>> {
        let name = if report {
            "heads/lean-modules-published-report"
        } else {
            "heads/lean-modules-published"
        };
        let refs = reads.api(&format!("git/matching-refs/{name}"))?;
        let expected = format!("refs/{name}");
        let mut marker = None;
        for row in refs.as_array().ok_or("invalid publication marker refs")? {
            if field(row, "ref")? == expected {
                let sha = field(&row["object"], "sha")?;
                if marker.is_some() || !commit_id(sha.as_bytes()) {
                    return Err("expected one lowercase 40-hex publication marker".into());
                }
                marker = Some(sha.to_owned());
            }
        }
        Ok(marker)
    }

    pub(crate) fn publication_refs(
        reads: &impl Reads,
    ) -> PinResult<BTreeMap<String, Option<Value>>> {
        let mut refs = BTreeMap::new();
        for page in reads.pages("git/matching-refs/tags/lean-modules-?per_page=100")? {
            for row in page.as_array().ok_or("invalid publication refs")? {
                if let Some(source) = field(row, "ref")?
                    .strip_prefix("refs/tags/lean-modules-")
                    .filter(|s| commit_id(s.as_bytes()))
                {
                    refs.insert(
                        source.to_owned(),
                        Some(row.get("object").ok_or("missing tag object")?.clone()),
                    );
                }
            }
        }
        Ok(refs)
    }

    fn bytes(value: &Value) -> &[u8] {
        value.as_str().unwrap_or_default().as_bytes()
    }

    pub(crate) fn exact_release(
        reads: &impl Reads,
        tag: &str,
        source: &str,
        object: &Value,
    ) -> PinResult<Rows> {
        if !direct_tag(
            bytes(&object["type"]),
            bytes(&object["sha"]),
            source.as_bytes(),
        ) {
            return Err(format!("Release tag {tag} differs from its protected source").into());
        }
        let mut assets = Rows::new();
        let Some(mut release) = reads.optional(&format!("releases/tags/{tag}"))? else {
            return Ok(assets);
        };
        match release_state(
            bytes(&release["tag_name"]),
            tag.as_bytes(),
            release["draft"].as_bool(),
            release["prerelease"].as_bool(),
        ) {
            Admission::Reject => return Err(format!("unexpected Release for {tag}").into()),
            Admission::Skip => return Ok(assets),
            Admission::Accept => {}
        }
        let Value::Array(rows) = release["assets"].take() else {
            return Err("invalid Release assets".into());
        };
        for row in rows {
            let name = field(&row, "name")?.to_owned();
            if assets.insert(name, row).is_some() {
                return Err(format!("duplicate Release asset name for {tag}").into());
            }
        }
        Ok(assets)
    }

    pub(crate) fn uploaded<'a>(assets: &'a Rows, name: &str) -> PinResult<Option<&'a Value>> {
        let Some(row) = assets.get(name) else {
            return Ok(None);
        };
        match asset_metadata(
            bytes(&row["state"]),
            row["size"].as_u64(),
            bytes(&row["digest"]),
        ) {
            Admission::Skip => Ok(None),
            Admission::Accept => Ok(Some(row)),
            Admission::Reject => Err(format!("invalid Release metadata for {name}").into()),
        }
    }

    fn authentic(row: &Value, data: &[u8]) -> bool {
        let digest = format!("sha256:{:x}", Sha256::digest(data));
        matches_bytes(
            row["size"].as_u64().unwrap_or_default(),
            data.len() as u64,
            bytes(&row["digest"]),
            digest.as_bytes(),
        )
    }

    pub(crate) fn read_asset(reads: &impl Reads, row: &Value) -> PinResult<Value> {
        Ok(read_asset_with_owner_wire(reads, row)?.0)
    }

    pub(crate) fn read_asset_with_owner_wire(
        reads: &impl Reads,
        row: &Value,
    ) -> PinResult<(Value, Option<Box<RawValue>>)> {
        let id = row["id"]
            .as_u64()
            .filter(|&id| id > 0)
            .ok_or("expected a positive GitHub ID")?;
        let data = reads.asset(id)?;
        let name = field(row, "name")?;
        if !authentic(row, &data) {
            return Err(format!("Release asset {name} differs from its digest or size").into());
        }
        let (value, wire) = if crate::publication_policy::is_report_owners_asset(name.as_bytes()) {
            crate::unique_json::owner_document(&data)?
        } else {
            (decode(&data)?, None)
        };
        if !value.is_object() {
            return Err(format!("expected an object in Release asset {name}").into());
        }
        Ok((value, wire))
    }

    fn document(mut value: Value) -> Document {
        fn take(field: &mut Value) -> Vec<u8> {
            match field.take() {
                Value::String(s) => s.into_bytes(),
                _ => Vec::new(),
            }
        }
        Document {
            kind: value.get_mut("kind").map(take),
            version: take(&mut value["version"]),
            source: take(&mut value["source"]),
            schema: take(&mut value["schema"]),
        }
    }

    // Report receipts, when present, bind the index even after the label is set.
    pub(crate) fn promoted_index(
        reads: &impl Reads,
        tag: &str,
        source: &str,
        assets: &Rows,
        marker: Option<&str>,
        report: bool,
    ) -> PinResult<Option<Value>> {
        let Some(index) = uploaded(assets, INDEX_ASSET)? else {
            uploaded(assets, CANDIDATE)?;
            return Ok(None);
        };
        let required = needs_receipt(
            marker.map(str::as_bytes),
            source.as_bytes(),
            bytes(&index["label"]),
            report,
        );
        if check_receipt(report, required) {
            let valid = if let Some(receipt) = uploaded(assets, RECEIPT)? {
                let evidence =
                    serde_json::to_vec(&json!({"index_digest": index["digest"], "version": tag}))?;
                Some(authentic(receipt, &evidence))
            } else {
                None
            };
            match receipt_status(required, valid) {
                Admission::Reject => {
                    return Err(format!("promotion differs from its index for {tag}").into());
                }
                Admission::Skip => return Ok(None),
                Admission::Accept => (),
            }
        }
        Ok(Some(read_asset(reads, index)?))
    }

    fn pending_plan(reads: &impl Reads, assets: &Rows) -> PinResult<Option<(Role, Document)>> {
        // Only inspect the in-memory listing here. Fetch one body after selection.
        let rows = Pending {
            candidate: uploaded(assets, CANDIDATE).transpose(),
            layout: uploaded(assets, LAYOUT).transpose(),
            plan: uploaded(assets, PLAN_ASSET).transpose(),
            index: uploaded(assets, INDEX_ASSET).transpose(),
        };
        let Some((role, row)) = first_pending(rows) else {
            return Ok(None);
        };
        Ok(Some((role, document(read_asset(reads, row?)?))))
    }

    pub(crate) fn select(
        reads: &impl Reads,
        tip: &str,
        preferred: Option<&str>,
    ) -> PinResult<(Option<String>, String)> {
        if !commit_id(tip.as_bytes()) {
            return Err("invalid protected dev tip".into());
        }
        let marker = marker_source(reads, false)?;
        let refs = std::cell::RefCell::new(publication_refs(reads)?);
        let remaining = std::cell::Cell::new(refs.borrow().len());
        let mut recent = Vec::new();
        if remaining.get() != 0 {
            recent = reads.history(tip, marker.as_deref())?;
            recent.extend(marker.iter().cloned());
        }
        // A consumed tag remains distinct from an untagged commit, even on
        // failure. Only a fresh listing permits another read of that tag.
        choose(
            tip,
            preferred,
            &recent,
            || {
                if let Some(boundary) = marker.as_deref().filter(|_| remaining.get() != 0) {
                    Ok(reads.history(boundary, None)?.into_iter().skip(1).collect())
                } else {
                    Ok(Vec::new())
                }
            },
            |published| {
                let tags = publication_refs(reads)?;
                if tags.is_empty() {
                    return Ok(Vec::new());
                }
                let mut rows = reads.history(tip, published.as_deref())?;
                rows.retain(|source| tags.contains_key(source));
                remaining.set(tags.len());
                refs.replace(tags);
                Ok(rows)
            },
            |Query { source, publishing }| {
                let Some(object) = refs.borrow_mut().get_mut(source).map(Option::take) else {
                    return Ok(None);
                };
                let object = object.ok_or("compiler tag already read in this listing")?;
                remaining.set(remaining.get() - 1);
                let tag = format!("lean-modules-{source}");
                let assets = exact_release(reads, &tag, source, &object)?;
                let mark = if publishing { marker.as_deref() } else { None };
                if let Some(doc) = promoted_index(reads, &tag, source, &assets, mark, false)? {
                    Ok(Some((Role::Published, document(doc))))
                } else if publishing {
                    Ok(None)
                } else {
                    pending_plan(reads, &assets)
                }
            },
            |source, role| {
                let tag = format!("lean-modules-{source}");
                let name = match role {
                    Role::Published => {
                        return format!("compiler index differs from its source for {tag}").into();
                    }
                    Role::Candidate => CANDIDATE,
                    Role::Layout => LAYOUT,
                    Role::Plan => PLAN_ASSET,
                    Role::PendingIndex => INDEX_ASSET,
                };
                format!("compiler plan {tag}/{name} differs from its source").into()
            },
            || "COMPILER_RESUME_SOURCE must be a lowercase full commit SHA".into(),
        )
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use std::{cell::RefCell, collections::VecDeque, path::Path};

        const TIP: &str = "dddddddddddddddddddddddddddddddddddddddd";
        const NEW: &str = "cccccccccccccccccccccccccccccccccccccccc";
        const OLD: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
        const BASE: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";

        enum Read {
            Marker(Value),
            Tags(Vec<Value>),
            History(&'static str, Option<&'static str>, Vec<&'static str>),
            Release(&'static str, Option<Value>),
            Asset(u64, Vec<u8>),
        }
        use Read::*;

        struct Mock(RefCell<VecDeque<Read>>);

        impl Mock {
            fn next(&self) -> Read {
                self.0.borrow_mut().pop_front().expect("unexpected read")
            }
        }

        impl Reads for Mock {
            fn api(&self, endpoint: &str) -> PinResult<Value> {
                assert_eq!(endpoint, "git/matching-refs/heads/lean-modules-published");
                let Marker(rows) = self.next() else {
                    panic!("unexpected marker lookup")
                };
                Ok(rows)
            }

            fn optional(&self, endpoint: &str) -> PinResult<Option<Value>> {
                let Release(sha, value) = self.next() else {
                    panic!("unexpected {endpoint}")
                };
                assert_eq!(endpoint, format!("releases/tags/lean-modules-{sha}"));
                Ok(value)
            }

            fn pages(&self, endpoint: &str) -> PinResult<Vec<Value>> {
                assert_eq!(
                    endpoint,
                    "git/matching-refs/tags/lean-modules-?per_page=100"
                );
                let Tags(pages) = self.next() else {
                    panic!("unexpected tag lookup")
                };
                Ok(pages)
            }

            fn history(&self, tip: &str, marker: Option<&str>) -> PinResult<Vec<String>> {
                let History(head, end, rows) = self.next() else {
                    panic!("unexpected history")
                };
                assert_eq!((tip, marker), (head, end));
                Ok(rows.into_iter().map(str::to_owned).collect())
            }

            fn asset(&self, id: u64) -> PinResult<Vec<u8>> {
                let Asset(expected, data) = self.next() else {
                    panic!("unexpected asset {id}")
                };
                assert_eq!(id, expected);
                Ok(data)
            }

            fn download(&self, _: &str, _: &str, _: &Path) -> PinResult<()> {
                panic!("selection must not download a run artifact")
            }
        }

        fn run(calls: Vec<Read>, preferred: Option<&str>) -> PinResult<(Option<String>, String)> {
            let mock = Mock(RefCell::new(calls.into()));
            let result = select(&mock, TIP, preferred);
            assert!(mock.0.borrow().is_empty(), "missing reads: {result:?}");
            result
        }

        fn marker(sha: &str) -> Read {
            Marker(json!([{"ref":"refs/heads/lean-modules-published","object":{"sha":sha}}]))
        }

        fn tag(sha: &str) -> Value {
            json!({"ref":format!("refs/tags/lean-modules-{sha}"), "object":{"type":"commit","sha":sha}})
        }

        fn release(sha: &'static str, assets: Value) -> Read {
            Release(
                sha,
                Some(json!({"tag_name":format!("lean-modules-{sha}"),
                "draft":false, "prerelease":false, "assets":assets})),
            )
        }

        fn row(name: &str, id: u64, data: &[u8]) -> Value {
            json!({"name":name,"id":id,"state":"uploaded","size":data.len(),
                "digest":format!("sha256:{:x}", Sha256::digest(data))})
        }

        fn plan(sha: &str) -> Value {
            json!({"version":format!("lean-modules-{sha}"), "source":sha,
                "kind":"compiler","schema":"lean-module-shards-v1"})
        }

        #[test]
        fn only_the_authenticated_owners_asset_accepts_deep_metadata() {
            let body = format!(
                r#"{{"schema":"report-progress-v1","source":"{OLD}","compiler_parent":{{"run":10,"attempt":2}},"metadata":{}9007199254740993.0{}}}"#,
                "[".repeat(130),
                "]".repeat(130),
            )
            .into_bytes();
            let read = |name, data: Vec<u8>| {
                let asset = row(name, 42, &body);
                let remote = Mock(RefCell::new(VecDeque::from([Asset(42, data)])));
                let result = read_asset(&remote, &asset);
                assert!(remote.0.borrow().is_empty());
                result
            };
            let layout =
                read(crate::publication_policy::REPORT_OWNERS_ASSET, body.clone()).unwrap();
            assert_eq!(layout["source"], OLD);
            assert_eq!(layout["compiler_parent"], json!({"run":10,"attempt":2}));
            for name in [
                "report-progress-v1.json",
                "report-compiler-owners-v1.json.old",
            ] {
                let error = read(name, body.clone()).unwrap_err();
                assert!(error.to_string().contains("recursion limit exceeded"));
            }
            let mut changed = body.clone();
            changed[0] = b'[';
            let error = read(crate::publication_policy::REPORT_OWNERS_ASSET, changed).unwrap_err();
            assert!(
                error
                    .to_string()
                    .contains("differs from its digest or size")
            );
        }

        #[test]
        fn a_valid_plan_cannot_mask_a_conflicting_layout() {
            let valid_plan = plan(OLD).to_string();
            for source in [NEW, OLD] {
                let layout = plan(source).to_string().into_bytes();
                let calls = vec![
                    Marker(json!([])),
                    Tags(vec![json!([])]),
                    Tags(vec![json!([tag(OLD)])]),
                    History(TIP, None, vec![TIP, OLD]),
                    release(
                        OLD,
                        json!([
                            row("compiler-plan-v2.json", 1, valid_plan.as_bytes()),
                            row("publication-layout.json", 2, &layout),
                        ]),
                    ),
                    Asset(2, layout),
                ];
                let result = run(calls, None);
                if source == NEW {
                    assert!(
                        result
                            .unwrap_err()
                            .to_string()
                            .contains("publication-layout.json")
                    );
                } else {
                    assert_eq!(result.unwrap(), (None, OLD.into()));
                }
            }
        }

        #[test]
        fn older_receipt_supplies_the_boundary_for_a_fresh_resume_walk() {
            let mut combined = plan(BASE);
            combined.as_object_mut().unwrap().remove("kind");
            let data = combined.to_string().into_bytes();
            let index = row("index.json", 1, &data);
            let evidence = format!(
                "{{\"index_digest\":{},\"version\":\"lean-modules-{BASE}\"}}",
                index["digest"]
            );
            let receipt = row("published.json", 2, evidence.as_bytes());
            let layout = format!("{{\"version\":\"lean-modules-{OLD}\",\"kind\":\"compiler\"}}");
            let calls = vec![
                marker(OLD),
                Tags(vec![json!([tag(NEW)]), json!([tag(OLD), tag(BASE)])]),
                History(TIP, Some(OLD), vec![TIP, NEW]),
                Release(NEW, None),
                release(
                    OLD,
                    json!([{"name":"index.json","state":"starter","size":0}]),
                ),
                History(OLD, None, vec![OLD, BASE]),
                release(BASE, json!([index, receipt])),
                Asset(1, data),
                Tags(vec![json!([tag(NEW), tag(OLD), tag(BASE)])]),
                History(TIP, Some(BASE), vec![TIP, NEW, OLD]),
                release(
                    OLD,
                    json!([row("publication-layout.json", 3, layout.as_bytes())]),
                ),
                Asset(3, layout.into_bytes()),
            ];
            assert_eq!(
                run(calls, Some("")).unwrap(),
                (Some(BASE.into()), OLD.into())
            );
        }

        #[test]
        fn rechecks_preferred_release_and_resumes_oldest_after_promotion() {
            let data = plan(NEW).to_string().into_bytes();
            let mut index = row("index.json", 1, &data);
            let old = plan(OLD).to_string().into_bytes();
            let mut calls = vec![
                Marker(json!([{"ref":"refs/heads/lean-modules-published-report"}])),
                Tags(vec![json!([tag(NEW)])]),
                History(TIP, None, vec![TIP, NEW, OLD]),
                release(NEW, json!([index])),
                Tags(vec![json!([tag(TIP), tag(NEW), tag(OLD)])]),
                History(TIP, None, vec![TIP, NEW, OLD]),
            ];
            index["label"] = json!("verified-compiler-index");
            calls.extend([
                release(NEW, json!([index,{"name":"published.json"}])),
                Asset(1, data),
                release(
                    OLD,
                    json!([row("candidate-index.json",2,&old),{"name":"publication-layout.json"}]),
                ),
                Asset(2, old),
            ]);
            assert_eq!(run(calls, Some(NEW)).unwrap(), (None, OLD.into()));
        }

        #[test]
        fn marker_requires_an_authentic_index_and_does_not_bypass_preference_validation() {
            for preferred in [None, Some("INVALID")] {
                let data = plan(TIP).to_string().into_bytes();
                let calls = vec![
                    marker(TIP),
                    Tags(vec![json!([tag(TIP), tag(OLD)])]),
                    History(TIP, Some(TIP), vec![]),
                    release(TIP, json!([row("index.json", 1, &data)])),
                    Asset(1, data),
                ];
                let result = run(calls, preferred);
                if preferred.is_none() {
                    assert_eq!(result.unwrap(), (Some(TIP.into()), TIP.into()));
                } else {
                    assert!(
                        result
                            .unwrap_err()
                            .to_string()
                            .contains("COMPILER_RESUME_SOURCE")
                    );
                }
            }
        }

        #[test]
        fn only_an_eligible_preference_precedes_the_oldest_pending_plan() {
            for preferred in [NEW, BASE, TIP] {
                let mut calls = vec![
                    Marker(json!([])),
                    Tags(vec![
                        json!([{"ref":format!("refs/tags/lean-modules-{TIP}-report")}]),
                    ]),
                    Tags(vec![json!([tag(OLD), tag(NEW), tag(BASE)])]),
                    History(TIP, None, vec![TIP, NEW, OLD]),
                ];
                let source = if preferred == NEW { NEW } else { OLD };
                let name = if source == NEW {
                    "index.json"
                } else {
                    "compiler-plan-v2.json"
                };
                let data = plan(source).to_string().into_bytes();
                calls.extend([
                    release(source, json!([row(name, 1, &data)])),
                    Asset(1, data),
                ]);
                assert_eq!(run(calls, Some(preferred)).unwrap(), (None, source.into()));
            }
        }

        #[test]
        fn ignores_incomplete_legacy_index_and_previews_then_falls_back_to_tip() {
            let calls = vec![
                Marker(json!([])),
                Tags(vec![json!([])]),
                Tags(vec![json!([tag(TIP), tag(NEW), tag(OLD), tag(BASE)])]),
                History(TIP, None, vec![TIP, NEW, OLD, BASE]),
                release(BASE, json!([row("index.json", 1, b"{}")])),
                Asset(1, b"{}".to_vec()),
                Release(
                    OLD,
                    Some(json!({"tag_name":format!("lean-modules-{OLD}"),
                    "draft":true, "prerelease":false})),
                ),
                Release(
                    NEW,
                    Some(json!({"tag_name":format!("lean-modules-{NEW}"),
                    "draft":false, "prerelease":true})),
                ),
                Release(TIP, None),
            ];
            assert_eq!(run(calls, None).unwrap(), (None, TIP.into()));
        }

        #[test]
        fn refuses_wrong_tag_duplicate_assets_and_unbound_receipts_before_download() {
            let mut wrong = tag(OLD);
            wrong["object"]["sha"] = json!(NEW);
            let calls = vec![
                Marker(json!([])),
                Tags(vec![json!([wrong])]),
                History(TIP, None, vec![TIP, OLD]),
            ];
            assert!(
                run(calls, None)
                    .unwrap_err()
                    .to_string()
                    .contains("protected source")
            );
            let index = row("index.json", 1, b"{}");
            let expected = format!(
                "{{\"index_digest\":{},\"version\":\"lean-modules-{TIP}\"}}",
                index["digest"]
            );
            let mut wrong_size = row("published.json", 2, expected.as_bytes());
            let mut wrong_digest = wrong_size.clone();
            wrong_size["size"] = json!(expected.len() + 1);
            wrong_digest["digest"] = json!(format!("sha256:{}", "a".repeat(64)));
            for (assets, error) in [
                (json!([index, index]), "duplicate"),
                (json!([index, wrong_digest]), "promotion"),
                (json!([index, wrong_size]), "promotion"),
                (
                    json!([{"name":"candidate-index.json","state":"starter","size":1}]),
                    "metadata",
                ),
            ] {
                let calls = vec![
                    Marker(json!([])),
                    Tags(vec![json!([tag(TIP)])]),
                    History(TIP, None, vec![TIP]),
                    release(TIP, assets),
                ];
                assert!(run(calls, None).unwrap_err().to_string().contains(error));
            }
        }

        #[test]
        fn verifies_original_bytes_and_source_before_resuming() {
            let mut null_kind = plan(OLD);
            null_kind["kind"] = Value::Null;
            let mut wrong_source = plan(OLD);
            wrong_source["source"] = json!(NEW);
            for (body, error) in [
                (wrong_source.to_string(), "source"),
                (null_kind.to_string(), "source"),
                (r#"{"unused":{"x":1,"x":1}}"#.to_owned(), "duplicate"),
                (plan(OLD).to_string(), "digest"),
            ] {
                let mut data = body.into_bytes();
                let asset = row("index.json", 1, &data);
                if error == "digest" {
                    data[0] ^= 1;
                }
                let calls = vec![
                    Marker(json!([])),
                    Tags(vec![json!([])]),
                    Tags(vec![json!([tag(OLD)])]),
                    History(TIP, None, vec![TIP, OLD]),
                    release(OLD, json!([asset])),
                    Asset(1, data),
                ];
                assert!(run(calls, None).unwrap_err().to_string().contains(error));
            }
        }
    }
}
