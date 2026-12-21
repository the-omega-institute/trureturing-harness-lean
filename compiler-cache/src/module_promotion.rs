//! Protected transfer and promotion of a module index.
use crate::publication_policy::{equal_bytes, lowercase_hex};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (repository@ == "the-omega-institute/trureturing".spec_bytes() && workflow)
))]
fn writer(repository: &[u8], workflow: bool) -> bool {
    workflow && equal_bytes(repository, "the-omega-institute/trureturing".as_bytes())
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (schema && version && source && kind)
))]
fn baseline_identity(schema: bool, version: bool, source: bool, kind: bool) -> bool {
    schema && version && source && kind
}

enum IndexChoice {
    Candidate,
    Final,
    Base,
}

#[cfg_attr(verus_keep_ghost, verus_spec(choice => ensures
    (choice is Candidate) == (!same && candidate),
    (choice is Final) == (!same && !candidate && promoted),
    (choice is Base) == (same || (!candidate && !promoted))
))]
fn choose_index(same: bool, candidate: bool, promoted: bool) -> IndexChoice {
    if same {
        IndexChoice::Base
    } else if candidate {
        IndexChoice::Candidate
    } else if promoted {
        IndexChoice::Final
    } else {
        IndexChoice::Base
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (kind && version && mathlib && capacity > 0 && expected@ == actual@)
))]
fn layout_matches(
    kind: bool,
    version: bool,
    mathlib: bool,
    capacity: u64,
    expected: &[u8],
    actual: &[u8],
) -> bool {
    kind && version && mathlib && capacity > 0 && equal_bytes(expected, actual)
}

// Sorted target positions must form exactly 0..count, including multiplicity.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (positions@.len() == count && forall|i:int| 0 <= i < positions@.len() ==> #[trigger] positions@[i] == i)
))]
fn exact_membership(positions: &[usize], count: usize) -> bool {
    if positions.len() != count {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= positions@.len(),
            forall|j:int| 0 <= j < i ==> #[trigger] positions@[j] == j,
        decreases positions.len() - i
    ))]
    while i < positions.len() {
        if positions[i] != i {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (compiler && verified)
))]
fn compiler_label(compiler: bool, verified: bool) -> bool {
    compiler && verified
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok ==> expected@ == calculated@ && expected@ == advertised@ && expected@.len() == 64,
    ok ==> forall|i: int| 0 <= i < 64 ==>
       (('0' as u8) <= (#[trigger] expected@[i]) <= ('9' as u8) || ('a' as u8) <= expected@[i] <= ('f' as u8))
))]
fn verified_digest(expected: &[u8], calculated: &[u8], advertised: &[u8]) -> bool {
    lowercase_hex(expected, 64)
        && equal_bytes(expected, calculated)
        && equal_bytes(expected, advertised)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (!report || (compiler_matches && (!has_previous || old_is_base || new_is_base)))
))]
fn history(
    report: bool,
    compiler_matches: bool,
    has_previous: bool,
    old_is_base: bool,
    new_is_base: bool,
) -> bool {
    !report || (compiler_matches && (!has_previous || old_is_base || new_is_base))
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (forall|i:int| 0 <= i < statuses@.len() ==> (#[trigger] statuses@[i]) == 1)
))]
fn all_confirmed(statuses: &[u8]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= statuses.len(),
            forall|j:int| 0 <= j < i ==> (#[trigger] statuses@[j]) == 1,
        decreases statuses.len() - i
    ))]
    while i < statuses.len() {
        if statuses[i] != 1 {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok ==> uploaded && size > 0 && digest@.len() == 64,
    ok ==> forall|i: int| 0 <= i < 64 ==>
        (('0' as u8) <= (#[trigger] digest@[i]) <= ('9' as u8)
         || ('a' as u8) <= digest@[i] <= ('f' as u8))
))]
pub(crate) fn receipt_metadata(uploaded: bool, size: u64, digest: &[u8]) -> bool {
    uploaded && size > 0 && lowercase_hex(digest, 64)
}

enum SplitChoice {
    Use,
    SkipLegacy,
    Reject,
}

#[cfg_attr(verus_keep_ghost, verus_spec(choice => ensures
    (choice is Use) == (members && identity && owner),
    (choice is SkipLegacy) == (members && identity && !owner && !addressed && historical),
    (choice is Reject) == (!members || !identity || (!owner && (addressed || !historical)))
))]
fn split_choice(
    members: bool,
    identity: bool,
    owner: bool,
    addressed: bool,
    historical: bool,
) -> SplitChoice {
    if !members || !identity {
        SplitChoice::Reject
    } else if owner {
        SplitChoice::Use
    } else if !addressed && historical {
        SplitChoice::SkipLegacy
    } else {
        SplitChoice::Reject
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (nonempty && !duplicate && !collision && length <= 512)
))]
fn child_allowed(nonempty: bool, duplicate: bool, collision: bool, length: usize) -> bool {
    nonempty && !duplicate && !collision && length <= 512
}

enum Resolution {
    Keep,
    CheckOwner,
    Reject,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result is Keep) == (!different && !owner_conflict),
    (result is CheckOwner) == (different && report && owned && !owner_conflict),
    (result is Reject) == (owner_conflict || (different && (!report || !owned)))
))]
fn resolve_receipt(report: bool, different: bool, owned: bool, owner_conflict: bool) -> Resolution {
    if owner_conflict || (different && (!report || !owned)) {
        Resolution::Reject
    } else if different {
        Resolution::CheckOwner
    } else {
        Resolution::Keep
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (commit && target@ == source@ && source@.len() == 40)
))]
fn receipt_source(commit: bool, target: &[u8], source: &[u8]) -> bool {
    commit && source.len() == 40 && equal_bytes(target, source)
}

enum Transfer {
    Upload,
    Recover,
    ReadBack,
    Conflict,
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (protected && addressed && checkout@ == source@ && source@.len() == 40)
))]
fn stage_allowed(protected: bool, addressed: bool, checkout: &[u8], source: &[u8]) -> bool {
    protected && addressed && source.len() == 40 && equal_bytes(checkout, source)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (authorized && report && source_only && compiler_matches && layout_matches_plan)
))]
fn report_plan_allowed(
    authorized: bool,
    report: bool,
    source_only: bool,
    compiler_matches: bool,
    layout_matches_plan: bool,
) -> bool {
    authorized && report && source_only && compiler_matches && layout_matches_plan
}

#[cfg_attr(verus_keep_ghost, verus_spec(miss => ensures
    miss == (!present || (starter && size == 0))
))]
fn missing_plan(present: bool, starter: bool, size: u64) -> bool {
    !present || (starter && size == 0)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (compiler && schema && version && checkout@ == source@ && source@.len() == 40)
))]
fn saved_plan(compiler: bool, schema: bool, version: bool, checkout: &[u8], source: &[u8]) -> bool {
    compiler && schema && version && source.len() == 40 && equal_bytes(checkout, source)
}

#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    (action is Upload) == !present,
    (action is Recover) == (present && named && starter && empty && !retried),
    (action is ReadBack) == (present && named && !starter && uploaded && identical),
    (action is Conflict) == (present && (!named || if starter { !empty || retried } else { !uploaded || !identical }))
))]
fn transfer(
    present: bool,
    named: bool,
    starter: bool,
    empty: bool,
    retried: bool,
    uploaded: bool,
    identical: bool,
) -> Transfer {
    if !present {
        Transfer::Upload
    } else if !named {
        Transfer::Conflict
    } else if starter && empty && !retried {
        Transfer::Recover
    } else if !starter && uploaded && identical {
        Transfer::ReadBack
    } else {
        Transfer::Conflict
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (read_back@ == verified@ && read_back@.len() > 0 && metadata_matches && verified_label)
))]
fn accepted(
    read_back: &[u8],
    verified: &[u8],
    metadata_matches: bool,
    verified_label: bool,
) -> bool {
    !read_back.is_empty() && equal_bytes(read_back, verified) && metadata_matches && verified_label
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (uploaded && exact_metadata && fingerprint@.len() == 64 && label@ == fingerprint@
        && forall|i:int| 0 <= i < 64 ==>
        (('0' as u8) <= (#[trigger] fingerprint@[i]) <= ('9' as u8)
         || ('a' as u8) <= fingerprint@[i] <= ('f' as u8)))
))]
fn temporary_label(label: &[u8], fingerprint: &[u8], uploaded: bool, exact_metadata: bool) -> bool {
    uploaded && exact_metadata && lowercase_hex(fingerprint, 64) && equal_bytes(label, fingerprint)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (local && layout && stored@ == calculated@ && stored@ == label@)
))]
fn split_matches(
    local: bool,
    layout: bool,
    stored: &[u8],
    calculated: &[u8],
    label: &[u8],
) -> bool {
    local && layout && equal_bytes(stored, calculated) && equal_bytes(stored, label)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (same_identity && same_content && no_label)
))]
fn cleared(same_identity: bool, same_content: bool, no_label: bool) -> bool {
    same_identity && same_content && no_label
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (size>0 && size==actual && expected@==digest@)
))]
fn payload_matches(size: u64, actual: u64, expected: &[u8], digest: &[u8]) -> bool {
    size > 0 && size == actual && equal_bytes(expected, digest)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (magic==0x1f8b0808 && end==0 && name@.len()==64 && name@==fingerprint@)
))]
fn unit_header(magic: u32, end: u8, name: &[u8], fingerprint: &[u8]) -> bool {
    magic == 0x1f8b0808 && end == 0 && name.len() == 64 && equal_bytes(name, fingerprint)
}

#[cfg_attr(verus_keep_ghost, verus_spec(seconds => ensures
    120 <= seconds <= 1800,
    seconds == if size / 524288 >= 1680 { 1800 } else { 120 + size / 524288 }
))]
fn cache_get_seconds(size: u64) -> u64 {
    let blocks = size / 524288;
    if blocks >= 1680 { 1800 } else { 120 + blocks }
}

#[cfg_attr(verus_keep_ghost, verus_spec(retry => ensures
    retry == (attempt == 0 && time_left)
))]
fn retry_cache_timeout(attempt: u8, time_left: bool) -> bool {
    attempt == 0 && time_left
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (supported && regular && expected > 0 && actual == expected)
))]
fn archive_allowed(supported: bool, regular: bool, expected: u64, actual: u64) -> bool {
    supported && regular && expected > 0 && actual == expected
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (regular && listed_once)))]
fn inventory_entry(regular: bool, listed_once: bool) -> bool {
    regular && listed_once
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (regular && expected == written)
))]
fn staged_output(regular: bool, expected: u64, written: u64) -> bool {
    regular && expected == written
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (verified && pending == 0)
))]
fn stage_complete(verified: bool, pending: usize) -> bool {
    verified && pending == 0
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (plugin || variants || conditional)
))]
fn backend_required(plugin: bool, variants: bool, conditional: bool) -> bool {
    plugin || variants || conditional
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (complete && matching && valid)
))]
fn backend_checked(complete: bool, matching: bool, valid: bool) -> bool {
    complete && matching && valid
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (trace && (has_extra || conditional || plugin))
))]
fn compare_trace(trace: bool, has_extra: bool, conditional: bool, plugin: bool) -> bool {
    trace && (has_extra || conditional || plugin)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (conflicts == 0)
))]
fn restore_module(conflicts: usize) -> bool {
    conflicts == 0
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (!primary && !root)
))]
fn distinct_overlay(primary: bool, root: bool) -> bool {
    !primary && !root
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (regular && unchanged && bytes == copied)
))]
fn packable(regular: bool, unchanged: bool, bytes: u64, copied: u64) -> bool {
    regular && unchanged && bytes == copied
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (lane < count && assigned && unique)
))]
fn owns_shard(lane: usize, count: usize, assigned: bool, unique: bool) -> bool {
    lane < count && assigned && unique
}

#[cfg_attr(verus_keep_ghost, verus_spec(skip => ensures
    skip == (starter || (!exists && count >= 900))
))]
fn occupied_part(exists: bool, starter: bool, count: usize) -> bool {
    starter || (!exists && count >= 900)
}

enum Unavailable {
    Retry,
    Rebuild,
    Skip,
    Missing,
}

#[cfg_attr(verus_keep_ghost, verus_spec(choice => ensures
    (choice is Retry) == (coherent && conflict),
    (choice is Rebuild) == !coherent,
    (choice is Skip) == (coherent && !conflict && candidate),
    (choice is Missing) == (coherent && !conflict && !candidate)
))]
fn unavailable(coherent: bool, conflict: bool, candidate: bool) -> Unavailable {
    if !coherent {
        Unavailable::Rebuild
    } else if conflict {
        Unavailable::Retry
    } else if candidate {
        Unavailable::Skip
    } else {
        Unavailable::Missing
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (reserve as int + needed as int <= available as int)
))]
fn restore_space(available: u64, reserve: u64, needed: u64) -> bool {
    available >= reserve && available - reserve >= needed
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (!facts && (!report || combined))
))]
fn archive_flags(combined: bool, report: bool, facts: bool) -> bool {
    !facts && (!report || combined)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (owned && unique)
))]
fn archive_owner(owned: bool, unique: bool) -> bool {
    owned && unique
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (version && source && mathlib && layout)
))]
fn paired_publication(version: bool, source: bool, mathlib: bool, layout: bool) -> bool {
    version && source && mathlib && layout
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (matching || (direct && separate))
))]
fn report_selected(matching: bool, direct: bool, separate: bool) -> bool {
    matching || (direct && separate)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (untyped && inputs && matches && !installed)
))]
fn combined_report(untyped: bool, inputs: bool, matches: bool, installed: bool) -> bool {
    untyped && inputs && matches && !installed
}

enum PublishedChoice {
    Exact,
    Seed,
    Skip,
}

#[cfg_attr(verus_keep_ghost, verus_spec(choice => ensures
    (choice is Exact) == (current@ == previous@),
    (choice is Seed) == (current@ != previous@ && requested && compatible && ordinary),
    (choice is Skip) == (current@ != previous@ && !(requested && compatible && ordinary))
))]
fn published_choice(
    current: &[u8],
    previous: &[u8],
    requested: bool,
    compatible: bool,
    ordinary: bool,
) -> PublishedChoice {
    if equal_bytes(current, previous) {
        PublishedChoice::Exact
    } else if requested && compatible && ordinary {
        PublishedChoice::Seed
    } else {
        PublishedChoice::Skip
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (local && !plugin && !conditional && extra == 0 && shared == 0)
))]
fn seed_layout(local: bool, plugin: bool, conditional: bool, extra: usize, shared: usize) -> bool {
    local && !plugin && !conditional && extra == 0 && shared == 0
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (!seed || (!bitcode && !plugin && !extra))
))]
fn seed_payload(seed: bool, bitcode: bool, plugin: bool, extra: bool) -> bool {
    !seed || (!bitcode && !plugin && !extra)
}

enum RestoreChoice {
    Use,
    Skip,
    Reject,
}

#[cfg_attr(verus_keep_ghost,verus_spec(choice => ensures
    (choice is Use) == complete,
    (choice is Skip) == (!complete && coherent && candidate),
    (choice is Reject) == (!complete && !(coherent && candidate))
))]
fn output_choice(complete: bool, coherent: bool, candidate: bool) -> RestoreChoice {
    if complete {
        RestoreChoice::Use
    } else if coherent && candidate {
        RestoreChoice::Skip
    } else {
        RestoreChoice::Reject
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (values && ((multi && count == 3) || (!multi && count == 1)))
))]
fn trace_libraries(multi: bool, count: usize, values: bool) -> bool {
    values && count == if multi { 3 } else { 1 }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == ((!required || present) && (!present || hash))
))]
fn compiler_output(required: bool, present: bool, hash: bool) -> bool {
    (!required || present) && (!present || hash)
}

#[cfg_attr(verus_keep_ghost,verus_spec(choice => ensures
    (choice is Use) == (build && plugin && (extras || (conditional && plain))),
    (choice is Skip) == (!(choice is Use) && coherent && candidate),
    (choice is Reject) == (!(choice is Use) && !(coherent && candidate))
))]
fn restore_choice(
    build: bool,
    plugin: bool,
    extras: bool,
    conditional: bool,
    plain: bool,
    coherent: bool,
    candidate: bool,
) -> RestoreChoice {
    if build && plugin && (extras || (conditional && plain)) {
        RestoreChoice::Use
    } else if coherent && candidate {
        RestoreChoice::Skip
    } else {
        RestoreChoice::Reject
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (primary || (candidate && fallback))
))]
fn requested_owner(primary: bool, candidate: bool, fallback: bool) -> bool {
    primary || (candidate && fallback)
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use crate::module_publication::runtime::check_publisher;
    use crate::publication_policy::{
        Release, addressed_tag, commit_id, release_matches, verified_index,
    };
    use crate::staged_compiler::confirmation;
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::{
        collections::{BTreeMap, BTreeSet},
        env,
        error::Error,
        ffi::OsString,
        fs,
        path::PathBuf,
        process::{Command, ExitCode, ExitStatus, Output, Stdio},
        time::{Duration, Instant},
    };

    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    const REPO: &str = "the-omega-institute/trureturing";
    const FINAL: &str = "index.json";
    const CANDIDATE: &str = "candidate-index.json";
    const LIMIT: u64 = 128 * 1024 * 1024;

    fn checked(out: Output) -> Result<Vec<u8>> {
        if !out.status.success() {
            return Err(format!(
                "publication transport {}: {}",
                out.status,
                String::from_utf8_lossy(&out.stderr)
            )
            .into());
        }
        Ok(out.stdout)
    }

    pub(crate) fn gh() -> Command {
        let mut command = Command::new("gh");
        command
            .env("GH_HOST", "github.com")
            .env("GH_PROMPT_DISABLED", "1");
        command
    }

    pub(crate) fn api(path: &str) -> Command {
        let mut cmd = gh();
        cmd.args([
            "api",
            "--allow-escape-sequences",
            &format!("repos/{REPO}/{path}"),
        ]);
        cmd
    }

    pub(crate) fn optional(path: &str) -> Result<Option<Value>> {
        let out = api(path).output()?;
        if !out.status.success() && String::from_utf8_lossy(&out.stderr).contains("(HTTP 404)") {
            return Ok(None);
        }
        Ok(Some(serde_json::from_slice(&checked(out)?)?))
    }

    fn get(path: &str) -> Result<Value> {
        optional(path)?.ok_or_else(|| format!("missing {path}").into())
    }

    pub(crate) fn field<'a>(row: &'a Value, key: &str) -> Result<&'a str> {
        row[key]
            .as_str()
            .ok_or_else(|| format!("invalid {key}").into())
    }

    fn identifier(row: &Value) -> Result<u64> {
        row["id"]
            .as_u64()
            .filter(|n| *n != 0)
            .ok_or_else(|| "invalid GitHub id".into())
    }

    fn assets(release: &Value) -> Result<BTreeMap<&str, &Value>> {
        let mut output = BTreeMap::new();
        for item in release["assets"]
            .as_array()
            .ok_or("missing release assets")?
        {
            if output.insert(field(item, "name")?, item).is_some() {
                return Err("duplicate release asset".into());
            }
        }
        Ok(output)
    }

    fn sha(data: &[u8]) -> String {
        format!("{:x}", Sha256::digest(data))
    }

    pub(crate) fn read_bytes(asset: &Value) -> Result<Vec<u8>> {
        let size = asset["size"]
            .as_u64()
            .filter(|n| (1..=LIMIT).contains(n))
            .ok_or("invalid index size")?;
        if asset["state"] != "uploaded" {
            return Err("incomplete release asset".into());
        }
        let data = checked(
            api(&format!("releases/assets/{}", identifier(asset)?))
                .args(["-H", "Accept: application/octet-stream"])
                .output()?,
        )?;
        if data.len() as u64 != size || asset["digest"] != format!("sha256:{}", sha(&data)) {
            return Err("Release asset readback differs from metadata".into());
        }
        Ok(data)
    }

    fn regular(release: &Value, tag: &str) -> bool {
        release["tag_name"] == tag && release["draft"] == false && release["prerelease"] == false
    }

    fn shard_owner(tag: &str, report: bool) -> bool {
        let root = if let Some((root, n)) = tag.split_once("-part-") {
            if n.is_empty()
                || !n.bytes().all(|b| b.is_ascii_digit())
                || n.starts_with('0')
                || n == "1"
            {
                return false;
            }
            root
        } else {
            tag
        };
        root.get(13..53)
            .is_some_and(|source| addressed_tag(root.as_bytes(), source.as_bytes(), report))
    }

    fn check_shards(
        index: &Value,
        primary: &Value,
        report: bool,
        audit: bool,
    ) -> Result<BTreeMap<u64, Value>> {
        let mut pending = BTreeMap::new();
        let mut groups: BTreeMap<&str, Vec<&Value>> = BTreeMap::new();
        for row in index["shards"]
            .as_object()
            .ok_or("missing index shards")?
            .values()
        {
            let owner = field(row, "version")?;
            if !shard_owner(owner, report) {
                return Err("invalid module cache release tag".into());
            }
            groups.entry(owner).or_default().push(row);
        }
        let mut statuses = Vec::new();
        for (owner, rows) in groups {
            let other;
            let release = if owner == field(index, "version")? {
                primary
            } else {
                other = get(&format!("releases/tags/{owner}"))?;
                if !regular(&other, owner) {
                    return Err("invalid shard owner".into());
                }
                &other
            };
            let catalog = assets(release)?;
            for row in rows {
                let digest = field(row, "sha256")?;
                let size = row["bytes"].as_u64().ok_or("invalid shard size")?;
                let asset = catalog.get(field(row, "asset")?);
                let status = confirmation(
                    asset.is_some(),
                    asset.is_some_and(|a| a["state"] == "uploaded"),
                    asset.is_some_and(|a| a["size"] == size),
                    lowercase_hex(digest.as_bytes(), 64)
                        && asset.is_some_and(|a| a["digest"] == format!("sha256:{digest}")),
                );
                statuses.push(status);
                if !audit && status == 1 {
                    let asset = asset.unwrap();
                    if temporary_label(
                        label(asset).as_bytes(),
                        field(row, "fingerprint")?.as_bytes(),
                        asset["state"] == "uploaded",
                        status == 1,
                    ) {
                        pending.insert(identifier(asset)?, (*asset).clone());
                    }
                }
            }
            if !audit && owner != field(index, "version")? {
                collect_splits(index, release, &mut pending)?;
            }
        }
        if !all_confirmed(&statuses) {
            return Err("staged module index references an unavailable shard".into());
        }
        if !audit {
            collect_splits(index, primary, &mut pending)?;
        }
        Ok(pending)
    }

    fn label(asset: &Value) -> &str {
        asset["label"].as_str().unwrap_or_default()
    }

    fn collect_splits(
        index: &Value,
        release: &Value,
        pending: &mut BTreeMap<u64, Value>,
    ) -> Result<()> {
        let owner = field(release, "tag_name")?;
        let root = field(index, "version")?;
        let local = owner == root
            || owner
                .strip_prefix(root)
                .is_some_and(|s| s.starts_with("-part-"));
        if !local {
            return Ok(());
        }
        for (name, asset) in assets(release)? {
            let Some(key) = name
                .strip_prefix("split-")
                .and_then(|s| s.strip_suffix(".json"))
            else {
                continue;
            };
            if !temporary_label(
                label(asset).as_bytes(),
                key.as_bytes(),
                asset["state"] == "uploaded",
                asset["size"]
                    .as_u64()
                    .is_some_and(|n| (1..=LIMIT).contains(&n)),
            ) {
                continue;
            }
            let data: Value = serde_json::from_slice(&read_bytes(asset)?)?;
            let Some(layout) = data["layout"].as_object() else {
                continue;
            };
            let matches = !layout.is_empty()
                && layout
                    .iter()
                    .all(|(k, v)| v.is_array() && index["shards"][k]["members"] == *v);
            if !matches {
                continue;
            }
            let mut members = Vec::new();
            for part in layout.values() {
                for name in part.as_array().unwrap() {
                    let name = name.as_str().ok_or("invalid split member")?;
                    members.push((name, field(&index["targets"][name], "key")?));
                }
            }
            members.sort_unstable();
            // A split describes the original group, independent of the report kind.
            let calculated = crate::staged_compiler::runtime::fingerprint(&json!([
                index["schema"],
                index["mathlib"],
                members
            ]))?;
            if split_matches(
                local,
                matches,
                data["fingerprint"].as_str().unwrap_or_default().as_bytes(),
                calculated.as_bytes(),
                key.as_bytes(),
            ) {
                pending.insert(identifier(asset)?, asset.clone());
            }
        }
        Ok(())
    }

    fn clear_labels(pending: BTreeMap<u64, Value>) -> Result<()> {
        for (id, asset) in pending {
            let path = format!("releases/assets/{id}");
            // A different publisher may already have completed or replaced this label.
            let current = get(&path)?;
            let unchanged = |item: &Value| {
                ["id", "name", "size", "digest", "state"]
                    .iter()
                    .all(|key| item[*key] == asset[*key])
            };
            if !unchanged(&current) {
                return Err("release asset changed before label removal".into());
            }
            if current["label"] != asset["label"] {
                continue;
            }
            let updated: Value = serde_json::from_slice(&checked(
                api(&path).args(["-X", "PATCH", "-f", "label="]).output()?,
            )?)?;
            if !cleared(
                identifier(&updated)? == id,
                unchanged(&updated),
                matches!(updated.get("label"), Some(Value::Null)) || updated["label"] == "",
            ) {
                return Err("cleared label response differs from the release asset".into());
            }
        }
        Ok(())
    }

    pub(crate) struct Scratch(pub(crate) PathBuf);
    impl Scratch {
        fn new() -> Result<Self> {
            Self::in_directory(&env::temp_dir())
        }
        fn in_directory(parent: &std::path::Path) -> Result<Self> {
            Self::named(parent, "lean-module-promotion")
        }
        pub(crate) fn named(parent: &std::path::Path, prefix: &str) -> Result<Self> {
            let path = parent.join(format!("{prefix}-{}", std::process::id()));
            Ok(Self::create(&path)?)
        }
        pub(crate) fn create(path: &std::path::Path) -> std::io::Result<Self> {
            use std::os::unix::fs::DirBuilderExt;
            fs::DirBuilder::new().mode(0o700).create(path)?;
            Ok(Self(path.to_owned()))
        }
        fn git(&self, args: &[&str]) -> Result<String> {
            let output = Command::new("git")
                .current_dir(&self.0)
                .env_remove("GIT_DIR")
                .env_remove("GIT_WORK_TREE")
                .args(args)
                .output()?;
            Ok(String::from_utf8(checked(output)?)?)
        }
    }
    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn published_index_accepted(
        release: &Value,
        tag: &str,
        source: &str,
        report: bool,
    ) -> Result<bool> {
        if release["tag_name"] != tag {
            return Err("release name differs from requested tag".into());
        }
        if !regular(release, tag) {
            return Ok(false);
        }
        let catalog = assets(release)?;
        let Some(index) = catalog.get(FINAL).filter(|a| a["state"] == "uploaded") else {
            return Ok(false);
        };
        let hash = field(index, "digest")?;
        if !hash
            .strip_prefix("sha256:")
            .is_some_and(|s| lowercase_hex(s.as_bytes(), 64))
            || !index["size"]
                .as_u64()
                .is_some_and(|n| (1..=LIMIT).contains(&n))
        {
            return Err("invalid module index metadata".into());
        }
        if compiler_label(!report, index["label"] == "verified-compiler-index") {
            return Ok(true);
        }
        if let Some(marker) = catalog
            .get("published.json")
            .filter(|a| a["state"] == "uploaded")
        {
            let record = serde_json::to_vec(&json!({"index_digest":hash,"version":tag}))?;
            if marker["digest"] != format!("sha256:{}", sha(&record)) {
                return Err("module promotion differs from release index".into());
            }
            return Ok(true);
        }
        if report && index["label"] == "verified-report-index" {
            return Ok(true);
        }
        let marker = if report {
            "heads/lean-modules-published-report"
        } else {
            "heads/lean-modules-published"
        };
        let Some(legacy) = optional(&format!("git/ref/{marker}"))? else {
            return Ok(false);
        };
        let commit = field(&legacy["object"], "sha")?;
        if legacy["ref"] != format!("refs/{marker}") || !commit_id(commit.as_bytes()) {
            return Err("invalid published module cache ref".into());
        }
        Ok(commit == source)
    }

    fn published(source: &str, report: bool) -> Result<Option<Value>> {
        let suffix = if report { "-report" } else { "" };
        let tag = format!("lean-modules-{source}{suffix}");
        let Some(release) = optional(&format!("releases/tags/{tag}"))? else {
            return Ok(None);
        };
        Ok(published_index_accepted(&release, &tag, source, report)?.then_some(release))
    }

    fn previous_publication(report: bool) -> Result<Option<(String, Value)>> {
        let work = Scratch::new()?;
        let endpoint = format!("https://github.com/{REPO}.git");
        let refs = work.git(&[
            "-c",
            "protocol.version=2",
            "ls-remote",
            "--tags",
            &endpoint,
            if report {
                "refs/tags/lean-modules-*-report*"
            } else {
                "refs/tags/lean-modules-*"
            },
        ])?;
        let mut tags = BTreeSet::new();
        for line in refs.lines() {
            let Some((target, reference)) = line.split_once('\t') else {
                continue;
            };
            let Some(tag) = reference.strip_prefix("refs/tags/") else {
                continue;
            };
            let plain = tag.strip_suffix("^{}").unwrap_or(tag);
            if let Some(source) = plain
                .get(13..53)
                .filter(|s| addressed_tag(plain.as_bytes(), s.as_bytes(), report))
            {
                if target != source || tag != plain {
                    return Err("module tag differs from its claimed source".into());
                }
                tags.insert(source);
            }
        }
        if tags.is_empty() {
            return Ok(None);
        }
        let branch = get("branches/dev")?;
        let tip = field(&branch["commit"], "sha")?;
        if branch["protected"] != true || !commit_id(tip.as_bytes()) {
            return Err("module discovery requires protected dev".into());
        }
        work.git(&["init", "--bare", "--quiet"])?;
        let mut depth = 128u64;
        while !tags.is_empty() {
            work.git(&[
                "fetch",
                "--quiet",
                "--no-tags",
                "--filter=tree:0",
                &format!("--depth={depth}"),
                &endpoint,
                tip,
            ])?;
            let parents = work.git(&["rev-list", "--first-parent", tip])?;
            for commit in parents.lines() {
                if tags.remove(commit) {
                    if let Some(release) = published(commit, report)? {
                        return Ok(Some((commit.into(), release)));
                    }
                }
            }
            let shallow = work.0.join("shallow");
            if !shallow.exists()
                || !fs::read_to_string(shallow)?
                    .lines()
                    .any(|s| Some(s) == parents.lines().last())
            {
                break;
            }
            depth = depth.checked_mul(2).ok_or("history depth overflow")?;
        }
        Ok(None)
    }

    pub(crate) fn baseline(args: &[OsString]) -> Result<Option<Vec<u8>>> {
        Ok(published_baseline(args)?.map(|(bytes, _)| bytes))
    }

    fn published_baseline(args: &[OsString]) -> Result<Option<(Vec<u8>, Value)>> {
        let (kind, version) = match args {
            [kind] => (kind, None),
            [kind, version] => (kind, Some(version)),
            _ => return Err("expected compiler|report [VERSION]".into()),
        };
        let kind = kind.to_str().ok_or("invalid module kind")?;
        let report = match kind {
            "compiler" => false,
            "report" => true,
            _ => return Err("invalid module kind".into()),
        };
        let selected = match version {
            Some(version) => {
                let tag = version.to_str().ok_or("invalid module version")?;
                let source = tag
                    .get(13..53)
                    .filter(|s| addressed_tag(tag.as_bytes(), s.as_bytes(), report))
                    .ok_or("invalid module version")?;
                published(source, report)?.map(|release| (source.to_owned(), release))
            }
            None => previous_publication(report)?,
        };
        let Some((source, release)) = selected else {
            return Ok(None);
        };
        let tag = field(&release, "tag_name")?;
        check_source(&release, tag, &source)?;
        let catalog = assets(&release)?;
        let bytes = read_bytes(catalog.get(FINAL).ok_or("missing published index")?)?;
        let index: Value = serde_json::from_slice(&bytes)?;
        check_index_identity(&index, tag, &source, kind)?;
        Ok(Some((bytes, release)))
    }

    fn report_companion(compiler: &Value) -> Result<Option<Value>> {
        validate_base(compiler, "compiler")?;
        let tag = format!("{}-report", field(compiler, "version")?);
        let Some(bytes) = baseline(&["report".into(), tag.into()])? else {
            return Ok(None);
        };
        let report: Value = serde_json::from_slice(&bytes)?;
        validate_base(&report, "report")?;
        // Recover the immutable physical layout from the same planner as the writer.
        // The group map is fixed, so no scheduling or capacity decisions are consumed.
        let mut groups = BTreeMap::<&str, Vec<&str>>::new();
        for (name, row) in report["targets"]
            .as_object()
            .ok_or("missing report targets")?
        {
            groups.entry(field(row, "shard")?).or_default().push(name);
        }
        let bound = crate::shard_plan::runtime::bind_report(json!({
            "source":report["source"],"compiler_index":compiler,"kind":"report",
            "targets":report["targets"],"groups":groups,"mathlib":report["mathlib"],
            "mathlib_version":report["mathlib"],"capacity":u64::MAX,"workers":1
        }))?;
        let rows = report["shards"]
            .as_object()
            .ok_or("missing report shards")?;
        let layout = bound["shards"].as_object().ok_or("missing report layout")?;
        let matches = layout.len() == rows.len()
            && layout.iter().all(|(group, expected)| {
                rows.get(group).is_some_and(|row| {
                    ["key", "asset", "artifact_kind", "members", "fingerprint"]
                        .iter()
                        .all(|k| row[*k] == expected[*k])
                })
            });
        if !paired_publication(
            report["compiler_version"] == compiler["version"],
            report["source"] == compiler["source"],
            report["mathlib"] == compiler["mathlib"],
            matches,
        ) {
            return Err("report publication differs from paired compiler release".into());
        }
        Ok(Some(report))
    }

    pub fn read_report_pair(version: &OsString) -> ExitCode {
        let read = || -> Result<Option<Value>> {
            let Some(bytes) = baseline(&["compiler".into(), version.clone()])? else {
                return Ok(None);
            };
            report_companion(&serde_json::from_slice(&bytes)?)
        };
        match read() {
            Ok(Some(report)) => {
                println!("{report}");
                ExitCode::SUCCESS
            }
            Ok(None) => ExitCode::from(2),
            Err(error) => {
                eprintln!("published report companion: {error}");
                ExitCode::FAILURE
            }
        }
    }

    fn seed_environment(index: &Value, release: &Value, environment: &Value) -> Result<bool> {
        let catalog = assets(release)?;
        let legacy = matches!(
            index.get("compiler_imports_verified"),
            None | Some(Value::Null | Value::Bool(false))
        ) || index["compiler_imports_verified"] == 0;
        let Some(asset) = catalog.get("compiler-plan-v2.json").or_else(|| {
            if legacy {
                catalog.get("compiler-plan-v1.json")
            } else {
                None
            }
        }) else {
            return Ok(false);
        };
        let plan: Value = serde_json::from_slice(&read_bytes(asset)?)?;
        let mathlib = field(index, "mathlib")?;
        Ok(["schema", "kind", "source", "version", "mathlib"]
            .iter()
            .all(|k| plan[*k] == index[*k])
            && plan["compiler_dag"]["environment"] == *environment
            && environment[1].as_array().is_some_and(|parts| {
                !parts.is_empty()
                    && parts.iter().all(|p| {
                        p.as_str()
                            .and_then(|s| s.split_once('/'))
                            .is_some_and(|(rev, _)| rev == mathlib)
                    })
            }))
    }

    fn ordinary_seed(module: &Value) -> bool {
        seed_layout(
            matches!(module["package"].as_str(), Some("trureturing" | "reg")),
            module["plugin_input"] != false,
            module["conditional_backends"] != false,
            module["extra_builds"]
                .as_array()
                .map_or(usize::MAX, Vec::len),
            module["shared_builds"]
                .as_array()
                .map_or(usize::MAX, Vec::len),
        )
    }

    fn check_selected(index: &Value, assignments: &BTreeMap<&str, &str>) -> Result<()> {
        use crate::shard_plan::runtime::valid_name;
        let mut found = BTreeSet::new();
        let mut addresses = BTreeSet::new();
        let groups: BTreeSet<_> = assignments.values().copied().collect();
        for (group, row) in index["shards"]
            .as_object()
            .ok_or("missing published shards")?
        {
            let selected = groups.contains(group.as_str());
            if selected {
                let owner = field(row, "version")?;
                let asset = field(row, "asset")?;
                if !valid_name(group)
                    || !valid_name(asset)
                    || !asset.ends_with(".tar.gz")
                    || !shard_owner(owner, false)
                    || !addresses.insert((owner, asset))
                    || !lowercase_hex(field(row, "sha256")?.as_bytes(), 64)
                    || row["bytes"].as_u64().unwrap_or(0) == 0
                {
                    return Err("invalid selected shard metadata".into());
                }
            }
            let mut members = BTreeSet::new();
            for member in row["members"].as_array().into_iter().flatten() {
                if selected && !member.is_string() {
                    return Err("malformed selected compiler member".into());
                }
                let Some(name) = member.as_str() else {
                    continue;
                };
                if selected && (!members.insert(name) || index["targets"][name]["shard"] != *group)
                {
                    return Err("inconsistent selected shard members".into());
                }
                if let Some(expected) = assignments.get(name) {
                    if !archive_owner(*expected == group, found.insert(name)) {
                        return Err("conflicting published compiler member".into());
                    }
                }
            }
        }
        if found.len() != assignments.len() {
            return Err("missing published compiler member".into());
        }
        Ok(())
    }

    fn published_selection(args: &[OsString], install: bool) -> Result<Option<Value>> {
        let (args, judge) = match args {
            [prefix @ .., flag, runtime] if install && flag == "--reports" => {
                (prefix, Some(runtime))
            }
            _ => (args, None),
        };
        let (version, roots, seed) = match args {
            [v, r] => (v, r, false),
            [v, r, flag] if flag == "--lake-seed" => (v, r, true),
            _ => {
                return Err(
                    "usage: select-published-compiler VERSION TARGETS_FILE [--lake-seed]".into(),
                );
            }
        };
        let roots: Vec<_> = fs::read_to_string(roots)?
            .split_whitespace()
            .map(OsString::from)
            .collect();
        if roots.is_empty() {
            return Err("missing requested compiler targets".into());
        }
        select_checkout(Some(version), &roots, seed, install, judge, None)
    }

    #[derive(Clone, Copy)]
    enum ReportReader<'a> {
        Pinned,
        Executable(&'a OsString),
    }

    fn select_checkout(
        version: Option<&OsString>,
        roots: &[OsString],
        seed: bool,
        install: bool,
        judge: Option<&OsString>,
        local: Option<&std::path::Path>,
    ) -> Result<Option<Value>> {
        let mut lookup = vec![OsString::from("compiler")];
        lookup.extend(version.cloned());
        let Some((bytes, release)) = published_baseline(&lookup)? else {
            return Ok(None);
        };
        let index: Value = serde_json::from_slice(&bytes)?;
        validate_base(&index, "compiler")?;
        let source = if install {
            let head = crate::git(
                std::path::Path::new("."),
                &["rev-parse", "--verify", "HEAD"],
                &[],
            )
            .map_err(|_| "cannot resolve compiler checkout")?;
            verify_checkout(&head)?;
            Some(head)
        } else {
            None
        };
        // Reg's pinned inventory reads the Lake dependency checkout, even on a cache hit.
        if local.is_some()
            && std::path::Path::new(".config/mise/conf.d/reg-interface.toml").is_file()
            && !std::path::Path::new(".lake/packages/leanInspectorInterface").try_exists()?
            && !Command::new("lake")
                .args(["-d", "Reg", "env", "true"])
                .stdout(Stdio::null())
                .status()?
                .success()
        {
            return Err("failed to prepare the pinned Reg interface".into());
        }
        let checkout = if install {
            crate::compiler_keys::runtime::restore_targets(roots, local.is_some())?
        } else {
            crate::compiler_keys::runtime::targets(roots)?
        };
        let compatible = seed
            && seed_environment(&index, &release, &checkout["environment"]).unwrap_or_else(|err| {
                eprintln!("Lake seed environment unavailable: {err}");
                false
            });
        let mut selected = BTreeMap::<&str, Vec<&str>>::new();
        let mut assignments = BTreeMap::new();
        let mut exact = Vec::new();
        let mut seeds = Vec::new();
        // The checkout graph is restricted to the roots and their transitive imports.
        for (name, row) in checkout["targets"]
            .as_object()
            .ok_or("missing checkout targets")?
        {
            let Some(previous) = index["targets"].get(name) else {
                continue;
            };
            let key = previous
                .get("compiler_input")
                .unwrap_or(&previous["key"])
                .as_str()
                .filter(|key| lowercase_hex(key.as_bytes(), 64))
                .ok_or("invalid published compiler key")?;
            match published_choice(
                field(row, "key")?.as_bytes(),
                key.as_bytes(),
                seed,
                compatible,
                ordinary_seed(&checkout["modules"][name]),
            ) {
                PublishedChoice::Exact => exact.push(name),
                PublishedChoice::Seed => seeds.push(name),
                PublishedChoice::Skip => continue,
            }
            let group = field(previous, "shard")?;
            selected.entry(group).or_default().push(name);
            assignments.insert(name.as_str(), group);
        }
        check_selected(&index, &assignments)?;
        if let Some(head) = source {
            let live = env::current_dir()?.join(".lake/build");
            let dest = local.unwrap_or(&live);
            let mut result =
                install_published(head.clone(), &index, &checkout, &selected, &seeds, dest)?;
            if local.is_some() {
                result["requested"] = json!(checkout["targets"].as_object().unwrap().len());
                result["reports_requested"] =
                    json!(checkout["reports"].as_object().map_or(0, |r| r.len()));
            }
            let reader = judge
                .map(ReportReader::Executable)
                .or(local.map(|_| ReportReader::Pinned));
            if let Some(runtime) = reader {
                match restore_reports(&head, &index, &checkout, runtime, dest) {
                    Ok(reports) => result["reports"] = json!(reports),
                    Err(e) if local.is_some() => return Err(e),
                    Err(e) => {
                        eprintln!("Module report restore failed: {e}");
                        result["report_error"] = json!(e.to_string());
                    }
                }
                verify_checkout(&head)?;
            }
            return Ok(Some(result));
        }
        Ok(Some(
            json!({"version":index["version"],"selected":selected,"exact":exact,"seeds":seeds}),
        ))
    }

    fn local_fetch(args: &[OsString]) -> Result<Value> {
        use std::os::unix::ffi::OsStrExt;
        let [tag, refresh, roots @ ..] = args else {
            return Err("expected VERSION keep|refresh [MODULE ...]".into());
        };
        if refresh != "keep" && refresh != "refresh" {
            return Err("invalid refresh mode".into());
        }
        let root = env::current_dir()?.canonicalize()?;
        if env::var_os("GITHUB_ACTIONS").is_some_and(|v| v == "true")
            || !root.join(".git").symlink_metadata()?.is_dir()
            || root.join("Meta/tools-release.json").try_exists()?
            || !root.join("Meta/checkpoint-workspace/mise.toml").is_file()
        {
            return Err("expected a local primary checkout with registered tools".into());
        }
        let lake = root.join(".lake");
        let dest = lake.join("build");
        let guards = env::home_dir()
            .ok_or("missing home")?
            .join(".cache/stratalint-lean-cache-guards");
        fs::create_dir_all(&guards)?;
        let lock = fs::File::options()
            .create(true)
            .append(true)
            .open(guards.join(format!("{}.lock", sha(lake.as_os_str().as_bytes()))))?;
        lock.try_lock().map_err(|_| "local build is busy")?;
        for dir in [&lake, &dest] {
            match dir.symlink_metadata() {
                Ok(meta) if meta.is_dir() => (),
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => (),
                _ => return Err("unsafe local compiler build directory".into()),
            }
        }
        let full = roots.is_empty();
        if full
            && refresh == "keep"
            && dest.try_exists()?
            && fs::read_dir(&dest)?.next().transpose()?.is_some()
        {
            return Ok(json!({"status":"skipped","reason":"local build already exists"}));
        }
        fs::create_dir_all(&lake)?;
        let stage = Scratch::named(&lake, "local-fetch")?;
        let output = if full {
            stage.0.join("build")
        } else {
            dest.clone()
        };
        let result = select_checkout(
            (!tag.is_empty()).then_some(tag),
            roots,
            false,
            true,
            None,
            Some(&output),
        )?
        .ok_or("no matching published compiler release")?;
        let restored = result["restored"]
            .as_array()
            .ok_or("invalid compiler receipt")?
            .len();
        if restored == 0 {
            return Err("no matching published compiler targets".into());
        }
        let source = field(&result, "version")?
            .strip_prefix("lean-modules-")
            .ok_or("invalid version")?;
        if full {
            let backup = stage.0.join("previous");
            let previous = dest.try_exists()?;
            if previous {
                fs::rename(&dest, &backup)?;
            }
            if let Err(error) = fs::rename(&output, &dest) {
                if previous && fs::rename(&backup, &dest).is_err() {
                    std::mem::forget(stage);
                    return Err(
                        format!("restore the previous build from {}", backup.display()).into(),
                    );
                }
                return Err(error.into());
            }
        }
        Ok(
            json!({"status":if full {"unpacked"} else {"scoped"},"mode":"partition",
            "producer_commit_sha":source,"source":source,"requested":result["requested"],
            "restored":restored,"compiler_restored":restored,"reports_requested":result["reports_requested"],
            "reports_restored":result["reports"].as_array().map_or(0, Vec::len)}),
        )
    }

    pub fn fetch_local(args: &[OsString]) -> ExitCode {
        let (record, status) = match local_fetch(args) {
            Ok(record) => (record, ExitCode::SUCCESS),
            Err(e) => (
                json!({"status":"miss","reason":e.to_string()}),
                ExitCode::FAILURE,
            ),
        };
        println!("LEAN_CACHE_FETCH {record}");
        status
    }

    pub fn select_published(args: &[OsString], install: bool) -> ExitCode {
        match published_selection(args, install) {
            Ok(Some(selection)) => {
                println!("{selection}");
                ExitCode::SUCCESS
            }
            Ok(None) => ExitCode::from(2),
            Err(e) => {
                eprintln!("published compiler selection: {e}");
                ExitCode::FAILURE
            }
        }
    }

    fn restore_reports(
        head: &str,
        compiler: &Value,
        checkout: &Value,
        runtime: ReportReader<'_>,
        dest: &std::path::Path,
    ) -> Result<BTreeSet<String>> {
        let mut installed = BTreeSet::new();
        if !checkout["reports"].is_object() {
            return Ok(installed);
        }
        if let Some(report) = report_companion(compiler)? {
            install_reports(head, &report, checkout, runtime, &mut installed, dest)?;
        }
        if compiler.get("kind").is_none() {
            install_reports(head, compiler, checkout, runtime, &mut installed, dest)?;
        }
        Ok(installed)
    }

    fn install_reports(
        head: &str,
        report: &Value,
        checkout: &Value,
        runtime: ReportReader<'_>,
        installed: &mut BTreeSet<String>,
        dest: &std::path::Path,
    ) -> Result<()> {
        use std::io::{BufRead, BufReader, Write};
        let mixed = report.get("kind").is_none();
        let Some(expected) = checkout["reports"].as_object() else {
            return Ok(());
        };
        let direct = env::var("STRATALINT_SCOPED_REPORT_DRIVER").map_or(true, |v| v == "direct");
        let mut groups = BTreeMap::<&str, BTreeSet<&str>>::new();
        let mut candidates = BTreeSet::new();
        for (name, current) in expected {
            let Some(row) = report["targets"].get(name) else {
                continue;
            };
            let Some(key) = current["key"].as_str().filter(|s| !s.is_empty()) else {
                continue;
            };
            if mixed
                && !combined_report(
                    mixed,
                    row.get("report_inputs").is_some(),
                    row["key"] == key,
                    installed.contains(name),
                )
            {
                continue;
            }
            let equal = key == field(row, "key")?;
            if report_selected(equal, direct, report["kind"] == "report") {
                groups.entry(field(row, "shard")?).or_default().insert(name);
                if !equal {
                    candidates.insert(name.as_str());
                }
            }
        }
        if groups.is_empty() {
            return Ok(());
        }
        if mixed {
            let assignments = groups
                .iter()
                .flat_map(|(&group, names)| names.iter().map(move |&name| (name, group)))
                .collect();
            check_selected(report, &assignments)?;
        }
        let root = env::current_dir()?;
        let lake = root.join(".lake");
        let mut catalog = Catalogs::default();
        let mut reader = if let ReportReader::Executable(executable) = runtime {
            Command::new(executable)
        } else {
            let profile = root.join("Meta/report-publisher-facts");
            let mut command = Command::new("mise");
            command
                .env("MISE_CEILING_PATHS", root.join("Meta"))
                .env("MISE_TRUSTED_CONFIG_PATHS", &profile)
                .env("MISE_OVERRIDE_CONFIG_FILENAMES", "mise.toml")
                .env("MISE_ACTIVATE_AGGRESSIVE", "1")
                .arg("-C")
                .arg(&profile)
                .args([
                    "exec",
                    "http:trureturing-compiled-judge-runtime",
                    "--",
                    "trureturing-compiled-judge-runtime",
                ]);
            command
        };
        let mut child = reader
            .arg("report-archive-checks")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let outcome = (|| -> Result<()> {
            let mut input = child.stdin.take().ok_or("missing report input")?;
            let mut reader = BufReader::new(child.stdout.take().ok_or("missing report response")?);
            let mut check = |op: &str, args: Value| -> Result<Value> {
                writeln!(input, "{}", json!([op, args]))?;
                input.flush()?;
                let mut line = String::new();
                reader.read_line(&mut line)?;
                let result: Value = serde_json::from_str(&line)?;
                if result.is_null() || result.get("error").is_some() {
                    return Err(format!("report check failed: {op}").into());
                }
                Ok(result)
            };
            for (group, names) in groups {
                let row = &report["shards"][group];
                let size = row["bytes"].as_u64().ok_or("missing report archive size")?;
                let digest = field(row, "sha256")?;
                if !receipt_metadata(true, size, digest.as_bytes())
                    || !fs::symlink_metadata(&lake)?.is_dir()
                {
                    return Err("invalid report download".into());
                }
                let scratch = Scratch::named(&lake, "published-reports")?;
                let archive = scratch.0.join("report");
                let stage = scratch.0.join("verified");
                check_space(&scratch.0, size)?;
                catalog.fetch_shard(row, &archive, !mixed)?;
                if !verified_payload(&archive, size, digest)? {
                    return Err("report archive digest mismatch".into());
                }
                let staged: BTreeSet<_> = names.intersection(&candidates).copied().collect();
                let exact: BTreeSet<_> = names.difference(&candidates).copied().collect();
                let request = json!([
                    archive,
                    size,
                    digest,
                    row["fingerprint"],
                    row["members"],
                    names,
                    stage
                ]);
                let result = if mixed {
                    let plan = ArchivePlan {
                        source: head.to_owned(),
                        rows: json!({(group):row}),
                        dag: Value::Null,
                        owners: Value::Null,
                        fallbacks: Value::Null,
                    };
                    inspect_archive(&plan, group, &archive, None, None, Some((&exact, &stage)))?
                } else if staged.is_empty() {
                    check("report-shard", request)?
                } else {
                    check("report-projection-shard", json!([request, staged]))?
                };
                let files = result["members"]
                    .as_object()
                    .ok_or("missing report files")?;
                if !files.keys().map(String::as_str).eq(exact.iter().copied()) {
                    return Err("report selection differs from request".into());
                }
                if !exact.is_empty() {
                    let traces = check("report-traces", json!([stage, dest, exact, false]))?;
                    let [hashes, local, invalid]: [Value; 3] = serde_json::from_value(traces)?;
                    if !hashes
                        .as_object()
                        .ok_or("missing report hashes")?
                        .keys()
                        .map(String::as_str)
                        .eq(exact.iter().copied())
                    {
                        return Err("incomplete report trace plan".into());
                    }
                    for name in &exact {
                        let module = &checkout["modules"][*name];
                        let zip = stage
                            .join("lean-inspector/modules")
                            .join(format!("{name}.zip"));
                        if check(
                            "report-source",
                            json!([root, zip, name, module["source"], module["report_utility"]]),
                        )? != true
                        {
                            return Err("report source differs from checkout".into());
                        }
                    }
                    let bad = check(
                        "report-hash-stream",
                        json!([root, stage, dest, hashes, local, invalid]),
                    )?;
                    if !bad.is_array() {
                        return Err("invalid report trace findings".into());
                    }
                    verify_checkout(head)?;
                    let restored: Vec<String> = serde_json::from_value(check(
                        "report-install",
                        json!([dest, stage, files, bad]),
                    )?)?;
                    for name in restored {
                        if !exact.contains(name.as_str()) || !installed.insert(name) {
                            return Err("unexpected installed report".into());
                        }
                    }
                }
                let proofs = result["proofs"]
                    .as_object()
                    .ok_or("missing report proofs")?;
                if !staged.is_empty() || !proofs.is_empty() {
                    verify_checkout(head)?;
                    if check("report-projections", json!([stage, dest, staged, proofs]))? != true {
                        return Err("cannot stage report evidence".into());
                    }
                }
            }
            Ok(())
        })();
        let status = child.wait()?;
        outcome?;
        if !status.success() {
            return Err("report checks exited unsuccessfully".into());
        }
        Ok(())
    }

    fn install_published(
        source: String,
        index: &Value,
        checkout: &Value,
        selected: &BTreeMap<&str, Vec<&str>>,
        seeds: &[&String],
        dest: &std::path::Path,
    ) -> Result<Value> {
        let mut restored = BTreeSet::new();
        let mut seeded = BTreeSet::new();
        let mut conflicts = BTreeSet::new();
        let lake = env::current_dir()?.join(".lake");
        if !lake.try_exists()? {
            fs::create_dir(&lake)?;
        }
        if !fs::symlink_metadata(&lake)?.is_dir() {
            return Err("unsafe Lake directory".into());
        }
        let build = dest.as_os_str().to_owned();
        let mut targets = json!({});
        let mut owners = json!({});
        let mut rows = json!({});
        for (group, names) in selected {
            rows[*group] = index["shards"][*group].clone();
            for name in names {
                targets[*name] = checkout["targets"][*name].clone();
                owners[*name] = json!(group);
            }
        }
        let dag = crate::compiler_workers::runtime::capture(json!({
            "schedule":{"units":{},"coherent":true},
            "plan":{"kind":"compiler","targets":targets},
            "modules":checkout["modules"]
        }))?;
        let plan = ArchivePlan {
            source,
            dag,
            owners,
            rows,
            fallbacks: json!({}),
        };
        let seeds: BTreeSet<_> = seeds.iter().map(|n| n.as_str()).collect();
        for (group, names) in selected {
            let row = &plan.rows[*group];
            let scratch = Scratch::named(&lake, "published-compiler")?;
            check_space(
                &scratch.0,
                row["bytes"].as_u64().ok_or("missing published size")?,
            )?;
            let (_, archive) =
                worker_archive(row, &scratch)?.ok_or("missing published compiler archive")?;
            let request = RestoreRequest {
                members: names.iter().map(|n| n.to_string()).collect(),
                lake_seeds: names
                    .iter()
                    .copied()
                    .filter(|n| seeds.contains(n))
                    .map(str::to_owned)
                    .collect(),
                candidates: false,
                verify_outputs: true,
            };
            let result = read_archive(&plan, group, &archive, Some(request), Some((&build, true)))?;
            conflicts.extend(serde_json::from_value::<Vec<String>>(
                result["conflicts"].clone(),
            )?);
            for name in result["restored"]
                .as_object()
                .ok_or("missing installed compiler members")?
                .keys()
            {
                if seeds.contains(name.as_str()) {
                    seeded.insert(name.clone());
                } else {
                    restored.insert(name.clone());
                }
            }
        }
        verify_checkout(&plan.source)?;
        Ok(
            json!({"version":index["version"],"restored":restored,"seeded":seeded,"conflicts":conflicts}),
        )
    }

    fn check_index_identity(index: &Value, tag: &str, source: &str, kind: &str) -> Result<()> {
        if !baseline_identity(
            index["schema"] == "lean-module-shards-v1",
            index["version"] == tag,
            index["source"] == source,
            index.get("kind").map_or(kind == "compiler", |v| v == kind),
        ) {
            return Err("published index identity differs from version".into());
        }
        Ok(())
    }

    pub(crate) fn validate_base(base: &Value, kind: &str) -> Result<()> {
        if !base.is_null() {
            let source = field(base, "source")?;
            let tag = field(base, "version")?;
            if !addressed_tag(tag.as_bytes(), source.as_bytes(), kind == "report")
                || !base["targets"].is_object()
                || !base["shards"].is_object()
            {
                return Err("invalid publication base".into());
            }
            check_index_identity(base, tag, source, kind)?;
        }
        Ok(())
    }

    fn original_index(tag: &str, kind: &str) -> Result<Value> {
        let source = tag
            .get(13..53)
            .filter(|s| addressed_tag(tag.as_bytes(), s.as_bytes(), kind == "report"))
            .ok_or("invalid original publication version")?;
        let release = get(&format!("releases/tags/{tag}"))?;
        check_source(&release, tag, source)?;
        let catalog = assets(&release)?;
        let asset = catalog
            .get(FINAL)
            .ok_or("missing original module publication base")?;
        let index = serde_json::from_slice(&read_bytes(asset)?)?;
        check_index_identity(&index, tag, source, kind)?;
        validate_base(&index, kind)?;
        Ok(index)
    }

    pub(crate) fn validate_layout(layout: &Value, req: &Value, tag: &str) -> Result<()> {
        use crate::shard_plan::runtime::valid_name;
        use crate::staged_compiler::runtime::fingerprint;
        let targets = req["targets"].as_object().ok_or("missing targets")?;
        let mut positions = BTreeMap::new();
        let mut inputs = Vec::new();
        for (i, (name, row)) in targets.iter().enumerate() {
            positions.insert(name.as_str(), i);
            inputs.push(json!([name, field(row, "key")?]));
        }
        let expected = fingerprint(&json!([
            ["lean-module-shards-v1", req["kind"]],
            req["mathlib"],
            inputs
        ]))?;
        if !layout_matches(
            layout["kind"] == req["kind"],
            layout["version"] == tag,
            field(layout, "mathlib_version")? == field(req, "mathlib_version")?,
            layout["capacity"].as_u64().unwrap_or(0),
            expected.as_bytes(),
            field(layout, "fingerprint")?.as_bytes(),
        ) || !layout["partials"].is_object()
        {
            return Err("module publication layout differs from checkout".into());
        }
        let mut covered = Vec::new();
        for (name, members) in layout["groups"].as_object().ok_or("missing groups")? {
            let group = members.as_array().ok_or("invalid group members")?;
            if !valid_name(name) || group.is_empty() {
                return Err("invalid publication group".into());
            }
            for member in group {
                let key = member.as_str().ok_or("invalid group member")?;
                covered.push(*positions.get(key).ok_or("unknown group member")?);
            }
        }
        covered.sort_unstable();
        if !exact_membership(&covered, targets.len()) {
            return Err("incomplete or overlapping publication groups".into());
        }
        Ok(())
    }

    pub(crate) fn publication_inputs(mut req: Value) -> Result<Value> {
        let mut base = req
            .as_object_mut()
            .ok_or("invalid request")?
            .remove("base")
            .unwrap_or_default();
        let kind = field(&req, "kind")?;
        let suffix = match kind {
            "compiler" => "",
            "report" => "-report",
            _ => return Err("invalid module kind".into()),
        };
        let source = field(&req, "source")?;
        if !commit_id(source.as_bytes()) || !req["capacity"].as_u64().is_some_and(|n| n > 0) {
            return Err("invalid publication inputs".into());
        }
        let targets = req["targets"].as_object().ok_or("missing targets")?;
        field(&req, "mathlib")?;
        field(&req, "mathlib_version")?;
        validate_base(&base, kind)?;
        let tag = format!("lean-modules-{source}{suffix}");
        let same = base["version"] == tag;
        let complete = |index: &Value| {
            index["source"] == source
                && index["targets"]
                    .as_object()
                    .is_some_and(|old| old.keys().eq(targets.keys()))
        };
        let mixed = |index: &Value| {
            kind == "compiler" && index["source"] == source && index.get("kind").is_none()
        };
        let release = if same && (complete(&base) || mixed(&base)) {
            None
        } else {
            optional(&format!("releases/tags/{tag}"))?
        };
        let catalog = if let Some(release) = &release {
            check_source(release, &tag, source)?;
            assets(release)?
        } else {
            BTreeMap::new()
        };
        let uploaded = |name: &str| catalog.get(name).is_some_and(|a| a["state"] == "uploaded");
        let selected = match choose_index(same, uploaded(CANDIDATE), uploaded(FINAL)) {
            IndexChoice::Base => None,
            IndexChoice::Candidate => Some(CANDIDATE),
            IndexChoice::Final => Some(FINAL),
        };
        let mut digest = None;
        if let Some(name) = selected {
            let bytes = read_bytes(catalog[name])?;
            base = serde_json::from_slice(&bytes)?;
            check_index_identity(&base, &tag, source, kind)?;
            validate_base(&base, kind)?;
            digest = Some(sha(&bytes));
        }
        let finished = complete(&base);
        let historical = mixed(&base);
        let mut layout = Value::Null;
        if historical {
            for (name, row) in base["targets"]
                .as_object()
                .ok_or("missing historical targets")?
            {
                let input = row.get("compiler_input").unwrap_or(&row["key"]);
                if input.as_str().is_none() || input != &req["targets"][name]["key"] {
                    return Err(
                        "historical module publication differs from current compiler inputs".into(),
                    );
                }
            }
        } else if let Some(asset) = catalog.get("publication-layout.json").filter(|_| !finished) {
            if !missing_plan(
                true,
                asset["state"] == "starter",
                asset["size"].as_u64().ok_or("invalid layout size")?,
            ) {
                layout = serde_json::from_slice(&read_bytes(asset)?)?;
                validate_layout(&layout, &req, &tag)?;
                let original = layout.get("base_version").ok_or("missing layout base")?;
                if original != &base["version"] {
                    base = if original.is_null() {
                        Value::Null
                    } else {
                        original_index(original.as_str().ok_or("invalid layout base")?, kind)?
                    };
                }
            }
        }
        let settings = if layout.is_null() { &req } else { &layout };
        let value = json!({"base":base,"layout":layout,"finished":finished,"historical_index":historical,
            "capacity":settings["capacity"],"legacy":settings["legacy"]});
        if let (Some(digest), Some(path)) = (
            digest,
            env::var_os("GITHUB_OUTPUT").filter(|p| !p.is_empty()),
        ) {
            use std::io::Write;
            let mut file = fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(path)?;
            writeln!(file, "candidate_sha256={digest}")?;
        }
        Ok(value)
    }

    pub fn recover_layout(request: &std::ffi::OsStr) -> ExitCode {
        match fs::read(request)
            .map_err(Into::into)
            .and_then(|data| publication_inputs(serde_json::from_slice(&data)?))
        {
            Ok(value) => {
                println!("{value}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("publication layout: {e}");
                ExitCode::FAILURE
            }
        }
    }

    pub fn read_baseline(args: &[OsString]) -> ExitCode {
        use std::io::Write;
        match baseline(args) {
            Ok(Some(data)) => match std::io::stdout().lock().write_all(&data) {
                Ok(()) => ExitCode::SUCCESS,
                Err(e) => {
                    eprintln!("published index output: {e}");
                    ExitCode::FAILURE
                }
            },
            Ok(None) => ExitCode::from(2),
            Err(e) => {
                eprintln!("published index: {e}");
                ExitCode::FAILURE
            }
        }
    }

    fn report_history(index: &Value, source: &str) -> Result<()> {
        let matches = index["compiler_version"] == format!("lean-modules-{source}");
        if !history(true, matches, false, false, false) {
            return Err("report index differs from its compiler source".into());
        }
        let Some((current, _)) = previous_publication(true)?.filter(|(c, _)| c != source) else {
            return Ok(());
        };
        let comparison = get(&format!("compare/{current}...{source}?per_page=1"))?;
        let base = field(&comparison["merge_base_commit"], "sha")?;
        if !history(true, matches, true, base == current, base == source) {
            return Err("divergent report publication".into());
        }
        Ok(())
    }

    fn matches(asset: &Value, data: &[u8], digest: &str) -> bool {
        same_asset(asset, FINAL, data, digest)
    }

    fn same_asset(asset: &Value, name: &str, data: &[u8], digest: &str) -> bool {
        asset["name"] == name
            && asset["state"] == "uploaded"
            && asset["size"] == data.len()
            && asset["digest"] == digest
    }

    fn upload(tag: &str, name: &str, data: &[u8]) -> Result<Value> {
        let dir = Scratch::new()?;
        let file = dir.0.join(name);
        fs::write(&file, data)?;
        let out = gh()
            .args(["release", "upload", tag, "-R", REPO])
            .arg(file)
            .output()?;
        // Another finalizer can win the same write. Always check the stored bytes.
        let refreshed = get(&format!("releases/tags/{tag}"))?;
        if !regular(&refreshed, tag) {
            return Err("module release changed during upload".into());
        }
        if let Some(item) = assets(&refreshed)?.get(name) {
            return Ok((*item).clone());
        }
        checked(out)?;
        Err("missing uploaded index".into())
    }

    fn store_index(
        release: &Value,
        tag: &str,
        name: &str,
        data: &[u8],
        digest: &str,
    ) -> Result<Value> {
        let mut stored = assets(release)?.get(name).map(|asset| (*asset).clone());
        let mut recovered = false;
        let mut uploaded = false;
        loop {
            let item = stored.as_ref().unwrap_or(&Value::Null);
            match transfer(
                stored.is_some(),
                item["name"] == name,
                item["state"] == "starter",
                item["size"] == 0,
                recovered,
                item["state"] == "uploaded",
                same_asset(item, name, data, digest),
            ) {
                Transfer::Upload if !uploaded => {
                    stored = Some(upload(tag, name, data)?);
                    uploaded = true;
                }
                Transfer::Recover => {
                    checked(
                        api(&format!("releases/assets/{}", identifier(item)?))
                            .args(["-X", "DELETE"])
                            .output()?,
                    )?;
                    recovered = true;
                    uploaded = false;
                    stored = None;
                }
                Transfer::ReadBack => return Ok(stored.unwrap()),
                _ => return Err(format!("immutable Release asset conflicts: {name}").into()),
            }
        }
    }

    fn finalize(release: &Value, tag: &str, report: bool, data: &[u8], digest: &str) -> Result<()> {
        let mut final_asset = store_index(release, tag, FINAL, data, digest)?;
        let readback = read_bytes(&final_asset)?;
        if !equal_bytes(&readback, data) {
            return Err("final index differs from verified input".into());
        }
        let id = identifier(&final_asset)?;
        let label = if report {
            "verified-report-index"
        } else {
            "verified-compiler-index"
        };
        if final_asset["label"] != label {
            final_asset = serde_json::from_slice(&checked(
                api(&format!("releases/assets/{id}"))
                    .args(["-X", "PATCH", "-f", &format!("label={label}")])
                    .output()?,
            )?)?;
        }
        if !accepted(
            &readback,
            data,
            identifier(&final_asset)? == id && matches(&final_asset, data, digest),
            verified_index(
                field(&final_asset, "name")?.as_bytes(),
                field(&final_asset, "label")?.as_bytes(),
                report,
            ),
        ) {
            return Err("acceptance label update did not persist".into());
        }
        Ok(())
    }

    fn create_release(tag: &str, source: &str, report: bool) -> Result<Value> {
        let (title, purpose) = if report {
            (
                "Lean module report",
                "Tools use this report to read verification results by module.",
            )
        } else {
            (
                "Lean compilation cache",
                "CI uses this cache to restore compiled Lean modules.",
            )
        };
        let title = format!("{title} · {}", &source[..8]);
        let body = format!(
            "{purpose} Available after index verification. [Download the latest Truth snapshot and DAG](https://github.com/{REPO}/releases/latest)"
        );
        let response = api("releases")
            .args([
                "-X",
                "POST",
                "-f",
                &format!("tag_name={tag}"),
                "-f",
                &format!("target_commitish={source}"),
                "-f",
                &format!("name={title}"),
                "-f",
                &format!("body={body}"),
                "-f",
                "make_latest=false",
            ])
            .output()?;
        if !response.status.success() {
            // A concurrent planner may have created the same addressed release.
            if let Some(found) = optional(&format!("releases/tags/{tag}"))? {
                return Ok(found);
            }
        }
        Ok(serde_json::from_slice(&checked(response)?)?)
    }

    fn cache_candidate(tag: &str, digest: &str, data: &[u8]) -> Result<()> {
        if env::var("LEAN_MODULE_ACTIONS_CACHE").as_deref() != Ok("1") {
            return Ok(());
        }
        let dir = Scratch::new()?;
        let file = dir.0.join(FINAL);
        fs::write(&file, data)?;
        let key = format!(
            "lean-module-index-{}",
            tag.strip_prefix("lean-modules-")
                .ok_or("invalid module tag")?
        );
        cache_module(&key, digest, &file);
        Ok(())
    }

    fn cache_module(key: &str, digest: &str, file: &std::path::Path) {
        if env::var("LEAN_MODULE_ACTIONS_CACHE").as_deref() != Ok("1") {
            return;
        }
        let saved = Command::new("node")
            .args([
                ".github/actions/lean-cache-shards/run.mjs",
                "module-put",
                key,
                digest,
            ])
            .arg(file)
            .stdout(std::process::Stdio::null())
            .status();
        if !saved.is_ok_and(|s| s.success()) {
            eprintln!("Actions cache put unavailable for {key}");
        }
    }

    fn candidate_tags(plan: &Value, report: bool) -> Result<Vec<String>> {
        let mut tags = all_candidate_tags(plan, report)?;
        // Parts from 10,000,000 onward are compiler unit catalogs.
        tags.retain(|s| {
            s.split_once("-part-")
                .is_none_or(|(_, part)| part.len() < 8)
        });
        Ok(tags)
    }

    fn all_candidate_tags(plan: &Value, report: bool) -> Result<Vec<String>> {
        let tag = field(plan, "version")?;
        let mut tags = vec![tag.to_owned()];
        let mut seen = BTreeSet::from([tag.to_owned()]);
        if plan["source_only"] != true {
            const QUERY: &str = "query($cursor:String){repository(owner:\"the-omega-institute\",name:\"trureturing\"){refs(refPrefix:\"refs/tags/\",query:\"lean-modules-\",first:100,after:$cursor,orderBy:{field:TAG_COMMIT_DATE,direction:DESC}){nodes{name} pageInfo{endCursor hasNextPage}}}}";
            let mut cursor = None;
            let mut cursors = BTreeSet::new();
            'pages: loop {
                let mut cmd = gh();
                cmd.args(["api", "graphql", "-f", &format!("query={QUERY}")]);
                if let Some(value) = cursor {
                    cmd.args(["-f", &format!("cursor={value}")]);
                }
                let page: Value = serde_json::from_slice(&checked(cmd.output()?)?)?;
                let refs = &page["data"]["repository"]["refs"];
                for item in refs["nodes"].as_array().ok_or("invalid release tag page")? {
                    let name = field(item, "name")?;
                    if plan["base_version"] == name {
                        break 'pages;
                    }
                    if shard_owner(name, report) && seen.insert(name.to_owned()) {
                        tags.push(name.to_owned());
                    }
                }
                let info = &refs["pageInfo"];
                if !info["hasNextPage"]
                    .as_bool()
                    .ok_or("invalid release tag pagination")?
                {
                    break;
                }
                let value = field(info, "endCursor")?.to_owned();
                if value.is_empty() || !cursors.insert(value.clone()) {
                    return Err("invalid release tag cursor".into());
                }
                cursor = Some(value);
            }
        }
        // Sibling jobs may have published overflow parts since the tag scan.
        let prefix = format!("{tag}-part-");
        let extra = get(&format!("git/matching-refs/tags/{prefix}"))?;
        for item in extra.as_array().ok_or("invalid overflow tags")? {
            let name = field(item, "ref")?
                .strip_prefix("refs/tags/")
                .ok_or("invalid tag ref")?;
            if name.starts_with(&prefix)
                && shard_owner(name, report)
                && seen.insert(name.to_owned())
            {
                tags.push(name.to_owned());
            }
        }
        Ok(tags)
    }

    pub(crate) fn compiler_assets(
        plan: &Value,
        mut visit: impl FnMut(&str, &str, &Value) -> Result<()>,
    ) -> Result<()> {
        let version = field(plan, "version")?;
        if plan["kind"] != "compiler" || !shard_owner(version, false) || version.contains("-part-")
        {
            return Err("invalid compiler recovery version".into());
        }
        let query =
            json!({"version":version,"base_version":plan["base_version"],"source_only":false});
        for tag in all_candidate_tags(&query, false)? {
            let Some(release) = optional(&format!("releases/tags/{tag}"))? else {
                continue;
            };
            if release["tag_name"] != tag || release["draft"] != false {
                return Err("unexpected compiler release".into());
            }
            // Preserve release order for competing catalogs with matching inputs.
            let mut seen = BTreeSet::new();
            for asset in release["assets"]
                .as_array()
                .ok_or("missing release assets")?
            {
                let name = field(asset, "name")?;
                if !seen.insert(name) {
                    return Err("duplicate release asset".into());
                }
                if asset["state"] == "uploaded" {
                    visit(&tag, name, asset)?;
                }
            }
        }
        Ok(())
    }

    fn checkpoint_header(asset: &Value, fp: &str) -> Result<bool> {
        if !label(asset).is_empty() {
            return Ok(label(asset) == fp);
        }
        if asset["size"].as_u64().unwrap_or(0) < 75 {
            return Ok(false);
        }
        let bytes = checked(
            api(&format!("releases/assets/{}", identifier(asset)?))
                .args([
                    "-H",
                    "Accept: application/octet-stream",
                    "-H",
                    "Range: bytes=0-74",
                ])
                .output()?,
        )?;
        Ok(bytes.len() == 75
            && unit_header(
                u32::from_be_bytes(bytes[..4].try_into()?),
                bytes[74],
                &bytes[10..74],
                fp.as_bytes(),
            ))
    }

    fn recover_bytes(args: &[OsString]) -> Result<Vec<u8>> {
        let [path] = args else {
            return Err("usage: recover-module-receipts PLAN".into());
        };
        let plan: Value = serde_json::from_slice(&fs::read(path)?)?;
        Ok(serde_json::to_vec(&recover_rows(&plan)?)?)
    }

    #[derive(Default)]
    pub(crate) struct Catalogs(BTreeMap<String, Option<BTreeMap<String, Value>>>);

    impl Catalogs {
        fn lookup(&mut self, owner: &str) -> Result<Option<&BTreeMap<String, Value>>> {
            if !self.0.contains_key(owner) {
                let catalog = if let Some(release) = optional(&format!("releases/tags/{owner}"))? {
                    if !regular(&release, owner) {
                        return Err("invalid receipt owner release".into());
                    }
                    Some(
                        assets(&release)?
                            .into_iter()
                            .map(|(k, v)| (k.to_owned(), v.clone()))
                            .collect(),
                    )
                } else {
                    None
                };
                self.0.insert(owner.to_owned(), catalog);
            }
            Ok(self.0[owner].as_ref())
        }

        pub(crate) fn fetch_compiler(
            &mut self,
            row: &Value,
            destination: &std::path::Path,
        ) -> Result<()> {
            self.fetch_shard(row, destination, false)
        }

        fn fetch_shard(
            &mut self,
            row: &Value,
            destination: &std::path::Path,
            report: bool,
        ) -> Result<()> {
            let owner = field(row, "version")?;
            if !shard_owner(owner, report) {
                return Err("invalid publication owner".into());
            }
            let catalog = self.lookup(owner)?.ok_or("missing compiler release")?;
            let asset = catalog
                .get(field(row, "asset")?)
                .ok_or("missing compiler asset")?;
            let size = row["bytes"]
                .as_u64()
                .filter(|s| *s > 0)
                .ok_or("invalid compiler size")?;
            if asset["state"] != "uploaded"
                || asset["size"] != size
                || asset["digest"] != format!("sha256:{}", field(row, "sha256")?)
            {
                return Err("versioned compiler metadata differs from index".into());
            }
            let file = fs::File::create_new(destination)?;
            let out = api(&format!("releases/assets/{}", identifier(asset)?))
                .args(["-H", "Accept: application/octet-stream"])
                .stdout(file)
                .output()?;
            checked(out)?;
            if fs::metadata(destination)?.len() != size {
                return Err("compiler asset length differs".into());
            }
            Ok(())
        }

        pub(crate) fn confirm(
            &mut self,
            rows: &BTreeMap<String, Value>,
            report: bool,
        ) -> Result<BTreeMap<String, Value>> {
            let mut by_owner: BTreeMap<&str, Vec<(&String, &Value)>> = BTreeMap::new();
            for (name, row) in rows {
                let owner = field(row, "version")?;
                if !shard_owner(owner, report) {
                    return Err("invalid receipt owner".into());
                }
                by_owner.entry(owner).or_default().push((name, row));
            }
            let mut confirmed = BTreeMap::new();
            for (owner, entries) in by_owner {
                let Some(catalog) = self.lookup(owner)? else {
                    continue;
                };
                for (name, row) in entries {
                    let asset = catalog.get(field(row, "asset")?);
                    let digest = field(row, "sha256")?;
                    if confirmation(
                        asset.is_some(),
                        asset.is_some_and(|a| a["state"] == "uploaded"),
                        asset.is_some_and(|a| a["size"] == row["bytes"]),
                        lowercase_hex(digest.as_bytes(), 64)
                            && asset.is_some_and(|a| a["digest"] == format!("sha256:{digest}")),
                    ) == 1
                    {
                        confirmed.insert(name.clone(), row.clone());
                    }
                }
            }
            Ok(confirmed)
        }
    }

    pub(crate) fn confirmed_rows(
        rows: &BTreeMap<String, Value>,
        report: bool,
    ) -> Result<BTreeMap<String, Value>> {
        Catalogs::default().confirm(rows, report)
    }

    pub(crate) fn recover_rows(plan: &Value) -> Result<Value> {
        let report = match field(plan, "kind")? {
            "compiler" => false,
            "report" => true,
            _ => return Err("invalid publication kind".into()),
        };
        let tag = field(&plan, "version")?;
        let source = field(&plan, "source")?;
        if plan["schema"] != "lean-module-shards-v1"
            || !addressed_tag(tag.as_bytes(), source.as_bytes(), report)
        {
            return Err("invalid publication plan".into());
        }
        let mut expected = BTreeMap::new();
        let mathlib = field(&plan, "mathlib")?;
        for (name, row) in plan["shards"].as_object().ok_or("missing planned shards")? {
            let fp = field(row, "fingerprint")?;
            if !lowercase_hex(fp.as_bytes(), 64) {
                return Err("invalid planned fingerprint".into());
            }
            expected.insert(field(row, "asset")?.to_owned(), (name, row.clone()));
            if !report && row.get("assembly").is_none() {
                let key = format!("{mathlib}-{name}");
                let legacy = format!("{key}.tar.gz");
                let mut alternative = row.clone();
                alternative["asset"] = json!(legacy);
                alternative["key"] = json!(key);
                expected.entry(legacy).or_insert((name, alternative));
            }
        }
        let mut receipts: BTreeMap<&str, Value> = BTreeMap::new();
        let mut owned: BTreeMap<&str, Value> = BTreeMap::new();
        let mut different = BTreeSet::new();
        let mut disputed = BTreeSet::new();
        let prefix = format!("{tag}-part-");
        for owner in candidate_tags(&plan, report)? {
            let Some(release) = optional(&format!("releases/tags/{owner}"))? else {
                continue;
            };
            if release["tag_name"] != owner || release["draft"] != false {
                return Err("unexpected module release".into());
            }
            for (asset_name, asset) in assets(&release)? {
                let Some((name, row)) = expected.get(asset_name) else {
                    continue;
                };
                let name = name.as_str();
                let raw = asset["digest"].as_str().unwrap_or_default();
                let digest = raw.strip_prefix("sha256:").unwrap_or(raw);
                if !receipt_metadata(
                    asset["state"] == "uploaded",
                    asset["size"].as_u64().unwrap_or(0),
                    digest.as_bytes(),
                ) || !checkpoint_header(asset, field(row, "fingerprint")?)?
                {
                    continue;
                }
                let mut candidate = row.clone();
                candidate["version"] = json!(owner);
                candidate["bytes"] = asset["size"].clone();
                candidate["sha256"] = json!(digest);
                if report
                    && (owner == tag || owner.starts_with(&prefix))
                    && owned.entry(name).or_insert_with(|| candidate.clone())["sha256"] != digest
                {
                    disputed.insert(name);
                }
                if receipts.entry(name).or_insert(candidate)["sha256"] != digest {
                    different.insert(name);
                }
            }
        }
        let mut checked_tags = BTreeSet::new();
        for (name, row) in &mut receipts {
            match resolve_receipt(
                report,
                different.contains(name),
                owned.contains_key(name),
                disputed.contains(name),
            ) {
                Resolution::Keep => (),
                Resolution::Reject => {
                    return Err(format!("conflicting partials for module shard: {name}").into());
                }
                Resolution::CheckOwner => {
                    let candidate = owned.remove(name).ok_or("missing owned receipt")?;
                    let owner = field(&candidate, "version")?;
                    if checked_tags.insert(owner.to_owned()) {
                        let object = &get(&format!("git/ref/tags/{owner}"))?["object"];
                        if !receipt_source(
                            object["type"] == "commit",
                            field(object, "sha")?.as_bytes(),
                            source.as_bytes(),
                        ) {
                            return Err("module tag differs from its claimed source".into());
                        }
                    }
                    *row = candidate;
                }
            }
        }
        Ok(serde_json::to_value(receipts)?)
    }

    pub fn recover(args: &[OsString]) -> ExitCode {
        use std::io::Write;
        match recover_bytes(args).and_then(|data| Ok(std::io::stdout().lock().write_all(&data)?)) {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => {
                eprintln!("{e}");
                ExitCode::FAILURE
            }
        }
    }

    pub(crate) fn load_splits(plan: &Value) -> Result<BTreeMap<String, Value>> {
        use crate::staged_compiler::runtime::fingerprint;
        let mut expected = BTreeMap::new();
        for (name, row) in plan["shards"].as_object().ok_or("missing shards")? {
            let fp = field(row, "fingerprint")?;
            let mut key = json!([name, fp]);
            if let Some(assembly) = row.get("assembly") {
                key.as_array_mut().unwrap().push(assembly.clone());
            } else {
                expected.insert(format!("split-{fp}.json"), (name, false));
            }
            expected.insert(format!("split-{}.json", fingerprint(&key)?), (name, true));
        }
        let mut splits = BTreeMap::new();
        for tag in candidate_tags(plan, false)? {
            let Some(release) = optional(&format!("releases/tags/{tag}"))? else {
                continue;
            };
            if release["tag_name"] != tag || release["draft"] != false {
                return Err("invalid split release".into());
            }
            let catalog = assets(&release)?;
            let mut files: Vec<_> = catalog
                .iter()
                .filter_map(|(k, v)| {
                    expected
                        .get(*k)
                        .map(|(name, qualified)| (*name, *qualified, *v))
                })
                .collect();
            files.sort_by_key(|(_, qualified, _)| !*qualified);
            for (name, qualified, asset) in files {
                if splits.contains_key(name)
                    || asset["state"] != "uploaded"
                    || !asset["size"]
                        .as_u64()
                        .is_some_and(|s| (1..=LIMIT).contains(&s))
                {
                    continue;
                }
                let data: Value = serde_json::from_slice(&read_bytes(asset)?)?;
                let row = &plan["shards"][name];
                let owner = field(&data, "group")?;
                let mut members = Vec::new();
                for list in data["layout"].as_object().ok_or("invalid layout")?.values() {
                    for member in list.as_array().ok_or("invalid children")? {
                        members.push(member.as_str().ok_or("invalid member")?);
                    }
                }
                members.sort_unstable();
                let prefix = format!("{owner}.");
                let equal = !members.is_empty()
                    && members.windows(2).all(|v| v[0] != v[1])
                    && row["members"] == json!(members);
                match split_choice(
                    equal,
                    data["fingerprint"] == row["fingerprint"]
                        && data["assembly"] == row["assembly"],
                    owner == name,
                    qualified,
                    members
                        .iter()
                        .all(|n| *n == owner || n.starts_with(&prefix)),
                ) {
                    SplitChoice::SkipLegacy => continue,
                    SplitChoice::Reject => {
                        return Err(format!("split differs from plan for {name}").into());
                    }
                    SplitChoice::Use => {
                        splits.insert(name.clone(), data["layout"].clone());
                    }
                }
            }
        }
        Ok(splits)
    }

    pub(crate) fn expand(plan: &mut Value, splits: BTreeMap<String, Value>) -> Result<()> {
        use crate::staged_compiler::runtime::fingerprint;
        let version = plan
            .get("mathlib_version")
            .unwrap_or(&plan["mathlib"])
            .as_str()
            .ok_or("missing mathlib version")?
            .to_owned();
        for (group, layout) in splits {
            plan["shards"]
                .as_object_mut()
                .ok_or("invalid shards")?
                .remove(&group)
                .ok_or("missing split group")?;
            for (child, list) in layout.as_object().ok_or("invalid split layout")? {
                let mut names = list
                    .as_array()
                    .ok_or("invalid shard members")?
                    .iter()
                    .map(|n| n.as_str().ok_or("invalid member"))
                    .collect::<std::result::Result<Vec<_>, _>>()?;
                names.sort_unstable();
                let key = format!("{version}-{child}.tar.gz");
                if !child_allowed(
                    !names.is_empty() && !child.is_empty(),
                    names.windows(2).any(|pair| pair[0] == pair[1]),
                    plan["shards"].get(child).is_some(),
                    key.chars().count(),
                ) {
                    return Err(format!("invalid child shard {child}").into());
                }
                let mut inputs = Vec::new();
                for name in &names {
                    let target = &mut plan["targets"][*name];
                    if target["shard"] != group {
                        return Err("split target belongs to another group".into());
                    }
                    inputs.push(json!([name, field(target, "key")?]));
                    target["shard"] = json!(child);
                }
                let fp = fingerprint(&json!([
                    [plan["schema"], "compiler"],
                    plan["mathlib"],
                    inputs
                ]))?;
                plan["shards"][child] = json!({"members":names,"fingerprint":fp,"asset":key,"key":key,"artifact_kind":"compiler"});
            }
        }
        Ok(())
    }

    struct AssetRange {
        id: u64,
        size: u64,
        offset: u64,
        next: u64,
        bytes: std::io::Cursor<Vec<u8>>,
    }

    impl std::io::Read for AssetRange {
        fn read(&mut self, buf: &mut [u8]) -> std::io::Result<usize> {
            use std::io::Error;
            use std::process::Stdio;
            let n = self.bytes.read(buf)?;
            if n > 0 || buf.is_empty() || self.offset == self.size {
                return Ok(n);
            }
            let length = self.next.min(self.size - self.offset);
            let end = self.offset + length - 1;
            let mut child = api(&format!("releases/assets/{}", self.id))
                .args([
                    "-H",
                    "Accept: application/octet-stream",
                    "-H",
                    &format!("Range: bytes={}-{end}", self.offset),
                ])
                .stdout(Stdio::piped())
                .spawn()?;
            let mut bytes = Vec::new();
            let read = child
                .stdout
                .take()
                .unwrap()
                .take(length + 1)
                .read_to_end(&mut bytes);
            let status = child.wait()?;
            if read? as u64 != length || !status.success() {
                return Err(Error::other("invalid compiler checkpoint range"));
            }
            self.offset += length;
            self.next = (self.next * 2).min(1024 * 1024);
            self.bytes = std::io::Cursor::new(bytes);
            self.bytes.read(buf)
        }
    }

    pub(crate) fn compiler_inventory(kind: &str) -> Result<Value> {
        let scratch = Scratch::new()?;
        let file = scratch.0.canonicalize()?.join("entries.json");
        let output = Command::new("node")
            .args([
                ".github/actions/lean-cache-shards/run.mjs",
                "compiler-cache-list",
                kind,
            ])
            .arg(&file)
            .output()?;
        if !output.stdout.is_empty() {
            eprint!("{}", String::from_utf8_lossy(&output.stdout));
        }
        checked(output)?;
        Ok(serde_json::from_slice(&fs::read(file)?)?)
    }

    pub(crate) fn put_catalog(data: &[u8]) -> Result<()> {
        let scratch = Scratch::new()?;
        let file = scratch.0.canonicalize()?.join("catalog.json");
        fs::write(&file, data)?;
        let id = sha(data);
        checked(
            Command::new("node")
                .args([
                    ".github/actions/lean-cache-shards/run.mjs",
                    "compiler-cache-put",
                    "catalog",
                    &id,
                    &id,
                    &data.len().to_string(),
                ])
                .arg(file)
                .output()?,
        )?;
        Ok(())
    }

    fn wait_get(cmd: &mut Command, deadline: Instant) -> Result<Option<ExitStatus>> {
        if Instant::now() >= deadline {
            return Ok(None);
        }
        // The action writes its payload to a file, never to the receipt stream.
        let mut child = cmd.stdin(Stdio::null()).stdout(Stdio::null()).spawn()?;
        loop {
            match child.try_wait() {
                Ok(Some(status)) => return Ok(Some(status)),
                Ok(None) => (),
                Err(error) => {
                    let _ = child.kill();
                    let _ = child.wait();
                    return Err(error.into());
                }
            }
            let remaining = deadline.saturating_duration_since(Instant::now());
            if remaining.is_zero() {
                let kill = child.kill();
                child.wait()?;
                kill?;
                return Ok(None);
            }
            std::thread::sleep(remaining.min(Duration::from_millis(20)));
        }
    }

    fn get_with_retry(
        mut command: impl FnMut() -> Command,
        scratch: &Scratch,
        file: &std::path::Path,
        deadline: Instant,
        per_attempt: Duration,
    ) -> Result<bool> {
        for attempt in 0..=1 {
            let dir = scratch.0.join(format!("get-{attempt}"));
            fs::create_dir(&dir)?;
            let stage = Scratch(dir);
            let payload = stage.0.canonicalize()?.join("payload");
            let mut cmd = command();
            cmd.arg(&payload);
            if let Some(temp) = env::var_os("RUNNER_TEMP") {
                let sdk = PathBuf::from(temp).join("lean-actions-sdk");
                fs::create_dir_all(&sdk)?;
                std::os::unix::fs::symlink(sdk.canonicalize()?, stage.0.join("lean-actions-sdk"))?;
                cmd.env("RUNNER_TEMP", &stage.0).env("TMPDIR", &stage.0);
            }
            let until = deadline.min(Instant::now() + per_attempt);
            let Some(status) = wait_get(&mut cmd, until)? else {
                if retry_cache_timeout(attempt, Instant::now() < deadline) {
                    eprintln!("Compiler cache GET timed out, retrying once");
                    continue;
                }
                return Err("compiler cache GET timed out".into());
            };
            if status.code() == Some(4) {
                return Ok(false);
            }
            if !status.success() {
                return Err(format!("compiler cache GET failed: {status}").into());
            }
            if !fs::symlink_metadata(&payload)?.is_file() {
                return Err("invalid compiler cache payload".into());
            }
            fs::rename(payload, file)?;
            return Ok(true);
        }
        Err("compiler cache GET timed out".into())
    }

    #[cfg(test)]
    #[test]
    fn cache_get_budget_and_retry() {
        assert_eq!(cache_get_seconds(0), 120);
        assert_eq!(cache_get_seconds(524287), 120);
        assert_eq!(cache_get_seconds(524288), 121);
        assert_eq!(cache_get_seconds(1679 * 524288), 1799);
        assert_eq!(cache_get_seconds(1680 * 524288), 1800);
        assert_eq!(cache_get_seconds(u64::MAX), 1800);
        let scratch = Scratch::new().unwrap();
        let file = scratch.0.join("output");
        for recover in [true, false] {
            let mut calls = 0;
            let result = get_with_retry(
                || {
                    calls += 1;
                    let mut cmd = Command::new("sh");
                    let script = if recover && calls == 2 {
                        r#"test ! -e "$1" && printf good > "$1""#
                    } else {
                        r#"printf partial > "$1" && exec sleep 5"#
                    };
                    cmd.args(["-c", script, "test-get"]);
                    cmd
                },
                &scratch,
                &file,
                Instant::now() + Duration::from_secs(10),
                Duration::from_millis(300),
            );
            assert_eq!(calls, 2);
            for attempt in 0..=1 {
                assert!(!scratch.0.join(format!("get-{attempt}")).exists());
            }
            if recover {
                assert!(result.unwrap());
                assert_eq!(fs::read(&file).unwrap(), b"good");
                fs::remove_file(&file).unwrap();
            } else {
                assert!(result.unwrap_err().to_string().contains("timed out"));
                assert!(!file.exists());
            }
        }
    }

    fn cache_get(
        kind: &str,
        id: &str,
        digest: &str,
        size: u64,
        scratch: &Scratch,
        file: &std::path::Path,
    ) -> Result<bool> {
        const TIMEOUT: &str = "STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS";
        let configured = env::var_os(TIMEOUT);
        let raw = configured.as_deref().map(std::ffi::OsStr::as_encoded_bytes);
        let seconds = crate::operation_budget::operation_timeout(raw)
            .ok_or_else(|| format!("{TIMEOUT} must be 1..21600"))?;
        get_with_retry(
            || {
                let mut cmd = Command::new("node");
                cmd.args([
                    ".github/actions/lean-cache-shards/run.mjs",
                    "compiler-cache-get",
                    kind,
                    id,
                    digest,
                    &size.to_string(),
                ]);
                cmd
            },
            scratch,
            file,
            Instant::now() + Duration::from_secs(seconds.into()),
            Duration::from_secs(cache_get_seconds(size)),
        )
    }

    pub(crate) fn cache_catalog(id: &str, size: u64) -> Result<Option<Vec<u8>>> {
        let scratch = Scratch::new()?;
        let file = scratch.0.canonicalize()?.join("catalog.json");
        if !cache_get("catalog", id, id, size, &scratch, &file)? {
            return Ok(None);
        }
        if fs::metadata(&file)?.len() != size {
            return Err("compiler catalog length mismatch".into());
        }
        let bytes = fs::read(file)?;
        if bytes.len() as u64 != size || sha(&bytes) != id {
            return Err("compiler catalog digest mismatch".into());
        }
        Ok(Some(bytes))
    }

    fn verified_payload(path: &std::path::Path, size: u64, digest: &str) -> Result<bool> {
        let info = fs::symlink_metadata(path)?;
        if !info.is_file() || info.len() != size {
            return Ok(false);
        }
        let mut hasher = Sha256::new();
        let actual = std::io::copy(&mut fs::File::open(path)?, &mut hasher)?;
        let computed = format!("{:x}", hasher.finalize());
        Ok(payload_matches(
            size,
            actual,
            digest.as_bytes(),
            computed.as_bytes(),
        ))
    }

    fn check_unit_header(path: &std::path::Path, fp: &str) -> Result<()> {
        use std::io::Read;
        let mut header = [0u8; 75];
        fs::File::open(path)?.read_exact(&mut header)?;
        if !unit_header(
            u32::from_be_bytes(header[..4].try_into()?),
            header[74],
            &header[10..74],
            fp.as_bytes(),
        ) {
            return Err("compiler unit header differs from requested inputs".into());
        }
        Ok(())
    }

    pub(crate) struct ArchivePlan {
        pub(crate) source: String,
        pub(crate) rows: Value,
        pub(crate) dag: Value,
        pub(crate) owners: Value,
        pub(crate) fallbacks: Value,
    }

    fn archive_plan(path: &OsString, receipts: &OsString) -> Result<ArchivePlan> {
        use crate::compiler_receipts::runtime::{checked as check_rows, restore_inputs};
        let (source, mut plan) = checked_compiler_plan(path)?;
        let received = check_rows(&plan, &serde_json::from_slice(&fs::read(receipts)?)?)?;
        let mut inputs = restore_inputs(&plan, &json!([]), received)?;
        Ok(ArchivePlan {
            source,
            rows: inputs["rows"].take(),
            dag: plan["compiler_dag"].take(),
            owners: inputs["owners"].take(),
            fallbacks: inputs["fallbacks"].take(),
        })
    }

    fn archive_unit(row: &Value) -> Result<Option<&str>> {
        let asset = field(row, "asset")?;
        if asset.starts_with("compiler-unit-") {
            let fp = field(row, "fingerprint")?;
            if !lowercase_hex(fp.as_bytes(), 64) || asset != format!("compiler-unit-{fp}.tar.gz") {
                return Err("invalid compiler unit identity".into());
            }
            Ok(Some(fp))
        } else if field(row, "version")? == "actions-cache" {
            Err("missing compiler unit fingerprint".into())
        } else {
            Ok(None)
        }
    }

    fn worker_archive(row: &Value, scratch: &Scratch) -> Result<Option<(&'static str, PathBuf)>> {
        let digest = field(row, "sha256")?;
        let size = row["bytes"].as_u64().unwrap_or(0);
        if !receipt_metadata(true, size, digest.as_bytes()) {
            return Err("invalid compiler download address".into());
        }
        let unit_fp = archive_unit(row)?;
        let file = scratch.0.join("archive");
        let mut transport = "actions-cache";
        let mut payload = file.clone();
        if field(row, "version")? == "actions-cache" {
            let fp = unit_fp.ok_or("missing compiler unit fingerprint")?;
            let id = match row.get("cache_id") {
                Some(_) => field(row, "cache_id")?,
                None => fp,
            };
            if !lowercase_hex(id.as_bytes(), 64) {
                return Err("invalid compiler cache ID".into());
            }
            if !cache_get("unit", id, digest, size, scratch, &file)? {
                return Ok(None);
            }
            if !verified_payload(&file, size, digest)? {
                return Err("invalid compiler cache payload".into());
            }
        } else {
            let key = field(row, "key")?;
            let cached = env::var("LEAN_MODULE_ACTIONS_CACHE").as_deref() == Ok("1")
                && Command::new("node")
                    .args([
                        ".github/actions/lean-cache-shards/run.mjs",
                        "module-get",
                        key,
                        digest,
                    ])
                    .arg(&file)
                    .output()
                    .is_ok_and(|out| out.status.success())
                && verified_payload(&file, size, digest).unwrap_or(false);
            if !cached {
                // A failed optional cache read may leave a partial archive.
                payload = scratch.0.join("release");
                Catalogs::default().fetch_compiler(row, &payload)?;
                if !verified_payload(&payload, size, digest)? {
                    return Err("invalid compiler release payload".into());
                }
                transport = "github-release";
            }
        }
        if let Some(fp) = unit_fp {
            check_unit_header(&payload, fp)?;
        }
        Ok(Some((transport, payload)))
    }

    pub(crate) fn plugin_paths(name: &str, root: &str, portable: bool) -> BTreeSet<String> {
        let prefix = if root == "." {
            String::new()
        } else {
            format!("{root}/")
        };
        let stem = name.replace('.', "/");
        let mut outputs = vec![format!("{prefix}ir/{stem}.c.o.export")];
        if name == "OmegaChecks.InitCompiler" {
            for (lib, ext) in [("lib", "so"), ("lib", "dylib"), ("", "dll")] {
                if portable || ext == env::consts::DLL_EXTENSION {
                    outputs.push(format!(
                        "{prefix}lib/{lib}trureturing_OmegaChecks_InitCompiler.{ext}"
                    ));
                }
            }
        }
        outputs
            .into_iter()
            .flat_map(|output| ["", ".hash", ".trace"].map(|suffix| format!("{output}{suffix}")))
            .collect()
    }

    fn declared_paths(
        name: &str,
        member: &Value,
        combined: bool,
        portable: bool,
    ) -> Result<BTreeSet<String>> {
        let flag = |key: &str| {
            member
                .get(key)
                .map_or(Some(false), Value::as_bool)
                .ok_or("invalid compiler archive flag")
        };
        let plugin = flag("plugin_input")?;
        let report = flag("report")?;
        if !archive_flags(combined, report, member.get("report_facts").is_some()) {
            return Err("unexpected report in compiler shard".into());
        }
        let mut roots = BTreeSet::new();
        let primary = field(member, "build")?;
        roots.insert(primary);
        if let Some(extra) = member.get("extra_builds") {
            for root in extra.as_array().ok_or("invalid build variants")? {
                let extra = root.as_str().ok_or("invalid build root")?;
                if extra == "." || !roots.insert(extra) {
                    return Err("duplicate compiler build root".into());
                }
            }
        }
        let stem = name.replace('.', "/");
        let mut allowed = BTreeSet::new();
        for root in roots {
            let prefix = if root == "." {
                String::new()
            } else {
                if root.contains(['\\', '\0'])
                    || root.split('/').any(|p| matches!(p, "" | "." | ".."))
                {
                    return Err("invalid compiler build root".into());
                }
                format!("{root}/")
            };
            for (location, suffixes) in [
                (
                    "lib/lean",
                    &[
                        "olean",
                        "olean.server",
                        "olean.private",
                        "ilean",
                        "ir",
                        "ir.sig",
                        "trace",
                    ][..],
                ),
                ("ir", &["c", "bc"][..]),
            ] {
                for suffix in suffixes {
                    let file = format!("{prefix}{location}/{stem}.{suffix}");
                    allowed.insert(format!("{file}.hash"));
                    allowed.insert(file);
                }
            }
        }
        // A portable archive may contain unselected siblings built on other hosts.
        if plugin
            && (portable
                || member
                    .get("extra_builds")
                    .is_none_or(|v| v.as_array().is_some_and(Vec::is_empty)))
        {
            allowed.extend(plugin_paths(name, primary, portable));
        }
        if report {
            let files = member["paths"].as_array().ok_or("missing report paths")?;
            for suffix in [".zip", ".zip.hash", ".zip.trace"] {
                let file = format!("lean-inspector/modules/{name}{suffix}");
                if !files
                    .iter()
                    .any(|entry| entry.as_str() == Some(file.as_str()))
                {
                    return Err("incomplete combined report inventory".into());
                }
                allowed.insert(file);
            }
        }
        Ok(allowed)
    }

    #[derive(serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    struct RestoreRequest {
        members: Vec<String>,
        candidates: bool,
        #[serde(skip)]
        lake_seeds: BTreeSet<String>,
        #[serde(default)]
        verify_outputs: bool,
    }

    struct TraceOutputs {
        multi: bool,
        ir: bool,
        signature: bool,
        bitcode: bool,
    }

    impl TraceOutputs {
        fn read(reader: impl std::io::Read) -> Option<Self> {
            let trace: Value = serde_json::from_reader(std::io::BufReader::new(reader)).ok()?;
            let outputs = trace.get("outputs")?.as_object()?;
            let multi = outputs.get("m") == Some(&Value::Bool(true));
            let libraries = outputs.get("o")?.as_array()?;
            let nonempty = |v: &Value| v.as_str().is_some_and(|s| !s.is_empty());
            let values = libraries.iter().all(nonempty)
                && nonempty(outputs.get("i")?)
                && nonempty(outputs.get("c")?);
            trace_libraries(multi, libraries.len(), values).then(|| Self {
                multi,
                ir: outputs.contains_key("r"),
                signature: outputs.contains_key("rs"),
                bitcode: outputs.contains_key("b"),
            })
        }

        fn complete(&self, lib: &str, ir: &str, paths: &BTreeSet<&str>) -> bool {
            [
                (lib, "olean", true),
                (lib, "ilean", true),
                (ir, "c", true),
                (lib, "olean.server", self.multi),
                (lib, "olean.private", self.multi),
                (lib, "ir", self.ir),
                (lib, "ir.sig", self.signature),
                (ir, "bc", self.bitcode),
            ]
            .into_iter()
            .all(|(stem, suffix, required)| {
                let path = format!("{stem}.{suffix}");
                compiler_output(
                    required,
                    paths.contains(path.as_str()),
                    paths.contains(format!("{path}.hash").as_str()),
                )
            })
        }
    }

    fn complete_outputs(
        name: &str,
        entry: &Value,
        paths: &BTreeSet<&str>,
        traces: &BTreeMap<Vec<u8>, TraceOutputs>,
    ) -> bool {
        let stem = name.replace('.', "/");
        std::iter::once(&entry["build"])
            .chain(entry["extra_builds"].as_array().into_iter().flatten())
            .all(|build| {
                let Some(root) = build.as_str() else {
                    return false;
                };
                let prefix = if root == "." {
                    String::new()
                } else {
                    format!("{root}/")
                };
                let lib = format!("{prefix}lib/lean/{stem}");
                let trace = format!("{lib}.trace");
                paths.contains(trace.as_str())
                    && traces
                        .get(trace.as_bytes())
                        .is_some_and(|t| t.complete(&lib, &format!("{prefix}ir/{stem}"), paths))
            })
    }

    fn selected_files(
        request: &RestoreRequest,
        traces: &BTreeMap<Vec<u8>, TraceOutputs>,
        resolved: &ArchivePlan,
        owner: &str,
        manifest: &BTreeMap<String, Value>,
        digest: &str,
    ) -> Result<Value> {
        let modules = crate::compiler_workers::runtime::checked_modules(&resolved.dag)?;
        let coherent = resolved
            .dag
            .get("coherent")
            .map_or(Some(false), Value::as_bool)
            .ok_or("invalid compiler coherence flag")?;
        let mut selected = BTreeMap::new();
        let mut skipped = BTreeSet::new();
        for name in &request.members {
            let seed = request.lake_seeds.contains(name);
            let candidate = request.candidates || seed;
            if selected.contains_key(name) || skipped.contains(name) {
                return Err("repeated restore member".into());
            }
            if !requested_owner(
                resolved.owners[name] == owner,
                request.candidates,
                resolved.fallbacks[name] == owner,
            ) {
                return Err("compiler archive does not own requested member".into());
            }
            let module = modules.get(name).ok_or("missing compiler worker module")?;
            let entry = manifest
                .get(name)
                .ok_or("requested member missing from archive")?;
            let empty = json!([]);
            let extra = entry.get("extra_builds").unwrap_or(&empty);
            let plugin = entry
                .get("plugin_input")
                .and_then(Value::as_bool)
                .unwrap_or(false);
            match restore_choice(
                entry["build"] == module["build"],
                module["plugin_input"] == plugin,
                module["extra_builds"] == *extra,
                module["conditional_backends"] == true,
                *extra == empty,
                coherent,
                candidate,
            ) {
                RestoreChoice::Use => (),
                RestoreChoice::Skip => {
                    skipped.insert(name);
                    continue;
                }
                RestoreChoice::Reject => {
                    return Err(format!("compiler layout differs for {name}").into());
                }
            }
            let local = declared_paths(name, entry, true, false)?;
            let mut paths = BTreeSet::new();
            for item in entry["paths"].as_array().ok_or("missing archive paths")? {
                let path = item.as_str().ok_or("invalid archive path")?;
                if !local.contains(path) {
                    return Err("compiler plugin belongs to another platform".into());
                }
                if !path.starts_with("lean-inspector/modules/") {
                    paths.insert(path);
                }
            }
            if !seed_payload(
                seed,
                paths.iter().any(|p| p.ends_with(".bc")),
                plugin,
                *extra != empty,
            ) {
                skipped.insert(name);
                continue;
            }
            if coherent
                && request.candidates
                && plugin
                && !plugin_paths(name, field(entry, "build")?, false)
                    .iter()
                    .all(|p| paths.contains(p.as_str()))
            {
                skipped.insert(name);
                continue;
            }
            if request.verify_outputs {
                match output_choice(
                    complete_outputs(name, entry, &paths, traces),
                    coherent,
                    candidate,
                ) {
                    RestoreChoice::Use => (),
                    RestoreChoice::Skip => {
                        skipped.insert(name);
                        continue;
                    }
                    RestoreChoice::Reject => {
                        return Err(format!("invalid compiler outputs for {name}").into());
                    }
                }
            }
            selected.insert(name, paths);
        }
        Ok(json!({"sha256":digest,"selected":selected,"skipped":skipped}))
    }

    #[derive(Default)]
    struct BackendChecks {
        hashes: BTreeMap<PathBuf, String>,
        plugins: Vec<PathBuf>,
    }

    impl BackendChecks {
        fn claim(
            &mut self,
            root: &std::path::Path,
            file: &str,
            suffix: &str,
            value: &Value,
        ) -> Result<()> {
            let digest = value
                .as_str()
                .and_then(|s| s.strip_suffix(&format!(".{suffix}")))
                .filter(|s| lowercase_hex(s.as_bytes(), 16))
                .ok_or_else(|| format!("invalid Lake output descriptor for {file}"))?;
            if fs::read(root.join(format!("{file}.hash")))? != digest.as_bytes() {
                return Err(format!("Lake sidecar differs for {file}").into());
            }
            self.hashes.insert(root.join(file), digest.into());
            Ok(())
        }

        fn collect(
            &mut self,
            root: &std::path::Path,
            name: &str,
            member: &Value,
            conditional: bool,
            paths: &Value,
        ) -> Result<()> {
            let plugin = member["plugin_input"] == true;
            let extra = member["extra_builds"].as_array().filter(|v| !v.is_empty());
            if !backend_required(plugin, extra.is_some(), conditional) {
                return Ok(());
            }
            let primary = field(member, "build")?;
            let mut remaining = paths
                .as_array()
                .ok_or("missing staged paths")?
                .iter()
                .map(|p| p.as_str().ok_or("invalid staged path"))
                .collect::<std::result::Result<BTreeSet<_>, _>>()?;
            if plugin {
                for path in plugin_paths(name, primary, false) {
                    if !remaining.remove(path.as_str()) {
                        return Err(format!("missing native plugin output {path}").into());
                    }
                    if let Some(file) = path.strip_suffix(".trace") {
                        let suffix = if file.ends_with(".c.o.export") {
                            "o"
                        } else {
                            env::consts::DLL_EXTENSION
                        };
                        let trace = root.join(&path);
                        let metadata: Value = serde_json::from_slice(&fs::read(&trace)?)?;
                        self.claim(root, file, suffix, &metadata["outputs"])?;
                        self.plugins.push(trace);
                    }
                }
            }
            if extra.is_none() && !conditional {
                return Ok(());
            }
            let stem = name.replace('.', "/");
            for build in std::iter::once(&member["build"]).chain(extra.into_iter().flatten()) {
                let build = build.as_str().ok_or("invalid build")?;
                let prefix = if build == "." {
                    String::new()
                } else {
                    format!("{build}/")
                };
                let trace = format!("{prefix}lib/lean/{stem}.trace");
                remaining.remove(trace.as_str());
                let metadata: Value = serde_json::from_slice(&fs::read(root.join(&trace))?)?;
                let outputs = &metadata["outputs"];
                let libraries = outputs["o"].as_array().ok_or("missing olean outputs")?;
                let descriptors = ["olean", "olean.server", "olean.private"]
                    .into_iter()
                    .zip(libraries)
                    .chain([("ilean", &outputs["i"]), ("c", &outputs["c"])])
                    .chain(
                        [("rs", "ir.sig"), ("r", "ir"), ("b", "bc")]
                            .into_iter()
                            .filter_map(|(key, suffix)| outputs.get(key).map(|v| (suffix, v))),
                    );
                for (suffix, description) in descriptors {
                    let dir = if matches!(suffix, "c" | "bc") {
                        "ir"
                    } else {
                        "lib/lean"
                    };
                    let file = format!("{prefix}{dir}/{stem}.{suffix}");
                    if !remaining.remove(file.as_str())
                        || !remaining.remove(format!("{file}.hash").as_str())
                    {
                        return Err(format!("missing staged compiler output {file}").into());
                    }
                    self.claim(root, &file, suffix, description)?;
                }
            }
            if !remaining.is_empty() {
                return Err(format!("untraced compiler outputs for {name}").into());
            }
            Ok(())
        }

        fn verify(self, scratch: &std::path::Path) -> Result<()> {
            if self.hashes.is_empty() {
                return Ok(());
            }
            let files: Vec<_> = self.hashes.keys().collect();
            let traces: Vec<_> = self.plugins.iter().collect();
            let actual = crate::compiler_archive::runtime::readings(scratch, &files, &traces)?;
            let (hashes, statuses) = actual.split_at(files.len());
            if !backend_checked(
                statuses.len() == traces.len(),
                hashes.iter().eq(self.hashes.values()),
                statuses.iter().all(|s| s == "valid"),
            ) {
                return Err("staged compiler output or plugin trace differs from Lake".into());
            }
            Ok(())
        }
    }

    fn check_space(dir: &std::path::Path, bytes: u64) -> Result<()> {
        check_allocation(rustix::fs::statvfs(dir)?, bytes)
    }

    fn check_allocation(stat: rustix::fs::StatVfs, bytes: u64) -> Result<()> {
        let reserve = match env::var("LEAN_CACHE_COMPILER_RESTORE_MIN_FREE_MIB") {
            Ok(v) => v.parse::<u64>()?,
            Err(env::VarError::NotPresent) => 512,
            Err(err) => return Err(err.into()),
        }
        .checked_mul(1024 * 1024)
        .ok_or("compiler reserve overflow")?;
        let block = stat.f_frsize;
        if block == 0 {
            return Err("invalid compiler filesystem block size".into());
        }
        let needed = bytes
            .div_ceil(block)
            .checked_mul(block)
            .ok_or("compiler allocation overflow")?;
        let free = stat.f_bavail.saturating_mul(block);
        if !restore_space(free, reserve, needed) {
            return Err(std::io::Error::from(rustix::io::Errno::NOSPC).into());
        }
        Ok(())
    }

    fn stage_selected(
        copy: &std::path::Path,
        root: &std::path::Path,
        result: &Value,
        verified: bool,
    ) -> Result<()> {
        use std::os::unix::fs::{DirBuilderExt, PermissionsExt};
        let mut pending = BTreeSet::new();
        for files in result["selected"]
            .as_object()
            .ok_or("missing compiler selection")?
            .values()
        {
            for file in files.as_array().ok_or("invalid selected files")? {
                pending.insert(file.as_str().ok_or("invalid selected file")?);
            }
        }
        // Reopen the private copy only after all traces and the inventory have passed.
        fs::DirBuilder::new().mode(0o700).create(root)?;
        let mut tar = tar::Archive::new(flate2::read::GzDecoder::new(fs::File::open(copy)?));
        for entry in tar.entries()? {
            let mut entry = entry?;
            let name = entry.path_bytes();
            let Some(path) = pending.take(std::str::from_utf8(&name)?) else {
                continue;
            };
            let target = root.join(path);
            check_space(root, entry.size())?;
            fs::create_dir_all(target.parent().ok_or("missing output parent")?)?;
            let mut output = fs::File::create_new(&target)?;
            let count = std::io::copy(&mut entry, &mut output)?;
            if !staged_output(entry.header().entry_type().is_file(), entry.size(), count) {
                return Err("invalid staged compiler output".into());
            }
            output.set_permissions(fs::Permissions::from_mode(entry.header().mode()? & 0o777))?;
            if pending.is_empty() {
                break;
            }
        }
        if !stage_complete(verified, pending.len()) {
            return Err("missing or unchecked staged compiler output".into());
        }
        Ok(())
    }

    fn local_match(
        dest: &std::path::Path,
        stage: &std::path::Path,
        path: &str,
        trace: bool,
    ) -> Result<Option<bool>> {
        use rustix::fs::{AtFlags, FileType, Mode, OFlags, open, openat, statat};
        use rustix::io::Errno;
        let flags = OFlags::RDONLY | OFlags::CLOEXEC | OFlags::NOFOLLOW;
        let mut dir = match open(dest, flags | OFlags::DIRECTORY, Mode::empty()) {
            Err(Errno::NOENT) => return Ok(None),
            other => other?,
        };
        let relative = std::path::Path::new(path);
        for component in relative.parent().ok_or("missing local parent")?.iter() {
            dir = match openat(&dir, component, flags | OFlags::DIRECTORY, Mode::empty()) {
                Err(Errno::NOENT) => return Ok(None),
                other => other?,
            };
        }
        let base = relative.file_name().ok_or("invalid local file")?;
        let info = match statat(&dir, base, AtFlags::SYMLINK_NOFOLLOW) {
            Err(Errno::NOENT) => return Ok(None),
            other => other?,
        };
        match FileType::from_raw_mode(info.st_mode) {
            FileType::Symlink => return Err("unsafe local compiler link".into()),
            FileType::RegularFile => (),
            _ => return Ok(Some(false)),
        }
        let local = fs::File::from(openat(&dir, base, flags | OFlags::NONBLOCK, Mode::empty())?);
        if !local.metadata()?.is_file() {
            return Err("changed local compiler output".into());
        }
        let staged = fs::File::open(stage.join(relative))?;
        if trace {
            let Ok(existing) = serde_json::from_reader::<_, Value>(std::io::BufReader::new(local))
            else {
                return Ok(Some(false));
            };
            let published: Value = serde_json::from_reader(std::io::BufReader::new(staged))?;
            return Ok(Some(
                published["depHash"].is_string()
                    && ["schemaVersion", "depHash", "outputs"]
                        .iter()
                        .all(|key| existing[*key] == published[*key]),
            ));
        }
        let digest = |mut file: fs::File| -> Result<_> {
            let mut hash = Sha256::new();
            std::io::copy(&mut file, &mut hash)?;
            Ok(hash.finalize())
        };
        Ok(Some(
            local.metadata()?.len() == staged.metadata()?.len()
                && digest(local)? == digest(staged)?,
        ))
    }

    fn copy_overlay(
        source_root: &std::path::Path,
        dest: &std::path::Path,
        source: &std::path::Path,
        target: &std::path::Path,
    ) -> Result<()> {
        use rustix::fs::{
            AtFlags, FileType, Mode, OFlags, mkdirat, open, openat, renameat, statat, unlinkat,
        };
        use rustix::io::Errno;
        let flags = OFlags::DIRECTORY | OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::CLOEXEC;
        let parent = |path: &std::path::Path, create: bool| -> Result<_> {
            let mut dir = open(
                if create { dest } else { source_root },
                flags,
                Mode::empty(),
            )?;
            for part in path.parent().ok_or("invalid compiler path")?.iter() {
                dir = match openat(&dir, part, flags, Mode::empty()) {
                    Err(Errno::NOENT) if create => {
                        match mkdirat(&dir, part, Mode::from_raw_mode(0o777)) {
                            Ok(()) | Err(Errno::EXIST) => (),
                            Err(e) => return Err(e.into()),
                        }
                        openat(&dir, part, flags, Mode::empty())?
                    }
                    other => other?,
                };
            }
            Ok(dir)
        };
        let mut input = fs::File::from(openat(
            parent(source, false)?,
            source.file_name().ok_or("missing source name")?,
            OFlags::RDONLY | OFlags::CLOEXEC | OFlags::NOFOLLOW | OFlags::NONBLOCK,
            Mode::empty(),
        )?);
        let meta = input.metadata()?;
        if !meta.is_file() {
            return Err("invalid ordinary compiler output".into());
        }
        let dir = parent(target, true)?;
        let name = target.file_name().ok_or("missing overlay name")?;
        match statat(&dir, name, AtFlags::SYMLINK_NOFOLLOW) {
            Ok(info) if FileType::from_raw_mode(info.st_mode) == FileType::RegularFile => (),
            Err(Errno::NOENT) => (),
            _ => return Err("unsafe shared compiler output".into()),
        }
        check_allocation(rustix::fs::fstatvfs(&dir)?, meta.len())?;
        let temp = format!(".shared-compiler-{}", std::process::id());
        let mut out = fs::File::from(openat(
            &dir,
            temp.as_str(),
            OFlags::CREATE | OFlags::EXCL | OFlags::WRONLY | OFlags::CLOEXEC,
            Mode::from_raw_mode(0o600),
        )?);
        let copied = (|| -> Result<()> {
            if std::io::copy(&mut input, &mut out)? != meta.len() {
                return Err("ordinary compiler output changed".into());
            }
            out.set_permissions(meta.permissions())?;
            out.set_times(
                fs::FileTimes::new()
                    .set_accessed(meta.accessed()?)
                    .set_modified(meta.modified()?),
            )?;
            renameat(&dir, temp.as_str(), &dir, name)?;
            Ok(())
        })();
        if copied.is_err() {
            let _ = unlinkat(&dir, temp.as_str(), AtFlags::empty());
        }
        copied
    }

    fn add_overlays(
        overlays: &mut BTreeMap<PathBuf, PathBuf>,
        module: &Value,
        files: &Value,
    ) -> Result<()> {
        let primary = std::path::Path::new(field(module, "build")?);
        for overlay in module["shared_builds"]
            .as_array()
            .ok_or("missing shared builds")?
        {
            let overlay = std::path::Path::new(overlay.as_str().ok_or("invalid shared build")?);
            if !distinct_overlay(overlay == primary, overlay == std::path::Path::new(".")) {
                return Err("shared compiler output overlaps ordinary build".into());
            }
            for item in files.as_array().ok_or("missing staged paths")? {
                let path = std::path::Path::new(item.as_str().ok_or("invalid staged path")?);
                let relative = if primary == std::path::Path::new(".") {
                    path
                } else {
                    path.strip_prefix(primary)?
                };
                let target = overlay.join(relative);
                if target == path || overlays.insert(target, path.to_owned()).is_some() {
                    return Err("overlapping shared compiler outputs".into());
                }
            }
        }
        Ok(())
    }

    fn check_overlays(
        overlays: &BTreeMap<PathBuf, PathBuf>,
        manifest: &BTreeMap<String, Value>,
    ) -> Result<()> {
        if !overlays.is_empty() {
            for member in manifest.values() {
                for file in member["paths"].as_array().ok_or("missing compiler paths")? {
                    let path = std::path::Path::new(file.as_str().ok_or("invalid compiler path")?);
                    if overlays.contains_key(path) {
                        return Err("shared target is an ordinary compiler output".into());
                    }
                }
            }
        }
        Ok(())
    }

    pub(crate) fn share_snapshot(
        root: &std::path::Path,
        files: &std::path::Path,
        modules: &Value,
        manifest: &BTreeMap<String, Value>,
    ) -> Result<()> {
        let mut overlays = BTreeMap::new();
        for (name, member) in manifest {
            add_overlays(&mut overlays, &modules[name], &member["paths"])?;
        }
        check_overlays(&overlays, manifest)?;
        for (target, source) in overlays {
            copy_overlay(files, root, &source, &target)?;
        }
        Ok(())
    }

    fn install_selected(
        dest: &std::path::Path,
        stage: &std::path::Path,
        mut result: Value,
        manifest: &BTreeMap<String, Value>,
        modules: &Value,
        source: &str,
    ) -> Result<Value> {
        let mut install = BTreeSet::new();
        let mut restored = BTreeMap::new();
        let mut conflicts = BTreeSet::new();
        let mut overlays = BTreeMap::new();
        for (name, files) in result["selected"]
            .as_object()
            .ok_or("missing staged selection")?
        {
            let module = &modules[name];
            let extra = manifest[name]
                .get("extra_builds")
                .cloned()
                .unwrap_or_else(|| json!([]));
            let mut missing = BTreeSet::new();
            let mut blocked = 0;
            for item in files.as_array().ok_or("missing staged paths")? {
                let path = item.as_str().ok_or("invalid staged path")?;
                let trace = compare_trace(
                    path.ends_with(".trace"),
                    extra.as_array().is_some_and(|v| !v.is_empty()),
                    module["conditional_backends"] == true,
                    module["plugin_input"] == true,
                );
                match local_match(dest, stage, path, trace)? {
                    None => {
                        missing.insert(path.to_owned());
                    }
                    Some(false) => blocked += 1,
                    Some(true) => (),
                }
            }
            if restore_module(blocked) {
                add_overlays(&mut overlays, module, files)?;
                install.extend(missing);
                restored.insert(name.clone(), extra);
            } else {
                conflicts.insert(name.clone());
            }
        }
        check_overlays(&overlays, manifest)?;
        result["restored"] = json!(restored);
        result["conflicts"] = json!(conflicts);
        verify_checkout(source)?;
        crate::scoped_install::install(dest, stage, &install)?;
        for (target, source) in overlays {
            copy_overlay(dest, dest, &source, &target)?;
        }
        Ok(result)
    }

    fn inventory_archive(
        args: &[OsString],
        request: Option<&OsString>,
        destination: Option<(&OsString, bool)>,
    ) -> Result<Value> {
        let [path, receipts, key, archive] = args else {
            return Err("usage: compiler-archive-inventory PLAN RECEIPTS OWNER ARCHIVE".into());
        };
        let resolved = archive_plan(path, receipts)?;
        let request = request
            .map(|file| -> Result<RestoreRequest> { Ok(serde_json::from_slice(&fs::read(file)?)?) })
            .transpose()?;
        read_archive(
            &resolved,
            key.to_str().ok_or("invalid owner")?,
            std::path::Path::new(archive),
            request,
            destination,
        )
    }

    fn read_archive(
        resolved: &ArchivePlan,
        key: &str,
        archive: &std::path::Path,
        request: Option<RestoreRequest>,
        destination: Option<(&OsString, bool)>,
    ) -> Result<Value> {
        inspect_archive(resolved, key, archive, request, destination, None)
    }

    fn inspect_archive(
        resolved: &ArchivePlan,
        key: &str,
        archive: &std::path::Path,
        mut request: Option<RestoreRequest>,
        destination: Option<(&OsString, bool)>,
        reports: Option<(&BTreeSet<&str>, &std::path::Path)>,
    ) -> Result<Value> {
        use std::io::Read;
        let row = resolved.rows.get(key).ok_or("unknown archive owner")?;
        let size = row["bytes"].as_u64().ok_or("missing archive size")?;
        let digest = field(row, "sha256")?;
        let kind = row
            .get("artifact_kind")
            .map_or(Some("combined"), Value::as_str);
        let info = fs::symlink_metadata(archive)?;
        if !archive_allowed(
            matches!(kind, Some("combined" | "compiler")),
            info.is_file(),
            size,
            info.len(),
        ) || !receipt_metadata(true, size, digest.as_bytes())
        {
            return Err("invalid compiler archive metadata".into());
        }
        // Only parse the private copy whose complete compressed digest was checked.
        let restore = destination.is_some_and(|(_, restore)| restore);
        let destination = destination
            .map(|(path, _)| std::path::absolute(path))
            .transpose()?;
        let stage = match destination.as_deref() {
            Some(dest) => {
                if !restore && dest.try_exists()? {
                    return Err("compiler staging destination exists".into());
                }
                Scratch::in_directory(dest.parent().ok_or("missing compiler staging parent")?)?
            }
            None => Scratch::new()?,
        };
        if destination.is_some() {
            check_space(&stage.0, size)?;
        }
        let copy = stage.0.join("archive");
        let mut output = fs::File::create_new(&copy)?;
        std::io::copy(
            &mut fs::File::open(archive)?.take(size.saturating_add(1)),
            &mut output,
        )?;
        drop(output);
        if !verified_payload(&copy, size, digest)? {
            return Err("compiler archive digest mismatch".into());
        }
        if let Some(fp) = archive_unit(row)? {
            check_unit_header(&copy, fp)?;
        }
        let mut tar = tar::Archive::new(flate2::read::GzDecoder::new(fs::File::open(&copy)?));
        let mut entries = tar.entries()?;
        let mut first = entries.next().ok_or("missing shard manifest")??;
        if !crate::compiler_receipts::manifest_allowed(
            first.header().entry_type().is_file(),
            first.path_bytes().as_ref() == b"shard-members.json",
            first.size(),
        ) {
            return Err("invalid shard manifest".into());
        }
        let manifest: BTreeMap<String, Value> = serde_json::from_reader(&mut first)?;
        let names = row["members"]
            .as_array()
            .ok_or("missing compiler members")?;
        let indexed = names
            .iter()
            .map(|n| n.as_str().ok_or("invalid member"))
            .collect::<std::result::Result<BTreeSet<_>, _>>()?;
        if indexed.is_empty()
            || indexed.len() != names.len()
            || !indexed
                .iter()
                .copied()
                .eq(manifest.keys().map(String::as_str))
        {
            return Err("wrong compiler archive members".into());
        }
        if let Some(origins) = row.get("origins") {
            let group = field(row, "group")?;
            if !origins.is_object()
                || manifest[*indexed.first().unwrap()]["compiler_assembly"]
                    != json!({"group":group,"origins":origins})
            {
                return Err("wrong compiler archive provenance".into());
            }
        }
        let mut paths = BTreeSet::new();
        for (name, member) in &manifest {
            if !name.split('.').all(|p| {
                !p.is_empty()
                    && p.bytes()
                        .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
            }) {
                return Err("invalid compiler module name".into());
            }
            let files = member["paths"]
                .as_array()
                .filter(|v| !v.is_empty())
                .ok_or("empty compiler file inventory")?;
            let allowed = declared_paths(name, member, kind == Some("combined"), true)?;
            for file in files {
                let path = file.as_str().ok_or("invalid compiler path")?;
                if !archive_owner(allowed.contains(path), paths.insert(path.as_bytes())) {
                    return Err("unsafe or repeated compiler file".into());
                }
            }
        }
        if destination.is_some() {
            request
                .as_mut()
                .ok_or("missing stage request")?
                .verify_outputs = true;
        }
        let verify = request.as_ref().is_some_and(|r| r.verify_outputs);
        let mut traces = BTreeMap::new();
        for entry in entries {
            let mut entry = entry?;
            if !inventory_entry(
                entry.header().entry_type().is_file(),
                paths.remove(entry.path_bytes().as_ref()),
            ) {
                return Err("invalid compiler archive entry".into());
            }
            let size = entry.size();
            let mut stream = (&mut entry).take(size);
            if verify && stream.get_ref().path_bytes().ends_with(b".trace") {
                // Bad output metadata only affects a selected module. Always drain the entry.
                if let Some(outputs) = TraceOutputs::read(&mut stream) {
                    traces.insert(stream.get_ref().path_bytes().into_owned(), outputs);
                }
            }
            std::io::copy(&mut stream, &mut std::io::sink())?;
            if stream.limit() != 0 {
                return Err("truncated compiler archive".into());
            }
        }
        if !paths.is_empty() {
            return Err("missing compiler archive entries".into());
        }
        std::io::copy(&mut tar.into_inner(), &mut std::io::sink())?;
        if let Some((names, root)) = reports {
            let mut files = BTreeMap::new();
            for &name in names {
                // declared_paths already required the report triplet for this member.
                if kind != Some("combined")
                    || manifest.get(name).is_none_or(|m| m["report"] != true)
                {
                    return Err("missing combined report member".into());
                }
                files.insert(
                    name,
                    ["zip", "zip.hash", "zip.trace"]
                        .map(|ext| format!("lean-inspector/modules/{name}.{ext}")),
                );
            }
            stage_selected(&copy, root, &json!({"selected": files}), true)?;
            verify_checkout(&resolved.source)?;
            return Ok(json!({"members":files,"proofs":{}}));
        }
        let result = match request {
            Some(request) => selected_files(&request, &traces, resolved, key, &manifest, digest)?,
            None => json!({"sha256":digest,"members":manifest}),
        };
        if let Some(dest) = destination {
            use rustix::fs::{CWD, RenameFlags, renameat_with};
            let root = stage.0.join("selected");
            stage_selected(&copy, &root, &result, verify)?;
            let modules = crate::compiler_workers::runtime::checked_modules(&resolved.dag)?;
            let mut checks = BackendChecks::default();
            for (name, files) in result["selected"].as_object().ok_or("missing selection")? {
                checks.collect(
                    &root,
                    name,
                    &manifest[name],
                    modules[name]["conditional_backends"] == true,
                    files,
                )?;
            }
            checks.verify(&stage.0)?;
            if restore {
                return install_selected(
                    &dest,
                    &root,
                    result,
                    &manifest,
                    &modules,
                    &resolved.source,
                );
            }
            verify_checkout(&resolved.source)?;
            renameat_with(CWD, &root, CWD, dest, RenameFlags::NOREPLACE)?;
            return Ok(result);
        }
        verify_checkout(&resolved.source)?;
        Ok(result)
    }

    #[derive(serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    pub(crate) struct MemberRequest {
        pub(crate) members: Vec<String>,
        pub(crate) installed: Vec<String>,
        #[serde(default)]
        pub(crate) candidates: bool,
        #[serde(default)]
        pub(crate) fallbacks: bool,
    }

    fn clear_conflicts(dest: &std::path::Path, names: &[String], modules: &Value) -> Result<()> {
        use rustix::fs::{AtFlags, FileType, Mode, OFlags, open, openat, statat, unlinkat};
        use rustix::io::Errno;
        let flags = OFlags::RDONLY | OFlags::CLOEXEC | OFlags::DIRECTORY | OFlags::NOFOLLOW;
        let root = open(dest, flags, Mode::empty())?;
        let mut paths = BTreeSet::new();
        for name in names {
            paths.extend(declared_paths(name, &modules[name], false, false)?);
        }
        // Check all siblings before clearing any. Never traverse a link or remove a directory.
        for remove in [false, true] {
            'file: for path in &paths {
                let mut dir = root.try_clone()?;
                let path = std::path::Path::new(path);
                for part in path.parent().ok_or("missing compiler parent")?.iter() {
                    dir = match openat(&dir, part, flags, Mode::empty()) {
                        Err(Errno::NOENT) => continue 'file,
                        result => result?,
                    };
                }
                let file = path.file_name().ok_or("missing compiler file")?;
                match statat(&dir, file, AtFlags::SYMLINK_NOFOLLOW) {
                    Err(Errno::NOENT) => continue,
                    Ok(s) if FileType::from_raw_mode(s.st_mode) == FileType::RegularFile => (),
                    _ => return Err("unsafe local compiler artifact".into()),
                }
                if remove {
                    unlinkat(&dir, file, AtFlags::empty())?;
                }
            }
        }
        Ok(())
    }

    fn restore_members(args: &[OsString]) -> Result<Option<Value>> {
        let [path, receipts, request] = args else {
            return Err("usage: restore-compiler-members PLAN RECEIPTS REQUEST".into());
        };
        let req: MemberRequest = serde_json::from_slice(&fs::read(request)?)?;
        let plan = archive_plan(path, receipts)?;
        let modules = crate::compiler_workers::runtime::checked_modules(&plan.dag)?;
        apply_restore(&plan, &modules, req)
    }

    pub(crate) fn apply_restore(
        plan: &ArchivePlan,
        modules: &Value,
        req: MemberRequest,
    ) -> Result<Option<Value>> {
        let coherent = plan
            .dag
            .get("coherent")
            .map_or(Some(false), Value::as_bool)
            .ok_or("invalid compiler coherence flag")?;
        if req.fallbacks && !req.candidates {
            return Err("fallback compiler inputs must be candidates".into());
        }
        let owners = if req.fallbacks {
            &plan.fallbacks
        } else {
            &plan.owners
        };
        let mut installed = BTreeSet::new();
        for name in req.installed {
            if modules.get(&name).is_none() || !installed.insert(name) {
                return Err("invalid installed compiler member".into());
            }
        }
        let mut seen = BTreeSet::new();
        let mut groups = BTreeMap::<&str, Vec<String>>::new();
        for name in req.members {
            let key = field(owners, &name)?;
            if modules.get(&name).is_none()
                || !seen.insert(name.clone())
                || plan.rows.get(key).is_none()
            {
                return Err("invalid requested compiler member".into());
            }
            if !installed.contains(&name) {
                groups.entry(key).or_default().push(name);
            }
        }
        let mut restored = BTreeMap::new();
        let mut rebuild = BTreeSet::new();
        let mut skipped = BTreeSet::new();
        let lake = env::current_dir()?.join(".lake");
        let build = lake.join("build");
        let destination = build.clone().into_os_string();
        for (owner, names) in groups {
            let row = &plan.rows[owner];
            if !fs::symlink_metadata(&lake)?.is_dir() {
                return Err("unsafe Lake directory".into());
            }
            let scratch = Scratch::named(&lake, "lean-compiler-download")?;
            check_space(
                &scratch.0,
                row["bytes"]
                    .as_u64()
                    .ok_or("missing compiler archive size")?,
            )?;
            let Some((_, archive)) = worker_archive(row, &scratch)? else {
                match unavailable(coherent, false, req.candidates) {
                    Unavailable::Rebuild => rebuild.extend(names),
                    Unavailable::Skip => skipped.extend(names),
                    Unavailable::Missing => {
                        verify_checkout(&plan.source)?;
                        return Ok(None);
                    }
                    Unavailable::Retry => unreachable!(),
                }
                continue;
            };
            let install = |members| {
                read_archive(
                    plan,
                    owner,
                    &archive,
                    Some(RestoreRequest {
                        members,
                        candidates: req.candidates,
                        lake_seeds: BTreeSet::new(),
                        verify_outputs: true,
                    }),
                    Some((&destination, true)),
                )
            };
            let mut result = install(names)?;
            restored.extend(serde_json::from_value::<BTreeMap<String, Value>>(
                result["restored"].take(),
            )?);
            skipped.extend(serde_json::from_value::<Vec<String>>(
                result["skipped"].take(),
            )?);
            let conflicts: Vec<String> = serde_json::from_value(result["conflicts"].take())?;
            if !conflicts.is_empty() {
                verify_checkout(&plan.source)?;
                clear_conflicts(&build, &conflicts, modules)?;
                match unavailable(coherent, true, req.candidates) {
                    Unavailable::Rebuild => rebuild.extend(conflicts),
                    Unavailable::Retry => {
                        let mut retry = install(conflicts)?;
                        if retry["conflicts"] != json!([]) || retry["skipped"] != json!([]) {
                            return Err("failed to restore pinned compiler artifact".into());
                        }
                        restored.extend(serde_json::from_value::<BTreeMap<String, Value>>(
                            retry["restored"].take(),
                        )?);
                    }
                    _ => unreachable!(),
                }
            }
        }
        installed.extend(restored.keys().cloned());
        verify_checkout(&plan.source)?;
        Ok(Some(
            json!({"installed":installed, "restored":restored, "skipped":skipped, "rebuild":rebuild}),
        ))
    }

    fn snapshot_output(
        root: &std::path::Path,
        private: &std::path::Path,
        path: &str,
    ) -> Result<bool> {
        use rustix::fs::{Mode, OFlags, open, openat};
        use rustix::io::Errno;
        use std::os::unix::fs::MetadataExt;
        let flags = OFlags::RDONLY | OFlags::CLOEXEC | OFlags::NOFOLLOW;
        let mut dir = open(root, flags | OFlags::DIRECTORY, Mode::empty())?;
        let relative = std::path::Path::new(path);
        for part in relative.parent().ok_or("invalid output path")?.iter() {
            dir = match openat(&dir, part, flags | OFlags::DIRECTORY, Mode::empty()) {
                Err(Errno::NOENT) => return Ok(false),
                other => other?,
            };
        }
        let name = relative.file_name().ok_or("invalid output file")?;
        let mut file = match openat(&dir, name, flags | OFlags::NONBLOCK, Mode::empty()) {
            Err(Errno::NOENT) => return Ok(false),
            other => fs::File::from(other?),
        };
        let before = file.metadata()?;
        if !before.is_file() {
            return Err("invalid local compiler output".into());
        }
        let target = private.join(relative);
        fs::create_dir_all(target.parent().ok_or("missing temporary directory")?)?;
        check_space(private, before.len())?;
        let mut output = fs::File::create_new(target)?;
        let copied = std::io::copy(&mut file, &mut output)?;
        let after = fs::symlink_metadata(root.join(relative))?;
        let identity = |m: &fs::Metadata| {
            (
                m.dev(),
                m.ino(),
                m.len(),
                m.mtime(),
                m.mtime_nsec(),
                m.ctime(),
                m.ctime_nsec(),
            )
        };
        if !packable(
            after.is_file(),
            identity(&before) == identity(&after),
            before.len(),
            copied,
        ) {
            return Err("compiler output changed during snapshot".into());
        }
        output.set_permissions(before.permissions())?;
        Ok(true)
    }

    fn pack_manifest(
        root: &std::path::Path,
        scratch: &Scratch,
        modules: &Value,
        members: &[Value],
    ) -> Result<BTreeMap<String, Value>> {
        let private = scratch.0.join("files");
        fs::create_dir(&private)?;
        let mut manifest = BTreeMap::new();
        let mut checks = BackendChecks::default();
        for member in members {
            let name = member.as_str().ok_or("invalid unit member")?;
            if !name.split('.').all(|p| {
                !p.is_empty()
                    && p.bytes()
                        .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
            }) || manifest.contains_key(name)
            {
                return Err("invalid or repeated compiler module".into());
            }
            let module = modules.get(name).ok_or("missing compiler module")?;
            let mut entry = json!({"build":module["build"]});
            if module["plugin_input"] == true {
                entry["plugin_input"] = json!(true);
            }
            if module["extra_builds"]
                .as_array()
                .is_some_and(|v| !v.is_empty())
            {
                entry["extra_builds"] = module["extra_builds"].clone();
            }
            let mut files = BTreeSet::new();
            let mut traces = BTreeMap::new();
            for path in declared_paths(name, &entry, false, false)? {
                if snapshot_output(root, &private, &path)? {
                    if path.ends_with(".trace") {
                        if let Some(trace) =
                            TraceOutputs::read(fs::File::open(private.join(&path))?)
                        {
                            traces.insert(path.as_bytes().to_vec(), trace);
                        }
                    }
                    files.insert(path);
                }
            }
            if !complete_outputs(
                name,
                &entry,
                &files.iter().map(String::as_str).collect(),
                &traces,
            ) {
                return Err(format!("incomplete compiler outputs for {name}").into());
            }
            entry["paths"] = json!(files);
            // Compiler checkpoints verify every ordinary output as well as variants.
            checks.collect(&private, name, &entry, true, &entry["paths"])?;
            manifest.insert(name.to_string(), entry);
        }
        if manifest.is_empty() {
            return Err("empty compiler archive".into());
        }
        checks.verify(&scratch.0)?;
        Ok(manifest)
    }

    fn write_compiler_archive(
        scratch: &Scratch,
        manifest: &BTreeMap<String, Value>,
        key: &str,
        mut sizes: Option<&mut BTreeMap<String, u64>>,
    ) -> Result<PathBuf> {
        use std::io::Write;
        use std::os::unix::fs::PermissionsExt;
        let path = scratch.0.join("outputs.gz");
        let writer = flate2::GzBuilder::new()
            .filename(key)
            .mtime(0)
            .write(fs::File::create_new(&path)?, flate2::Compression::fast());
        let mut tar = tar::Builder::new(writer);
        let header = |size, mode| {
            let mut h = tar::Header::new_gnu();
            h.set_mode(mode);
            h.set_size(size);
            h.set_mtime(0);
            h
        };
        let data = serde_json::to_vec(manifest)?;
        if !crate::compiler_receipts::manifest_allowed(true, true, data.len() as u64) {
            return Err("compiler manifest exceeds limit".into());
        }
        tar.append_data(
            &mut header(data.len() as u64, 0o644),
            "shard-members.json",
            data.as_slice(),
        )?;
        let mut previous = 0;
        if sizes.is_some() {
            tar.get_mut().flush()?;
            previous = tar.get_mut().get_ref().metadata()?.len();
        }
        for (module, entry) in manifest {
            for path in entry["paths"].as_array().ok_or("missing paths")? {
                let name = path.as_str().ok_or("invalid file name")?;
                let file = fs::File::open(scratch.0.join("files").join(name))?;
                let info = file.metadata()?;
                tar.append_data(
                    &mut header(info.len(), info.permissions().mode() & 0o777),
                    name,
                    file,
                )?;
            }
            if let Some(sizes) = sizes.as_deref_mut() {
                tar.get_mut().flush()?;
                let current = tar.get_mut().get_ref().metadata()?.len();
                sizes.insert(
                    module.clone(),
                    current
                        .checked_sub(previous)
                        .ok_or("compiler archive shrank")?,
                );
                previous = current;
            }
        }
        tar.into_inner()?.finish()?;
        Ok(path)
    }

    fn pack_unit(args: &[OsString], publish: bool) -> Result<Value> {
        let (path,receipts,key,dest) = match (publish,args) {
            (true,[path,receipts,key]) => {
                crate::module_publication::runtime::check_compiler_worker()?;
                (path,receipts,key,None)
            }
            (false,[path,receipts,key,dest]) => (path,receipts,key,Some(std::path::absolute(dest)?)),
            _ => return Err("expected pack-compiler-unit PLAN RECEIPTS UNIT DESTINATION or publish-compiler-unit PLAN RECEIPTS UNIT".into()),
        };
        let (source, plan) = checked_compiler_plan(path)?;
        let key = key.to_str().ok_or("invalid compiler unit")?;
        let row = crate::compiler_receipts::runtime::pending_unit(
            &plan,
            &serde_json::from_slice(&fs::read(receipts)?)?,
            key,
        )?;
        let modules = crate::compiler_workers::runtime::checked_modules(&plan["compiler_dag"])?;
        save_unit(&source, &plan, &modules, row, key, dest, |_, _, _| Ok(()))
    }

    pub(crate) fn save_unit(
        source: &str,
        plan: &Value,
        modules: &Value,
        mut row: Value,
        key: &str,
        dest: Option<PathBuf>,
        before_save: impl FnOnce(
            &std::path::Path,
            &std::path::Path,
            &BTreeMap<String, Value>,
        ) -> Result<()>,
    ) -> Result<Value> {
        if dest
            .as_ref()
            .map(|p| p.try_exists())
            .transpose()?
            .unwrap_or(false)
            || !fs::symlink_metadata(".lake")?.is_dir()
        {
            return Err("occupied destination or invalid Lake directory".into());
        }
        let parent = match &dest {
            Some(path) => path.parent().ok_or("missing archive parent")?.to_path_buf(),
            None => env::current_dir()?.join(".lake"),
        };
        let scratch = Scratch::named(&parent, "lean-compiler-pack")?;
        let root = env::current_dir()?.join(".lake/build");
        let manifest = pack_manifest(
            &root,
            &scratch,
            modules,
            row["members"].as_array().ok_or("missing unit members")?,
        )?;
        let archive = write_compiler_archive(&scratch, &manifest, key, None)?;
        let mut digest = Sha256::new();
        let bytes = std::io::copy(&mut fs::File::open(&archive)?, &mut digest)?;
        row["bytes"] = json!(bytes);
        row["sha256"] = json!(format!("{:x}", digest.finalize()));
        row["version"] = plan["version"].clone();
        verify_checkout(source)?;
        before_save(&root, &scratch.0.join("files"), &manifest)?;
        if let Some(dest) = dest {
            fs::hard_link(archive, dest)?;
        } else {
            let id = row["cache_id"].as_str().unwrap_or(key);
            checked(
                Command::new("node")
                    .args([
                        ".github/actions/lean-cache-shards/run.mjs",
                        "compiler-cache-put",
                        "unit",
                        id,
                        field(&row, "sha256")?,
                        &bytes.to_string(),
                    ])
                    .arg(archive)
                    .output()?,
            )?;
            row["version"] = json!("actions-cache");
        }
        Ok(row)
    }

    struct ShardPublisher {
        source: String,
        version: String,
        lane: usize,
        count: usize,
        stager: PathBuf,
    }

    impl ShardPublisher {
        fn new(plan: &Value, group: &str, lane: &OsString) -> Result<Self> {
            crate::module_publication::runtime::check_compiler_worker()?;
            let lane = lane.to_str().ok_or("invalid lane")?.parse::<usize>()?;
            let lanes = plan["lanes"].as_array().ok_or("missing compiler lanes")?;
            let mut owners = Vec::new();
            for (index, names) in lanes.iter().enumerate() {
                for name in names.as_array().ok_or("invalid lane")? {
                    if name == group {
                        owners.push(index);
                    }
                }
            }
            if !owns_shard(lane, lanes.len(), owners.contains(&lane), owners.len() == 1) {
                return Err("compiler shard not assigned to this lane".into());
            }
            let stager = PathBuf::from(
                env::var_os("TRURETURING_COMPILER_SHARD_STAGER")
                    .ok_or("missing protected shard stager")?,
            );
            if !stager.is_absolute() || !stager.is_file() {
                return Err("invalid compiler shard stager".into());
            }
            Ok(Self {
                source: field(plan, "source")?.into(),
                version: field(plan, "version")?.into(),
                lane,
                count: lanes.len(),
                stager,
            })
        }

        fn stage(
            &self,
            name: &str,
            path: &std::path::Path,
            digest: &str,
            bytes: u64,
        ) -> Result<String> {
            if !verified_payload(path, bytes, digest)? {
                return Err("local compiler asset changed".into());
            }
            let matches = |v: &Value| {
                v["name"] == name
                    && identifier(v).is_ok()
                    && v["state"] == "uploaded"
                    && v["size"] == bytes
                    && v["digest"] == format!("sha256:{digest}")
            };
            // The planner owns part one. Each lane can create only its own overflow parts.
            let extra = (2 + self.lane..10_000_000).step_by(self.count).take(9998);
            for part in std::iter::once(1).chain(extra) {
                let tag = if part == 1 {
                    self.version.clone()
                } else {
                    format!("{}-part-{part}", self.version)
                };
                let endpoint = format!("releases/tags/{tag}");
                let release = match optional(&endpoint)? {
                    Some(r) => r,
                    None if part == 1 => return Err("missing planner release".into()),
                    None => create_release(&tag, &self.source, false)?,
                };
                check_source(&release, &tag, &self.source)?;
                let catalog = assets(&release)?;
                let existing = catalog.get(name);
                if occupied_part(
                    existing.is_some(),
                    existing.is_some_and(|v| v["state"] == "starter"),
                    catalog.len(),
                ) {
                    continue;
                }
                if let Some(row) = existing {
                    if matches(row) {
                        return Ok(tag);
                    }
                    return Err(format!("immutable compiler asset conflict: {name}").into());
                }
                let id = identifier(&release)?;
                let out = Command::new(&self.stager)
                    .args(["stage-release-asset", REPO, &id.to_string(), name, digest])
                    .arg(path)
                    .output()?;
                if out.status.success() {
                    if matches(&serde_json::from_slice(&out.stdout)?) {
                        return Ok(tag);
                    }
                    return Err("unexpected compiler asset receipt".into());
                }
                // A concurrent worker may have filled the last slot during this upload.
                let refreshed = get(&endpoint)?;
                if !regular(&refreshed, &tag) || identifier(&refreshed)? != id {
                    return Err("compiler release changed during upload".into());
                }
                let catalog = assets(&refreshed)?;
                let current = catalog.get(name);
                if current.is_some_and(|v| matches(v)) {
                    return Ok(tag);
                }
                if !occupied_part(
                    current.is_some(),
                    current.is_some_and(|v| v["state"] == "starter"),
                    catalog.len(),
                ) {
                    checked(out)?;
                    return Err("unconfirmed compiler upload".into());
                }
            }
            Err("compiler release capacity exhausted".into())
        }

        fn publish(
            &self,
            group: &str,
            parent: &Value,
            dir: &std::path::Path,
            rows: &mut BTreeMap<String, Value>,
        ) -> Result<()> {
            use crate::staged_compiler::runtime::{fingerprint, wire_json};
            if rows.len() > 1 {
                let fp = field(parent, "fingerprint")?;
                let assembly = field(parent, "assembly")?;
                let layout = rows
                    .iter()
                    .map(|(name, row)| (name, &row["members"]))
                    .collect::<BTreeMap<_, _>>();
                let data = wire_json(
                    &json!({"group":group,"fingerprint":fp,"assembly":assembly,"layout":layout}),
                )?;
                if data.len() as u64 > LIMIT {
                    return Err("oversized compiler split".into());
                }
                let name = format!("split-{}.json", fingerprint(&json!([group, fp, assembly]))?);
                let path = dir.join(&name);
                fs::write(&path, &data)?;
                self.stage(&name, &path, &sha(data.as_bytes()), data.len() as u64)?;
            }
            for (name, row) in rows {
                let path = dir.join(format!("{name}.tar.gz"));
                let digest = field(row, "sha256")?;
                let bytes = row["bytes"].as_u64().ok_or("missing compiler shard size")?;
                let tag = self.stage(field(row, "asset")?, &path, digest, bytes)?;
                cache_module(field(row, "key")?, digest, &path);
                row["version"] = json!(tag);
                row.as_object_mut()
                    .ok_or("invalid shard row")?
                    .remove("split_required");
            }
            Ok(())
        }
    }

    fn pack_physical(args: &[OsString]) -> Result<Value> {
        let [command, path, receipts, group, destination] = args else {
            return Err("expected shard command PLAN RECEIPTS GROUP DESTINATION or publish-compiler-shards PLAN RECEIPTS GROUP LANE".into());
        };
        let group = group.to_str().ok_or("invalid compiler group")?;
        let (source, plan) = checked_compiler_plan(path)?;
        let received = crate::compiler_receipts::runtime::checked(
            &plan,
            &serde_json::from_slice(&fs::read(receipts)?)?,
        )?;
        let modules = crate::compiler_workers::runtime::checked_modules(&plan["compiler_dag"])?;
        let publisher = if command == "publish-compiler-shards" {
            Some(ShardPublisher::new(&plan, group, destination)?)
        } else {
            None
        };
        let dest = if publisher.is_some() {
            env::current_dir()?.join(".lake")
        } else {
            std::path::absolute(destination)?
        };
        pack_group(
            &source,
            plan,
            &received,
            &modules,
            group,
            dest,
            command != "pack-compiler-shard",
            publisher,
        )
    }

    pub(crate) fn publish_group(
        plan: &Value,
        received: &Value,
        modules: &Value,
        group: &str,
        lane: &OsString,
    ) -> Result<Value> {
        let publisher = ShardPublisher::new(plan, group, lane)?;
        pack_group(
            field(plan, "source")?,
            plan.clone(),
            received,
            modules,
            group,
            env::current_dir()?.join(".lake"),
            true,
            Some(publisher),
        )
    }

    fn pack_group(
        source: &str,
        mut plan: Value,
        received: &Value,
        modules: &Value,
        group: &str,
        dest: PathBuf,
        measure: bool,
        publisher: Option<ShardPublisher>,
    ) -> Result<Value> {
        use crate::compiler_receipts::runtime::{
            Physical, Selected, assembly_rows, origin, physical_row,
        };
        let capacity = plan["capacity"]
            .as_u64()
            .filter(|n| *n > 0)
            .ok_or("invalid compiler capacity")?;
        if plan["compiler_dag"]["coherent"] != true
            || plan["inherited"].get(group).is_some()
            || (publisher.is_none() && dest.try_exists()?)
            || !fs::symlink_metadata(".lake")?.is_dir()
        {
            return Err("expected new coherent compiler shard and vacant destination".into());
        }
        let row = plan["shards"]
            .get(group)
            .ok_or("unknown compiler group")?
            .clone();
        let members = row["members"]
            .as_array()
            .ok_or("missing compiler members")?;
        let mut selected = Selected::new();
        let mut owners = BTreeMap::new();
        let names = members
            .iter()
            .map(|v| v.as_str().ok_or("invalid member"))
            .collect::<std::result::Result<BTreeSet<_>, _>>()?;
        if names.len() != members.len() || names.is_empty() || row["artifact_kind"] != "compiler" {
            return Err("invalid physical compiler members".into());
        }
        for (key, unit) in plan["compiler_dag"]["units"]
            .as_object()
            .ok_or("missing compiler units")?
        {
            let unit_members = unit["members"].as_array().ok_or("missing unit members")?;
            if !unit_members
                .iter()
                .any(|name| name.as_str().is_some_and(|n| names.contains(n)))
            {
                continue;
            }
            let receipt = &received[key];
            let id = field(receipt, "cache_id")?;
            let sha = field(receipt, "sha256")?;
            selected.insert(key.clone(), (id.to_owned(), sha.to_owned()));
            for name in unit_members {
                owners.insert(
                    name.as_str().ok_or("invalid compiler member")?.to_owned(),
                    key.clone(),
                );
            }
        }
        let planned = physical_row(&plan, group, &row["members"])?;
        if planned["fingerprint"] != row["fingerprint"] || planned["key"] != row["key"] {
            return Err("compiler shard differs from planned input keys".into());
        }
        let mut reserved = plan["shards"]
            .as_object()
            .ok_or("missing shards")?
            .keys()
            .cloned()
            .collect::<BTreeSet<_>>();
        reserved.remove(group);
        let parent = if publisher.is_some() {
            dest.as_path()
        } else {
            dest.parent().ok_or("missing shard parent")?
        };
        let scratch = Scratch::named(parent, "lean-compiler-shard")?;
        let root = env::current_dir()?.join(".lake/build");
        // Reuse one validated snapshot even when a child overflows again.
        let snapshot = pack_manifest(&root, &scratch, &modules, members)?;
        let staging = scratch.0.join("archives");
        fs::create_dir(&staging)?;
        let mut outputs = BTreeMap::new();
        let mut original = None;
        let mut pending = vec![(group.to_owned(), row)];
        while let Some((name, shard)) = pending.pop() {
            if plan["inherited"].get(&name).is_some() || reserved.contains(&name) {
                return Err("colliding measured compiler shard".into());
            }
            let mut origins = BTreeMap::new();
            let mut manifest = BTreeMap::new();
            for member in shard["members"].as_array().ok_or("missing members")? {
                let module = member.as_str().ok_or("invalid compiler member")?;
                manifest.insert(
                    module.to_owned(),
                    snapshot
                        .get(module)
                        .ok_or("unknown measured member")?
                        .clone(),
                );
                if let Some(unit) = owners.get(module) {
                    let receipt = &received[unit];
                    origins.insert(
                        unit,
                        json!([receipt["cache_id"], receipt["sha256"], receipt["bytes"]]),
                    );
                }
            }
            let assembly = json!({"group":name,"origins":origins});
            manifest.first_entry().ok_or("empty shard")?.get_mut()["compiler_assembly"] =
                assembly.clone();
            let mut expected = assembly;
            expected["members"] = shard["members"].clone();
            plan["shards"] = json!({(name.clone()):shard});
            let rows = assembly_rows(&plan, &selected, false)?;
            let mut output = rows[&name].clone();
            if original.is_none() {
                if shard.get("assembly").is_some()
                    && (shard["assembly"] != output["assembly"]
                        || shard["asset"] != output["asset"])
                {
                    return Err("compiler shard assembly differs from selected outputs".into());
                }
                original = Some(output.clone());
            }
            let fp = field(&output, "fingerprint")?;
            let mut sizes = BTreeMap::new();
            let archive = write_compiler_archive(&scratch, &manifest, fp, Some(&mut sizes))?;
            let observed = origin(fs::File::open(&archive)?)?;
            if observed != expected {
                return Err("physical compiler origins changed during packing".into());
            }
            Physical::default().add(&plan, &observed, field(&output, "asset")?)?;
            let bytes = fs::metadata(&archive)?.len();
            let split = crate::shard_plan::split_required(manifest.len(), bytes, capacity);
            if split && measure {
                fs::remove_file(archive)?;
                for (child, members) in
                    crate::shard_plan::runtime::measured_children(&name, sizes, capacity)?
                {
                    let child_row = physical_row(&plan, &child, &json!(members))?;
                    pending.push((child, child_row));
                }
                continue;
            }
            let mut digest = Sha256::new();
            if std::io::copy(&mut fs::File::open(&archive)?, &mut digest)? != bytes {
                return Err("compiler archive changed during packing".into());
            }
            output["bytes"] = json!(bytes);
            output["sha256"] = json!(format!("{:x}", digest.finalize()));
            output["module_sizes"] = json!(sizes);
            output["split_required"] = json!(split);
            if !measure {
                verify_checkout(&source)?;
                fs::hard_link(archive, dest)?;
                return Ok(output);
            }
            reserved.insert(name.clone());
            fs::hard_link(&archive, staging.join(format!("{name}.tar.gz")))?;
            fs::remove_file(archive)?;
            outputs.insert(name, output);
        }
        use rustix::fs::{CWD, RenameFlags, renameat_with};
        verify_checkout(&source)?;
        if let Some(publisher) = publisher {
            publisher.publish(
                group,
                &original.ok_or("missing planned group")?,
                &staging,
                &mut outputs,
            )?;
            return Ok(json!(outputs));
        }
        renameat_with(CWD, &staging, CWD, dest, RenameFlags::NOREPLACE)?;
        Ok(json!(outputs))
    }

    pub fn pack_shard_command(args: &[OsString]) -> ExitCode {
        match pack_physical(args) {
            Ok(row) => {
                println!("{row}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("{e}");
                ExitCode::FAILURE
            }
        }
    }

    pub fn pack_unit_command(args: &[OsString], publish: bool) -> ExitCode {
        match pack_unit(args, publish) {
            Ok(v) => {
                println!("{v}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("{e}");
                ExitCode::FAILURE
            }
        }
    }

    pub fn restore_command(args: &[OsString]) -> ExitCode {
        match restore_members(args) {
            Ok(Some(v)) => {
                println!("{v}");
                ExitCode::SUCCESS
            }
            Ok(None) => ExitCode::from(4),
            Err(e) => {
                eprintln!("{e}");
                ExitCode::FAILURE
            }
        }
    }

    pub fn inventory_command(
        args: &[OsString],
        request: Option<&OsString>,
        destination: Option<(&OsString, bool)>,
    ) -> ExitCode {
        match inventory_archive(args, request, destination) {
            Ok(v) => {
                println!("{v}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("{e}");
                ExitCode::FAILURE
            }
        }
    }

    fn download(args: &[OsString]) -> Result<ExitCode> {
        let [path, receipts, key, dest] = args else {
            return Err("usage: fetch-compiler-archive PLAN RECEIPTS OWNER DESTINATION".into());
        };
        let resolved = archive_plan(path, receipts)?;
        let row = resolved
            .rows
            .get(key.to_str().ok_or("invalid archive owner")?)
            .ok_or("unknown archive owner")?;
        let dest = std::path::absolute(dest)?;
        if dest.try_exists()? {
            return Err("compiler archive destination exists".into());
        }
        let parent = dest.parent().ok_or("missing compiler archive directory")?;
        let scratch = Scratch::in_directory(parent)?;
        let result = worker_archive(row, &scratch)?;
        verify_checkout(&resolved.source)?;
        let Some((transport, payload)) = result else {
            return Ok(ExitCode::from(4));
        };
        // Keep publication atomic and never replace an existing destination.
        fs::hard_link(payload, dest)?;
        println!(
            "{}",
            json!({"source":transport,"sha256":row["sha256"],"bytes":row["bytes"]})
        );
        Ok(ExitCode::SUCCESS)
    }

    pub fn fetch_command(args: &[OsString]) -> ExitCode {
        match download(args) {
            Ok(code) => code,
            Err(e) => {
                eprintln!("{e}");
                ExitCode::FAILURE
            }
        }
    }

    pub(crate) fn coherent_units(
        plan: &mut Value,
        entries: &Value,
        parts: &mut Vec<Value>,
    ) -> Result<crate::compiler_receipts::runtime::Selected> {
        use crate::compiler_receipts::runtime::{Physical, inventory, origin, select};
        plan["source_only"] = json!(true);
        let count = plan["compiler_dag"]["units"]
            .as_object()
            .ok_or("missing compiler units")?
            .len();
        let cache = inventory(entries)?;
        let mut physical = Physical::default();
        let mut selected = select(plan, &cache, &physical)?;
        if selected.len() != count {
            let mut origins = BTreeMap::new();
            for tag in candidate_tags(plan, false)? {
                let Some(release) = optional(&format!("releases/tags/{tag}"))? else {
                    continue;
                };
                if release["tag_name"] != tag || release["draft"] != false {
                    return Err("unexpected checkpoint release".into());
                }
                for (name, asset) in assets(&release)? {
                    if !name.starts_with("compiler-shard-") || asset["state"] != "uploaded" {
                        continue;
                    }
                    let raw = field(asset, "digest")?;
                    let sha = raw.strip_prefix("sha256:").unwrap_or(raw);
                    let size = asset["size"].as_u64().unwrap_or(0);
                    if !receipt_metadata(true, size, sha.as_bytes()) {
                        return Err("invalid physical compiler checkpoint address".into());
                    }
                    let manifest = match origins.entry(sha.to_owned()) {
                        std::collections::btree_map::Entry::Occupied(e) => e.into_mut(),
                        std::collections::btree_map::Entry::Vacant(e) => {
                            e.insert(origin(AssetRange {
                                id: identifier(asset)?,
                                size: size.min(LIMIT),
                                offset: 0,
                                next: 32768,
                                bytes: std::io::Cursor::default(),
                            })?)
                        }
                    };
                    let mut row = physical.add(plan, manifest, name)?;
                    row["sha256"] = json!(sha);
                    row["bytes"] = json!(size);
                    row["version"] = json!(tag);
                    parts.push(row);
                }
            }
            selected = select(plan, &cache, &physical)?;
        }
        Ok(selected)
    }

    pub(crate) fn unit_entries(plan: &Value) -> Result<Value> {
        if plan["compiler_dag"]["units"]
            .as_object()
            .ok_or("missing compiler units")?
            .is_empty()
        {
            return Ok(json!([]));
        }
        compiler_inventory("unit")
    }

    fn historical_units(plan: &Value, entries: &Value) -> Result<Value> {
        use crate::compiler_receipts::runtime::{inventory, unit_row};
        let units = plan["compiler_dag"]["units"]
            .as_object()
            .ok_or("missing compiler units")?;
        inventory(entries)?;
        let mut rows = serde_json::Map::new();
        for entry in entries.as_array().ok_or("missing unit inventory")? {
            let key = field(entry, "id")?;
            if let Some(unit) = units.get(key) {
                if rows.contains_key(key) {
                    continue;
                }
                let mut row = unit_row(key, unit)?;
                row["version"] = json!("actions-cache");
                row["sha256"] = entry["sha256"].clone();
                row["bytes"] = entry["bytes"].clone();
                rows.insert(key.into(), row);
            }
        }
        let mut historical = BTreeMap::new();
        for (key, unit) in units {
            if !rows.contains_key(key) && unit.get("part").is_some() {
                historical.insert(
                    (
                        unit["part"].as_u64().ok_or("invalid compiler part")?,
                        field(unit, "asset")?,
                    ),
                    key,
                );
            }
        }
        if !historical.is_empty() {
            let query = json!({"version":plan["version"],"source_only":true});
            for tag in all_candidate_tags(&query, false)? {
                let Some((_, part)) = tag.split_once("-part-") else {
                    continue;
                };
                let part = part.parse::<u64>()?;
                let Some(release) = optional(&format!("releases/tags/{tag}"))? else {
                    continue;
                };
                if release["tag_name"] != tag || release["draft"] != false {
                    return Err("unexpected compiler part".into());
                }
                for (name, asset) in assets(&release)? {
                    let sha = asset["digest"].as_str().unwrap_or_default();
                    let sha = sha.strip_prefix("sha256:").unwrap_or(sha);
                    if !receipt_metadata(
                        asset["state"] == "uploaded",
                        asset["size"].as_u64().unwrap_or(0),
                        sha.as_bytes(),
                    ) {
                        continue;
                    }
                    // Older workers reserved up to seven overflow parts per address.
                    for reserved in part.saturating_sub(7)..=part {
                        if let Some(&key) = historical.get(&(reserved, name)) {
                            if rows.contains_key(key) {
                                continue;
                            }
                            let mut row = unit_row(key, &units[key])?;
                            row["version"] = json!(tag);
                            row["sha256"] = json!(sha);
                            row["bytes"] = asset["size"].clone();
                            rows.insert(key.clone(), row);
                        }
                    }
                }
            }
        }
        Ok(Value::Object(rows))
    }

    pub(crate) fn checked_compiler_plan(path: &std::ffi::OsStr) -> Result<(String, Value)> {
        let plan: Value = serde_json::from_slice(&fs::read(path)?)?;
        let source = field(&plan, "source")?.to_owned();
        if !commit_id(source.as_bytes())
            || plan["kind"] != "compiler"
            || plan["schema"] != "lean-module-shards-v1"
            || plan["version"] != format!("lean-modules-{source}")
        {
            return Err("invalid compiler receipt plan".into());
        }
        verify_checkout(&source)?;
        Ok((source, plan))
    }

    fn receipt_bytes(path: &std::ffi::OsStr) -> Result<Vec<u8>> {
        let (source, mut plan) = checked_compiler_plan(path)?;
        let result = if plan.get("compiler_dag").is_none()
            || (plan["compiler_dag"].is_object() && plan["compiler_dag"].get("units").is_none())
        {
            json!({})
        } else {
            let entries = unit_entries(&plan)?;
            if plan["compiler_dag"]["coherent"] == true {
                let mut parts = Vec::new();
                let selected = coherent_units(&mut plan, &entries, &mut parts)?;
                crate::compiler_receipts::runtime::complete_rows(
                    &plan, &selected, &entries, &parts,
                )?
            } else {
                historical_units(&plan, &entries)?
            }
        };
        verify_checkout(&source)?;
        Ok(serde_json::to_vec(&result)?)
    }

    pub fn receipt_command(path: &std::ffi::OsStr) -> ExitCode {
        use std::io::Write;
        match receipt_bytes(path).and_then(|data| Ok(std::io::stdout().lock().write_all(&data)?)) {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => {
                eprintln!("{e}");
                ExitCode::FAILURE
            }
        }
    }

    fn coherent_layout(plan: &mut Value) -> Result<()> {
        use crate::compiler_receipts::runtime::assembled;
        let entries = unit_entries(plan)?;
        let selected = coherent_units(plan, &entries, &mut Vec::new())?;

        // Split records are addressed by the pre-split assembly. Child shards
        // need fresh identities over their own selected members.
        let prepared = assembled(plan, &selected)?;
        let original = plan["shards"].take();
        plan["shards"] = prepared;
        if plan["shards"]
            .as_object()
            .is_some_and(|rows| !rows.is_empty())
        {
            let splits = load_splits(plan)?;
            if !splits.is_empty() {
                plan["shards"] = original;
                expand(plan, splits)?;
                plan["shards"] = assembled(plan, &selected)?;
            }
        }
        Ok(())
    }

    fn resolve_index(mut plan: Value, report: bool) -> Result<Vec<u8>> {
        use crate::staged_compiler::runtime::{assemble, matches_plan};
        if plan["historical_index"] == true {
            return Err("historical compiler index unavailable".into());
        }
        let inherited = plan["inherited"]
            .as_object()
            .ok_or("missing inherited receipts")?;
        if plan["compiler_dag"]["coherent"] == true {
            if report {
                return Err("unexpected compiler dependencies in report plan".into());
            }
            coherent_layout(&mut plan)?;
        } else if !report
            && plan["shards"]
                .as_object()
                .ok_or("invalid planned shards")?
                .keys()
                .any(|k| !inherited.contains_key(k))
        {
            let splits = load_splits(&plan)?;
            expand(&mut plan, splits)?;
        }
        let mut lookup = plan.clone();
        lookup["shards"]
            .as_object_mut()
            .ok_or("invalid planned shards")?
            .retain(|name, shard| {
                !plan["inherited"]
                    .get(name)
                    .is_some_and(|row| matches_plan(row, shard, report))
            });
        let rows = if lookup["shards"].as_object().unwrap().is_empty() {
            json!({})
        } else {
            recover_rows(&lookup)?
        };
        assemble(&plan, &rows)
    }

    pub(crate) fn verify_checkout(source: &str) -> Result<()> {
        let root = std::path::Path::new(".");
        let status =
            crate::input_status(root, crate::git).map_err(|_| "cannot inspect compiler inputs")?;
        let head = crate::git(root, &["rev-parse", "--verify", "HEAD"], &[])
            .map_err(|_| "cannot resolve compiler checkout")?;
        if !crate::publication_policy::clean_checkout(
            source.as_bytes(),
            head.as_bytes(),
            status.as_bytes(),
        ) {
            return Err("compiler inputs differ from the checked-out commit".into());
        }
        Ok(())
    }

    fn replay() -> Result<ExitCode> {
        use std::io::Write;
        crate::module_publication::runtime::admit_compiler_plan()?;
        if env::var("GITHUB_REPOSITORY")? != REPO {
            return Err("unexpected compiler repository".into());
        }
        let head = String::from_utf8(checked(
            Command::new("git").args(["rev-parse", "HEAD"]).output()?,
        )?)?;
        let source = head.trim();
        if !commit_id(source.as_bytes()) {
            return Err("invalid compiler checkout".into());
        }
        verify_checkout(source)?;
        let tag = format!("lean-modules-{source}");
        let Some(release) = optional(&format!("releases/tags/{tag}"))? else {
            return Ok(ExitCode::from(3));
        };
        check_source(&release, &tag, source)?;
        let catalog = assets(&release)?;
        let asset = catalog.get("compiler-plan-v2.json").copied();
        if missing_plan(
            asset.is_some(),
            asset.is_some_and(|a| a["state"] == "starter"),
            asset.and_then(|a| a["size"].as_u64()).unwrap_or(u64::MAX),
        ) {
            return Ok(ExitCode::from(3));
        }
        let data = read_bytes(asset.ok_or("missing compiler plan")?)?;
        let plan: Value = serde_json::from_slice(&data)?;
        if !saved_plan(
            plan["kind"] == "compiler",
            plan["schema"] == "lean-module-shards-v1",
            plan["version"] == tag,
            source.as_bytes(),
            field(&plan, "source")?.as_bytes(),
        ) {
            return Err("saved compiler plan differs from pinned source".into());
        }
        let lanes = plan["lanes"].as_array().ok_or("invalid saved lanes")?;
        plan["shards"].as_object().ok_or("invalid saved shards")?;
        verify_checkout(source)?;
        std::io::stdout().lock().write_all(&data)?;
        if let Some(output) = env::var_os("GITHUB_OUTPUT").filter(|s| !s.is_empty()) {
            let mut file = fs::OpenOptions::new()
                .append(true)
                .create(true)
                .open(output)?;
            writeln!(
                file,
                "matrix={{\"lane\": []}}\nhas_work={}",
                !lanes.is_empty()
            )?;
        }
        Ok(ExitCode::SUCCESS)
    }

    pub fn replay_compiler_plan() -> ExitCode {
        replay().unwrap_or_else(|err| {
            eprintln!("{err}");
            ExitCode::FAILURE
        })
    }

    pub(crate) fn report_source() -> Result<String> {
        publication_source(true)
    }

    pub(crate) fn publication_source(report: bool) -> Result<String> {
        if !writer(
            env::var("GITHUB_REPOSITORY")?.as_bytes(),
            check_publisher(report).is_ok(),
        ) {
            return Err("unexpected module publisher".into());
        }
        let head = String::from_utf8(checked(
            Command::new("git")
                .args(["rev-parse", "--verify", "HEAD"])
                .output()?,
        )?)?;
        let source = head.trim_end();
        verify_checkout(source)?;
        Ok(source.to_owned())
    }

    pub(crate) fn store_compiler_metadata(
        plan: &Value,
        layout: Option<&[u8]>,
        data: &[u8],
    ) -> Result<()> {
        let tag = field(plan, "version")?;
        let source = field(plan, "source")?;
        verify_checkout(source)?;
        let release = match optional(&format!("releases/tags/{tag}"))? {
            Some(release) => release,
            None if layout.is_some() => create_release(tag, source, false)?,
            None => return Err("missing compiler publication".into()),
        };
        check_source(&release, tag, source)?;
        let catalog = assets(&release)?;
        if layout.is_none() {
            if let Some(index) = catalog.get(FINAL).filter(|a| a["state"] == "uploaded") {
                let saved: Value = serde_json::from_slice(&read_bytes(index)?)?;
                check_index_identity(&saved, tag, source, "compiler")?;
            } else {
                let asset = catalog
                    .get("publication-layout.json")
                    .ok_or("missing prior compiler coordinates")?;
                let saved: Value = serde_json::from_slice(&read_bytes(asset)?)?;
                validate_layout(&saved, plan, tag)?;
                if saved["capacity"] != plan["capacity"]
                    || saved["base_version"] != plan["base_version"]
                {
                    return Err("compiler checkpoint coordinates changed".into());
                }
            }
        }
        for (name, bytes) in [
            ("publication-layout.json", layout),
            ("compiler-plan-v2.json", Some(data)),
        ] {
            let Some(bytes) = bytes else { continue };
            verify_checkout(source)?;
            let digest = format!("sha256:{}", sha(bytes));
            let stored = store_index(&release, tag, name, bytes, &digest)?;
            if !equal_bytes(&read_bytes(&stored)?, bytes) {
                return Err("stored compiler metadata differs from plan".into());
            }
            check_source(&release, tag, source)?;
        }
        verify_checkout(source)
    }

    pub(crate) fn publish_report_layout(plan: &Value, layout: &Value) -> Result<()> {
        let tag = field(plan, "version")?;
        let source = field(plan, "source")?;
        let protected = writer(
            env::var("GITHUB_REPOSITORY")?.as_bytes(),
            check_publisher(true).is_ok(),
        );
        let head = String::from_utf8(checked(
            Command::new("git")
                .args(["rev-parse", "--verify", "HEAD"])
                .output()?,
        )?)?;
        let authorized = stage_allowed(
            protected,
            addressed_tag(tag.as_bytes(), source.as_bytes(), true),
            head.trim_end().as_bytes(),
            source.as_bytes(),
        );
        if !report_plan_allowed(
            authorized,
            plan["kind"] == "report" && plan["schema"] == "lean-module-shards-v1",
            plan["source_only"] == true,
            plan["compiler_version"] == format!("lean-modules-{source}"),
            layout.is_null()
                || (layout["base_version"] == plan["base_version"]
                    && layout["capacity"] == plan["capacity"]
                    && validate_layout(layout, plan, tag).is_ok()),
        ) {
            return Err("invalid report publisher, checkout or layout".into());
        }
        // Finished publications and validated checkpoints already own their coordinates.
        if layout.is_null() {
            return Ok(());
        }
        let data = crate::staged_compiler::runtime::wire_json(layout)?.into_bytes();
        if data.len() as u64 > LIMIT {
            return Err("invalid report layout size".into());
        }
        let release = match optional(&format!("releases/tags/{tag}"))? {
            Some(release) => release,
            None => create_release(tag, source, true)?,
        };
        check_source(&release, tag, source)?;
        let digest = format!("sha256:{}", sha(&data));
        let stored = store_index(&release, tag, "publication-layout.json", &data, &digest)?;
        if !equal_bytes(&read_bytes(&stored)?, &data) {
            return Err("stored report layout differs from plan".into());
        }
        check_source(&release, tag, source)
    }

    fn stage_bytes(args: &[OsString]) -> Result<Vec<u8>> {
        use crate::staged_compiler::runtime::{assemble, check_plan};
        use std::io::Write;
        let (plan_path, partials) = match args {
            [path] => (path, None),
            [path, receipts] => (path, Some(receipts)),
            _ => return Err("usage: stage-module-index PLAN [PARTIALS]".into()),
        };
        let plan: Value = serde_json::from_slice(&fs::read(plan_path)?)?;
        let report = match field(&plan, "kind")? {
            "compiler" => false,
            "report" => true,
            _ => return Err("invalid publication kind".into()),
        };
        let tag = field(&plan, "version")?;
        let source = field(&plan, "source")?;
        let protected = writer(
            env::var("GITHUB_REPOSITORY")?.as_bytes(),
            check_publisher(report).is_ok(),
        );
        let head = String::from_utf8(checked(
            Command::new("git").args(["rev-parse", "HEAD"]).output()?,
        )?)?;
        if plan["schema"] != "lean-module-shards-v1"
            || !stage_allowed(
                protected,
                addressed_tag(tag.as_bytes(), source.as_bytes(), report),
                head.trim_end().as_bytes(),
                source.as_bytes(),
            )
        {
            return Err("invalid publisher or checkout for staging".into());
        }
        let prior = optional(&format!("releases/tags/{tag}"))?;
        if let Some(r) = &prior {
            check_source(r, tag, source)?;
        }
        let existing = match &prior {
            None => None,
            Some(r) => {
                let catalog = assets(r)?;
                [CANDIDATE, FINAL]
                    .into_iter()
                    .filter_map(|n| catalog.get(n))
                    .find(|v| v["state"] == "uploaded")
                    .copied()
            }
        };
        let bytes = match existing {
            Some(asset) => read_bytes(asset)?,
            None => match partials {
                Some(file) => assemble(&plan, &serde_json::from_slice(&fs::read(file)?)?)?,
                None => resolve_index(plan.clone(), report)?,
            },
        };
        if bytes.len() as u64 > LIMIT {
            return Err("invalid candidate index size".into());
        }
        let index: Value = serde_json::from_slice(&bytes)?;
        if existing.is_some() {
            check_plan(&plan, &index)?;
        }
        let empty = json!({"assets":[]});
        check_shards(&index, prior.as_ref().unwrap_or(&empty), report, true)?;
        let created;
        let release = match prior.as_ref() {
            Some(r) => r,
            None => {
                created = create_release(tag, source, report)?;
                check_source(&created, tag, source)?;
                &created
            }
        };
        let digest = sha(&bytes);
        let stored = store_index(release, tag, CANDIDATE, &bytes, &format!("sha256:{digest}"))?;
        let body = read_bytes(&stored)?;
        if !equal_bytes(&bytes, &body) {
            return Err("staged candidate readback differs".into());
        }
        cache_candidate(tag, &digest, &body)?;
        if let Some(path) = env::var_os("GITHUB_OUTPUT").filter(|p| !p.is_empty()) {
            let mut file = fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(path)?;
            if existing.is_some() {
                writeln!(file, "candidate_sha256={digest}")?;
            }
            if report {
                writeln!(file, "report_sha256={digest}")?;
            }
        }
        Ok(body)
    }

    pub fn stage(args: &[OsString]) -> ExitCode {
        use std::io::Write;
        match stage_bytes(args).and_then(|data| Ok(std::io::stdout().lock().write_all(&data)?)) {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => {
                eprintln!("{e}");
                ExitCode::FAILURE
            }
        }
    }

    fn execute(args: &[OsString]) -> Result<Value> {
        let (kind, version, audit) = match args {
            [kind, version] => (kind, version, false),
            [opt, kind, version] if opt == "--check-published" => (kind, version, true),
            _ => return Err("expected [--check-published] compiler|report VERSION".into()),
        };
        let kind = kind.to_str().ok_or("invalid publication kind")?;
        let report = match kind {
            "report" => true,
            "compiler" => false,
            _ => return Err("invalid publication kind".into()),
        };
        if !audit
            && !writer(
                env::var("GITHUB_REPOSITORY")?.as_bytes(),
                check_publisher(report).is_ok(),
            )
        {
            return Err(
                "only the protected generation publisher can promote a module index".into(),
            );
        }
        let tag = version.to_str().ok_or("invalid module version")?;
        let source = tag
            .get(13..53)
            .filter(|s| addressed_tag(tag.as_bytes(), s.as_bytes(), report))
            .ok_or("invalid staged module version")?;
        let expected = env::var(format!(
            "LEAN_{}_VERIFIED_INDEX_SHA256",
            kind.to_ascii_uppercase()
        ))?;
        if !lowercase_hex(expected.as_bytes(), 64) {
            return Err("invalid verified index digest".into());
        }
        let release = get(&format!("releases/tags/{tag}"))?;
        check_source(&release, tag, source)?;
        promote(&release, tag, source, kind, report, audit, &expected)
    }

    fn check_source(release: &Value, tag: &str, source: &str) -> Result<()> {
        let reference = get(&format!("git/ref/tags/{tag}"))?;
        let identity = Release {
            tag: field(release, "tag_name")?.as_bytes(),
            draft: release["draft"].as_bool().ok_or("missing draft flag")?,
            prerelease: release["prerelease"]
                .as_bool()
                .ok_or("missing prerelease flag")?,
            reference: field(&reference, "ref")?.as_bytes(),
            object_type: field(&reference["object"], "type")?.as_bytes(),
            object_sha: field(&reference["object"], "sha")?.as_bytes(),
        };
        if !release_matches(tag.as_bytes(), source.as_bytes(), &identity) {
            return Err("module tag differs from its claimed source".into());
        }
        Ok(())
    }

    fn promote(
        release: &Value,
        tag: &str,
        source: &str,
        kind: &str,
        report: bool,
        audit: bool,
        expected: &str,
    ) -> Result<Value> {
        let catalog = assets(release)?;
        let candidate = [CANDIDATE, FINAL]
            .into_iter()
            .filter_map(|name| catalog.get(name))
            .find(|a| a["state"] == "uploaded")
            .ok_or("complete staged module index unavailable")?;
        let data = read_bytes(candidate)?;
        let hash = sha(&data);
        let advertised = field(candidate, "digest")?
            .strip_prefix("sha256:")
            .ok_or("missing asset digest")?;
        if !verified_digest(expected.as_bytes(), hash.as_bytes(), advertised.as_bytes()) {
            return Err(format!("{kind} publication requires the verified index digest").into());
        }
        let index: Value = serde_json::from_slice(&data)?;
        if index["schema"] != "lean-module-shards-v1"
            || index["version"] != tag
            || index["source"] != source
            || index.get("kind").map_or(report, |k| k != kind)
            || !index["targets"].is_object()
        {
            return Err("module index identity differs from its version".into());
        }
        if report {
            report_history(&index, source)?;
        }
        let pending = check_shards(&index, release, report, audit)?;
        let digest = format!("sha256:{expected}");
        let status = if audit {
            let asset = catalog.get(FINAL).ok_or("missing final index")?;
            let body = read_bytes(asset)?;
            if !accepted(
                &body,
                &data,
                matches(asset, &data, &digest),
                verified_index(
                    field(asset, "name")?.as_bytes(),
                    field(asset, "label")?.as_bytes(),
                    report,
                ),
            ) {
                return Err("published index does not match verified bytes and label".into());
            }
            "verified"
        } else {
            if let Some(item) = catalog.get(FINAL) {
                if !matches!(
                    transfer(
                        true,
                        true,
                        item["state"] == "starter",
                        item["size"] == 0,
                        false,
                        item["state"] == "uploaded",
                        matches(item, &data, &digest)
                    ),
                    Transfer::ReadBack | Transfer::Recover
                ) {
                    return Err("immutable Release asset conflicts: index.json".into());
                }
            }
            if let Some((title, body)) =
                crate::module_page::runtime::update(&index, release, report)?
            {
                let id = identifier(release)?;
                let updated: Value = serde_json::from_slice(&checked(
                    api(&format!("releases/{id}"))
                        .args([
                            "-X",
                            "PATCH",
                            "-f",
                            &format!("name={title}"),
                            "-f",
                            &format!("body={body}"),
                        ])
                        .output()?,
                )?)?;
                if identifier(&updated)? != id
                    || updated["tag_name"] != tag
                    || updated["name"] != title
                    || updated["body"] != body
                {
                    return Err("module release page update did not persist".into());
                }
            }
            clear_labels(pending)?;
            // Replace a temporary index fingerprint directly with the acceptance label after readback.
            finalize(release, tag, report, &data, &digest)?;
            "published"
        };
        Ok(json!({"version":tag,"status":status}))
    }

    pub fn run(args: &[OsString]) -> ExitCode {
        match execute(args) {
            Ok(result) => {
                println!("{result}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("module promotion: {e}");
                ExitCode::FAILURE
            }
        }
    }
}
