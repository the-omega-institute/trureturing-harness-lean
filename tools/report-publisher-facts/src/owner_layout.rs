//! Build and read durable Report owner layouts for a pinned checkout.
use std::collections::{BTreeMap, BTreeSet};
#[cfg(verus_keep_ghost)]
use vstd::{laws_cmp::obeys_cmp, prelude::*};

struct KeyInput<'a> {
    digest: Option<&'a str>,
    // Each decoded input records whether it is in the checkout and is the root itself.
    members: Option<Vec<(bool, bool)>>,
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn exact_members(members: Seq<(bool, bool)>) -> bool {
        (forall|i: int| 0 <= i < members.len() ==> (#[trigger] members[i]).0)
        && (exists|i: int| 0 <= i < members.len() && (#[trigger] members[i]).1)
    }

    spec fn exact_key(row: &KeyInput) -> bool {
        row.digest.is_some() && row.members.is_some()
        && exact_members(row.members.unwrap()@)
        && {
            let bytes = vstd::utf8::encode_utf8(row.digest.unwrap()@);
            bytes.len() == 64 && (forall|i: int| 0 <= i < bytes.len() ==>
                (48 <= #[trigger] bytes[i] <= 57 || 97 <= bytes[i] <= 102))
        }
    }

    spec fn valid_row(row: &Option<KeyInput>) -> bool {
        match row {
            None => true,
            Some(input) => exact_key(input),
        }
    }

    spec fn projected_keys<'a, K>(rows: Seq<(K, Option<KeyInput<'a>>)>, end: nat) -> Map<K, &'a str>
        decreases end,
    {
        if end == 0 {
            Map::empty()
        } else {
            let before = projected_keys(rows, (end - 1) as nat);
            let (name, row) = rows[end as int - 1];
            match row {
                None => before,
                Some(input) => before.insert(name, input.digest.unwrap()),
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok <==> exact_members(members@)))]
fn valid_members(members: &[(bool, bool)]) -> bool {
    let mut root = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= members.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] members@[j]).0,
            root <==> (exists|j: int| 0 <= j < i && (#[trigger] members@[j]).1),
        decreases members.len() - i,
    ))]
    while i < members.len() {
        let (known, is_root) = members[i];
        if !known {
            return false;
        }
        root = root || is_root;
        i += 1;
    }
    root
}

#[cfg_attr(verus_keep_ghost, verus_spec(key => ensures
    key.is_some() <==> exact_key(row),
    key.is_some() ==> key == row.digest,
))]
fn checked_key<'a>(row: &KeyInput<'a>) -> Option<&'a str> {
    let (Some(digest), Some(members)) = (row.digest, &row.members) else {
        return None;
    };
    if crate::policy::report_digest(digest.as_bytes()) && valid_members(members.as_slice()) {
        Some(digest)
    } else {
        None
    }
}

// The JSON object supplies one row per target. The projection consumes all
// report rows and returns the first invalid row before any result is emitted.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires obeys_cmp::<K>(),
    ensures match result {
        Ok(keys) => keys@ == projected_keys(rows@, rows.len() as nat)
            && (forall|j: int| 0 <= j < rows.len() ==> valid_row(&(#[trigger] rows@[j]).1)),
        Err(i) => i < rows.len() && !valid_row(&rows@[i as int].1)
            && (forall|j: int| 0 <= j < i ==> valid_row(&(#[trigger] rows@[j]).1)),
    },
))]
fn project_keys<'a, K: Ord + Copy>(
    rows: &[(K, Option<KeyInput<'a>>)],
) -> Result<BTreeMap<K, &'a str>, usize> {
    let mut keys = BTreeMap::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant obeys_cmp::<K>(), i <= rows.len(),
            keys@ == projected_keys(rows@, i as nat),
            forall|j: int| 0 <= j < i ==> valid_row(&(#[trigger] rows@[j]).1),
        decreases rows.len() - i,
    ))]
    while i < rows.len() {
        let (name, report) = &rows[i];
        if let Some(report) = report {
            let Some(key) = checked_key(report) else {
                return Err(i);
            };
            keys.insert(*name, key);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(valid_row(&rows@[i as int].1));
            assert(keys@ == projected_keys(rows@, (i + 1) as nat)) by {
                reveal_with_fuel(projected_keys, 2);
            }
        }
        i += 1;
    }
    Ok(keys)
}

// A successful claim removes exactly this report from the outstanding keys.
// Compiler-only members do not make claims, even if they have a compiler key.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires obeys_cmp::<K>(),
    ensures
        result == if key.is_none() { Ok(None) }
            else if recorded.is_some() && vstd::utf8::encode_utf8(recorded.unwrap()@)
                == vstd::utf8::encode_utf8(owner@) { Ok(key) }
            else { Err(()) },
        remaining@ == if result.is_ok() && key.is_some() { old(remaining)@.remove(name) }
            else { old(remaining)@ },
))]
fn claim<'a, K: Ord>(
    remaining: &mut BTreeSet<K>,
    name: K,
    key: Option<&'a str>,
    recorded: Option<&str>,
    owner: &str,
) -> Result<Option<&'a str>, ()> {
    if key.is_none() {
        return Ok(None);
    }
    let Some(recorded) = recorded else {
        return Err(());
    };
    if !crate::inspector_rows::equal_bytes(recorded.as_bytes(), owner.as_bytes()) {
        return Err(());
    }
    remaining.remove(&name);
    Ok(key)
}

#[cfg_attr(verus_keep_ghost, verus_spec(complete =>
    requires remaining@.finite(),
    ensures complete <==> remaining@.is_empty(),
))]
fn covers_reports<K>(remaining: &BTreeSet<K>) -> bool {
    remaining.is_empty()
}

#[cfg_attr(verus_keep_ghost, verus_spec(count => ensures
    count == if groups == 0 { Some(0usize) }
        else if workers == 0 || (workers > 256 && groups > 256) { None }
        else if (workers as int) < groups as int { Some(workers as usize) }
        else { Some(groups) },
))]
fn lane_count(workers: u64, groups: usize) -> Option<usize> {
    if groups == 0 {
        Some(0)
    } else if workers == 0 {
        None
    } else {
        let count = if (workers as u128) < groups as u128 {
            workers as usize
        } else {
            groups
        };
        if crate::archives::progress_layout(count, true) {
            Some(count)
        } else {
            None
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures valid <==> run > 0 && attempt > 0))]
fn valid_parent(run: u64, attempt: u64) -> bool {
    run > 0 && attempt > 0
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> publisher && primary && crate::assignment::source_sha(source@),
))]
fn may_publish(publisher: bool, primary: bool, source: &[u8]) -> bool {
    primary && crate::poll::authorized(publisher, source)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{decode_owners, keys, publish, run};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{claim, covers_reports, lane_count, project_keys, valid_parent, KeyInput};
    use crate::{
        archives,
        archives::select_rows,
        checkout, checkout_request, layout_check, observer_io, poll,
        report_cache::{
            base::Reader,
            owner_release::{OwnerDocument, OwnerStore, Owners},
            request,
        },
    };
    use serde_json::{json, value::RawValue, Value};
    use std::{
        collections::{BTreeMap, BTreeSet},
        env,
        error::Error,
        io::{self, BufRead, Read, Write},
    };

    type Result<T> = std::result::Result<T, Box<dyn Error>>;

    pub(crate) fn keys(targets: &Value) -> Result<BTreeMap<String, String>> {
        let targets = targets.as_object().ok_or("invalid exact report inputs")?;
        let rows: Vec<_> = targets
            .iter()
            .map(|(name, row)| {
                let report = if row.is_object() && row.get("report_inputs").is_none() {
                    None
                } else {
                    Some(KeyInput {
                        digest: row["key"].as_str(),
                        members: row["report_inputs"].as_array().map(|members| {
                            members
                                .iter()
                                .map(|member| match member.as_str() {
                                    Some(member) => {
                                        (targets.contains_key(member), member == name.as_str())
                                    }
                                    None => (false, false),
                                })
                                .collect()
                        }),
                    })
                };
                (name.as_str(), report)
            })
            .collect();
        let keys = project_keys(&rows)
            .map_err(|i| format!("invalid exact report inputs: {}", rows[i].0))?;
        Ok(keys
            .into_iter()
            .map(|(name, key)| (name.to_owned(), key.to_owned()))
            .collect())
    }

    fn build(
        compiler_plan: &mut Value,
        targets: &Value,
        workers: &Value,
        run: &Value,
        attempt: &Value,
    ) -> Result<Value> {
        let keys = keys(targets)?;
        let mut remaining: BTreeSet<_> = keys.keys().map(String::as_str).collect();
        // The recorded digest uses Python's sorted, compact, ASCII JSON of the original plan.
        compiler_plan.sort_all_objects();
        let shards = compiler_plan["shards"]
            .as_object()
            .ok_or("invalid compiler owner shards")?;
        let mut groups = BTreeMap::new();
        let mut weights = BTreeMap::new();
        for (owner, shard) in shards {
            let mut members = BTreeMap::new();
            for member in shard["members"]
                .as_array()
                .ok_or("invalid compiler owner members")?
            {
                let name = member.as_str().ok_or("invalid compiler owner member")?;
                let key = keys.get(name).map(String::as_str);
                let recorded = compiler_plan["targets"][name]["shard"].as_str();
                if let Some(key) = claim(&mut remaining, name, key, recorded, owner)
                    .map_err(|()| "compiler owner differs from its target")?
                {
                    members.insert(name, key);
                }
            }
            if !members.is_empty() {
                if !layout_check::valid_group(owner, members.len()) {
                    return Err("invalid report owner name or worker count".into());
                }
                weights.insert(owner, members.len());
                groups.insert(owner, json!({"members": members}));
            }
        }
        if !covers_reports(&remaining) {
            return Err("compiler owners omit report targets".into());
        }
        let count = lane_count(workers.as_u64().unwrap_or(0), groups.len())
            .ok_or("invalid report owner name or worker count")?;
        let lanes = if count == 0 {
            json!([])
        } else {
            archives::owner_lanes(json!([count, weights]))?
        };
        if !valid_parent(run.as_u64().unwrap_or(0), attempt.as_u64().unwrap_or(0)) {
            return Err("invalid recorded compiler run or attempt".into());
        }
        Ok(json!({
            "schema": "report-progress-v1",
            "layout_kind": "compiler-owners",
            "source": compiler_plan["source"].as_str().filter(|s| !s.is_empty()).ok_or("missing compiler plan source")?,
            "mathlib": compiler_plan["mathlib"].as_str().filter(|s| !s.is_empty()).ok_or("missing compiler plan mathlib")?,
            "mathlib_version": compiler_plan["mathlib_version"].as_str().filter(|s| !s.is_empty()).ok_or("missing compiler plan mathlib version")?,
            "compiler_plan_digest": observer_io::fingerprint(compiler_plan)?,
            "compiler_parent": {"run": run, "attempt": attempt},
            "groups": groups,
            "lanes": lanes,
        }))
    }

    fn decode(raw: &RawValue) -> Result<Value> {
        Ok(serde_json::from_str(raw.get())?)
    }

    fn target_rows(raw: &RawValue) -> Result<Value> {
        select_rows(raw, &["key", "report_inputs"])
    }

    fn saved_layout(raw: &RawValue, reuse: bool) -> Result<Value> {
        if !raw.get().starts_with('{') {
            return Ok(Value::Null);
        }
        let fields: BTreeMap<String, &RawValue> = serde_json::from_str(raw.get())?;
        let mut layout = json!({});
        for field in [
            "schema",
            "layout_kind",
            "source",
            "mathlib",
            "compiler_plan_digest",
            "compiler_parent",
            "lanes",
        ] {
            if let Some(value) = fields.get(field) {
                layout[field] = decode(value)?;
            }
        }
        if reuse {
            if let Some(version) = fields.get("mathlib_version") {
                layout["mathlib_version"] = decode(version)?;
            }
        }
        if let Some(groups) = fields.get("groups") {
            let kind = layout["layout_kind"].as_str().unwrap_or_default();
            let names: &[&str] = if layout_check::owner_kind(kind.as_bytes()) {
                &["members"]
            } else {
                &["members", "fingerprint", "asset"]
            };
            layout["groups"] = select_rows(groups, names)?;
        }
        Ok(layout)
    }

    pub(crate) fn decode_owners(bytes: &[u8]) -> Result<OwnerDocument> {
        let (layout, original) = crate::unique_json::owner_document(bytes)?;
        if let Some(raw) = &original {
            // Retain the normal shape and depth limits for consumed fields.
            saved_layout(raw, true)?;
        }
        Ok(OwnerDocument { layout, original })
    }

    #[cfg(test)]
    mod decoding_tests {
        use super::*;

        #[test]
        fn owner_decode_preserves_full_layout_and_exact_wire() {
            let expected = json!({
                "schema": "report-progress-v1",
                "layout_kind": "compiler-owners",
                "source": "source",
                "mathlib": "mathlib",
                "mathlib_version": "version",
                "compiler_plan_digest": "digest",
                "compiler_parent": {"run": 21, "attempt": 2},
                "groups": {"D5.A": {"members": {"D5.A": "key"}}},
                "lanes": [["D5.A"]],
            });
            let mut extended = expected.clone();
            extended["metadata"] = json!({"note": "\u{2603}"});
            let text = serde_json::to_string(&extended).unwrap();
            let mut utf16 = vec![0xff, 0xfe];
            utf16.extend(text.encode_utf16().flat_map(u16::to_le_bytes));
            assert_eq!(decode_owners(&utf16).unwrap().layout, extended);

            let nested = (0..130).fold(Value::Null, |value, _| Value::Array(vec![value]));
            extended["groups"]["D5.A"]["asset"] = nested.clone();
            extended["metadata"] = nested.clone();
            let full = serde_json::to_vec(&extended).unwrap();
            let decoded = decode_owners(&full).unwrap();
            assert_eq!(decoded.layout, extended);
            let mut frame = Vec::new();
            decoded.write_frame(&mut frame).unwrap();
            assert_eq!(frame.strip_suffix(b"\n"), Some(full.as_slice()));

            extended["lanes"] = nested;
            assert!(decode_owners(&serde_json::to_vec(&extended).unwrap()).is_err());
        }

        #[test]
        fn owner_projection_rejects_invalid_skipped_fields() {
            let deep = format!("{}null{}", "[".repeat(130), "]".repeat(130));
            for field in [
                r#""ignored":{"duplicate":0,"\u0064uplicate":1}"#,
                r#""ignored":"\uD800""#,
                r#""ignored":1e5000"#,
                r#""ignored":[0,]"#,
                r#""deep":null"#,
            ] {
                let text = format!(r#"{{"deep":{deep},{field}}}"#);
                assert!(decode_owners(text.as_bytes()).is_err(), "{field}");
            }
            for leaf in ["18446744073709551617", "-18446744073709551619"] {
                let json = format!(r#"{{"metadata":{leaf}}}"#);
                let doc = decode_owners(json.as_bytes()).unwrap();
                let mut out = Vec::new();
                doc.write_frame(&mut out).unwrap();
                assert_eq!(out, format!("{json}\n").as_bytes());
            }
            let oversized = format!(r#"{{"deep":{}null{}}}"#, "[".repeat(1024), "]".repeat(1024));
            assert!(decode_owners(oversized.as_bytes()).is_err());
        }
    }

    fn dispatch(input: &[u8]) -> Result<Value> {
        const INVALID: &str = "invalid report owner layout request";
        let parts: Vec<&RawValue> = serde_json::from_slice(input)?;
        let (operation, args) = parts.split_first().ok_or(INVALID)?;
        match (decode(operation)?.as_str(), args) {
            (Some("keys"), [targets]) => Ok(serde_json::to_value(keys(&target_rows(targets)?)?)?),
            (Some("build"), [plan, targets, workers, run, attempt]) => build(
                &mut decode(plan)?,
                &target_rows(targets)?,
                &decode(workers)?,
                &decode(run)?,
                &decode(attempt)?,
            ),
            (Some("check"), [layout, source, mathlib, targets]) => {
                layout_check::validate(
                    &saved_layout(layout, false)?,
                    &decode(source)?,
                    &decode(mathlib)?,
                    &target_rows(targets)?,
                    None,
                )?;
                Ok(Value::Bool(true))
            }
            (Some("reuse"), [layout, source, mathlib, targets, version]) => {
                layout_check::validate(
                    &saved_layout(layout, true)?,
                    &decode(source)?,
                    &decode(mathlib)?,
                    &target_rows(targets)?,
                    Some(&decode(version)?),
                )?;
                Ok(Value::Bool(true))
            }
            _ => Err(INVALID.into()),
        }
    }

    // Both the coordinator and historical backfill address the primary Report
    // release for SOURCE. The caller supplies no tag, asset ID or destination.
    fn ensure<'a>(
        owners: &'a mut Owners,
        remote: &mut impl OwnerStore,
        source: &str,
        now_ns: u64,
        mut plan: Value,
        targets: &Value,
        (workers, run, attempt): (u64, u64, u64),
    ) -> Result<&'a OwnerDocument> {
        let mathlib = plan["mathlib"].clone();
        let version = plan["mathlib_version"].clone();
        owners.ensure(
            remote,
            source,
            now_ns,
            || {
                build(
                    &mut plan,
                    targets,
                    &workers.into(),
                    &run.into(),
                    &attempt.into(),
                )
            },
            |layout| {
                layout_check::validate(layout, &json!(source), &mathlib, targets, Some(&version))
            },
        )
    }

    fn publish_frames<S: OwnerStore>(
        input: impl BufRead,
        mut out: impl Write,
        source: &str,
        mut verify_checkout: impl FnMut(&Value) -> Result<()>,
        mut connect: impl FnMut() -> Result<S>,
    ) -> Result<()> {
        let mut owners = Owners::default();
        let mut remote = None;
        for frame in input.split(b'\n') {
            let frame = frame?;
            let (plan, targets, workers, run, attempt): (Value, &RawValue, u64, u64, u64) =
                serde_json::from_slice(&frame)?;
            if !valid_parent(run, attempt) {
                return Err("invalid recorded compiler run or attempt".into());
            }
            verify_checkout(&plan)?;
            let inputs = select_rows(targets, &["key", "compiler_input", "deps"])
                .map_err(|_| checkout_request::INPUTS)?;
            if !checkout::matches(&plan["targets"], &inputs) {
                return Err(checkout_request::INPUTS.into());
            }
            let targets = target_rows(targets)?;
            let remote = match &mut remote {
                Some(remote) => remote,
                slot @ None => slot.insert(connect()?),
            };
            match ensure(
                &mut owners,
                remote,
                source,
                poll::monotonic_ns()?,
                plan,
                &targets,
                (workers, run, attempt),
            ) {
                Ok(layout) => layout.write_frame(&mut out)?,
                Err(error) => {
                    let Some(signal) = owners.read_error(error.as_ref()) else {
                        return Err(error);
                    };
                    writeln!(out, "{}", json!(["read-error", signal]))?;
                    out.flush()?;
                }
            }
        }
        Ok(())
    }

    pub(crate) fn publish() -> Result<()> {
        let getenv = |name: &str| env::var(name).unwrap_or_default();
        let source = env::var("SOURCE")?;
        let primary = env::var_os("STRATALINT_CACHE_REPO")
            .is_none_or(|name| name == "the-omega-institute/trureturing");
        if !super::may_publish(
            request::publisher(&getenv, &getenv("GITHUB_EVENT_NAME")),
            primary,
            source.as_bytes(),
        ) {
            return Err(
                "Report owners require the protected publisher and primary repository".into(),
            );
        }
        let root = env::var("GITHUB_WORKSPACE")?;
        if !std::path::Path::new(&root).is_absolute() {
            return Err("Report owners require an absolute workspace".into());
        }
        publish_frames(
            io::stdin().lock(),
            io::stdout().lock(),
            &source,
            |plan| checkout_request::verify_plan(&root, &source, plan),
            Reader::new,
        )
    }

    pub(crate) fn run() -> Result<()> {
        let mut input = Vec::new();
        io::stdin().lock().read_to_end(&mut input)?;
        let mut reply = serde_json::to_vec(&dispatch(&input)?)?;
        reply.push(b'\n');
        let mut out = io::stdout().lock();
        out.write_all(&reply)?;
        out.flush()?;
        Ok(())
    }

    #[cfg(test)]
    mod tests {
        use super::{publish_frames, Result};
        use crate::report_cache::owner_release_tests::{Call, ReadTimeout, Store, ASSET, SOURCE};
        use serde_json::{json, Value};

        const MATHLIB: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
        const INPUT: &str = "1111111111111111111111111111111111111111111111111111111111111111";
        const REPORT: &str = "2222222222222222222222222222222222222222222222222222222222222222";
        fn frame(group: &str, key: &str, attempt: u64) -> String {
            let plan = json!({
                "schema": "lean-module-shards-v1", "kind": "compiler", "source": SOURCE,
                "version": format!("lean-modules-{SOURCE}"), "mathlib": MATHLIB,
                "mathlib_version": "v4.29.0",
                "targets": {"D5.A": {"key": INPUT, "deps": [], "shard": group}},
                "shards": {(group): {"members": ["D5.A"]}},
            });
            let mut targets = json!({"D5.A": {
                "key": key, "compiler_input": INPUT, "deps": [], "report_inputs": ["D5.A"],
            }});
            targets["D5.A"]["unused"] =
                (0..130).fold(Value::Null, |nested, _| Value::Array(vec![nested]));
            format!("[{plan},{targets},1,71,{attempt}]\n")
        }

        fn serve(request: &str, output: &mut Vec<u8>, store: &Store) -> Result<()> {
            publish_frames(
                request.as_bytes(),
                output,
                SOURCE,
                |plan| {
                    assert_eq!(plan["source"], SOURCE);
                    Ok(())
                },
                || Ok(store.connect()),
            )
        }

        #[test]
        fn publication_frames_recover_from_the_initial_get_timeout() -> Result<()> {
            let store = Store::default();
            let request = frame("D5.First", REPORT, 1) + &frame("D5.Later", REPORT, 2);
            let mut output = Vec::new();
            let mut connections = 0;
            publish_frames(
                request.as_bytes(),
                &mut output,
                SOURCE,
                |_| Ok(()),
                || {
                    connections += 1;
                    Ok(store.connect_with_timeout(ReadTimeout::Refresh(1)))
                },
            )?;
            assert_eq!(connections, 1);
            let mut lines = output.split_inclusive(|byte| *byte == b'\n');
            assert_eq!(
                lines.next(),
                Some(b"[\"read-error\",\"HTTP 408\"]\n".as_slice())
            );
            let layout: Value = serde_json::from_slice(lines.next().unwrap())?;
            assert_eq!(layout["compiler_parent"], json!({"run": 71, "attempt": 2}));
            assert!(lines.next().is_none());
            assert_eq!(
                store.take_calls(),
                [
                    Call::Refresh,
                    Call::Refresh,
                    Call::Create,
                    Call::Upload,
                    Call::Refresh,
                    Call::Fetch(ASSET)
                ]
            );
            Ok(())
        }

        #[test]
        fn publication_frames_stop_after_a_read_timeout_following_a_write() {
            use Call::{Create, Refresh, Remove, Upload};

            let request = frame("D5.First", REPORT, 1).repeat(2);
            let cases: [(Store, ReadTimeout, &[Call]); 3] = [
                (
                    Store::default(),
                    ReadTimeout::RequiredRef,
                    &[Refresh, Create],
                ),
                (
                    Store::with_starter(),
                    ReadTimeout::Refresh(3),
                    &[Refresh, Refresh, Remove(ASSET), Refresh],
                ),
                (
                    Store::existing(),
                    ReadTimeout::Refresh(2),
                    &[Refresh, Upload, Refresh],
                ),
            ];
            for (store, timeout, calls) in cases {
                let mut output = Vec::new();
                let mut checked = 0;
                let error = publish_frames(
                    request.as_bytes(),
                    &mut output,
                    SOURCE,
                    |_| {
                        checked += 1;
                        Ok(())
                    },
                    || Ok(store.connect_with_timeout(timeout)),
                )
                .unwrap_err();
                assert_eq!(error.to_string(), "HTTP 408");
                assert!(output.is_empty());
                assert_eq!(checked, 1);
                assert_eq!(store.take_calls(), calls);
            }
        }

        #[test]
        fn publication_frames_build_reuse_reject_and_retry() -> Result<()> {
            let store = Store::default();
            let first = frame("D5.First", REPORT, 1);
            let later = frame("D5.Later", REPORT, 2);
            let mut output = Vec::new();
            serve(&(first + &later), &mut output, &store)?;
            let mut lines = output.split_inclusive(|byte| *byte == b'\n');
            let first = lines.next().unwrap();
            let body = first.strip_suffix(b"\n").unwrap();
            let saved: Value = serde_json::from_slice(body)?;
            assert_eq!(saved["compiler_parent"], json!({"run": 71, "attempt": 1}));
            assert_eq!(
                saved["groups"],
                json!({"D5.First": {"members": {"D5.A": REPORT}}})
            );
            assert_eq!(saved["lanes"], json!([["D5.First"]]));
            assert_eq!(lines.next(), Some(first));
            assert!(lines.next().is_none());
            let calls = store.take_calls();
            assert_eq!(
                calls.iter().filter(|c| matches!(c, Call::Fetch(_))).count(),
                1
            );
            assert_eq!(
                calls.iter().filter(|c| matches!(c, Call::Create)).count(),
                1
            );
            assert_eq!(
                calls.iter().filter(|c| matches!(c, Call::Upload)).count(),
                1
            );

            // A new publisher session reads the original layout even when its
            // compiler plan assigns the same reports to a different owner.
            let mut restarted = Vec::new();
            serve(&later, &mut restarted, &store)?;
            assert_eq!(restarted.as_slice(), first);

            let mut rejected = Vec::new();
            let conflict = frame("D5.Later", &"3".repeat(64), 2);
            let error = serve(&conflict, &mut rejected, &store).unwrap_err();
            assert_eq!(
                error.to_string(),
                "report group differs from the pinned inputs: D5.A"
            );
            assert!(rejected.is_empty());

            let mut retried = Vec::new();
            serve(&later, &mut retried, &store)?;
            assert_eq!(retried.as_slice(), first);
            let retries = store.take_calls();
            assert_eq!(
                retries
                    .iter()
                    .filter(|c| matches!(c, Call::Fetch(_)))
                    .count(),
                3
            );
            assert!(!retries
                .iter()
                .any(|c| matches!(c, Call::Create | Call::Upload | Call::Remove(_))));
            Ok(())
        }

        #[test]
        fn publication_frames_preserve_deep_saved_metadata_across_sessions() -> Result<()> {
            use serde_json::value::RawValue;

            let mut output = Vec::new();
            serve(
                &frame("D5.First", REPORT, 1),
                &mut output,
                &Store::default(),
            )?;
            let mut saved: Value = serde_json::from_slice(&output)?;
            let depth = 130;
            let nested = (0..depth).fold(Value::Null, |value, _| Value::Array(vec![value]));
            saved["metadata"] = json!({"unconsumed": nested, "text": "first\r\nsecond\nthird"});
            saved.sort_all_objects();
            let expected = serde_json::to_string(&saved)?;
            let body = expected.replacen(&"[".repeat(depth), &"[\r\n".repeat(depth), 1);
            assert!(body.contains("\r\n"));
            let store = Store::from_body(body.into_bytes());

            let later = frame("D5.Later", REPORT, 2);
            for (request, frames) in [(later.repeat(2), 2), (later, 1)] {
                output.clear();
                serve(&request, &mut output, &store)?;
                let mut lines = output.split_inclusive(|byte| *byte == b'\n');
                for _ in 0..frames {
                    let line = lines.next().unwrap().strip_suffix(b"\n").unwrap();
                    assert!(!line.contains(&b'\r'));
                    let actual: &RawValue = serde_json::from_slice(line)?;
                    assert_eq!(actual.get(), expected);
                }
                assert!(lines.next().is_none());
                let calls = store.take_calls();
                assert_eq!(
                    calls
                        .iter()
                        .filter(|call| matches!(call, Call::Fetch(_)))
                        .count(),
                    1
                );
                assert!(!calls
                    .iter()
                    .any(|call| matches!(call, Call::Create | Call::Upload | Call::Remove(_))));
            }
            Ok(())
        }
    }
}
