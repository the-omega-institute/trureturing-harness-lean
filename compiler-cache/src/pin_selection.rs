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
        && label@ != "verified-compiler-index".spec_bytes())
))]
fn needs_receipt(marker: Option<&[u8]>, source: &[u8], label: &[u8]) -> bool {
    let marked = match marker {
        Some(sha) => equal_bytes(sha, source),
        None => false,
    };
    !marked && !verified_index("index.json".as_bytes(), label, false)
}

enum Admission {
    Accept,
    Skip,
    Reject,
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

struct Document<'a> {
    kind: Option<&'a [u8]>,
    version: &'a [u8],
    source: &'a [u8],
    schema: &'a [u8],
}

enum Role {
    Published,
    PendingIndex,
    Layout,
    Plan,
}

#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    (action is Skip) == (role is PendingIndex && doc.kind is None),
    (action is Accept) == (
        doc.version@ == tag@
        && (if doc.kind is Some { doc.kind->Some_0@ == "compiler".spec_bytes() }
            else { role is Published })
        && (role is Layout || (doc.source@ == source@ && doc.schema@ == "lean-module-shards-v1".spec_bytes()))
)))]
fn bound_document(doc: &Document<'_>, role: &Role, tag: &[u8], source: &[u8]) -> Admission {
    let compiler = match doc.kind {
        Some(kind) => equal_bytes(kind, "compiler".as_bytes()),
        None if matches!(role, Role::PendingIndex) => return Admission::Skip,
        None => matches!(role, Role::Published),
    };
    if compiler
        && equal_bytes(doc.version, tag)
        && (matches!(role, Role::Layout)
            || equal_bytes(doc.source, source)
                && equal_bytes(doc.schema, "lean-module-shards-v1".as_bytes()))
    {
        Admission::Accept
    } else {
        Admission::Reject
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::compiler_pin::runtime::{PinResult, Reads};
    use crate::module_promotion::runtime::field;
    use crate::publication_policy::commit_id;
    use crate::sparse_manifest::runtime::decode;
    use crate::{INDEX_ASSET, PLAN_ASSET};
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::collections::BTreeMap;

    const CANDIDATE: &str = "candidate-index.json";
    const LAYOUT: &str = "publication-layout.json";
    const RECEIPT: &str = "published.json";

    type Rows = BTreeMap<String, Value>;

    fn marker_source(reads: &impl Reads) -> PinResult<Option<String>> {
        let refs = reads.api("git/matching-refs/heads/lean-modules-published")?;
        let mut marker = None;
        for row in refs.as_array().ok_or("invalid compiler marker refs")? {
            if field(row, "ref")? == "refs/heads/lean-modules-published" {
                let sha = field(&row["object"], "sha")?;
                if marker.is_some() || !commit_id(sha.as_bytes()) {
                    return Err("expected one lowercase 40-hex compiler marker".into());
                }
                marker = Some(sha.to_owned());
            }
        }
        Ok(marker)
    }

    fn publication_refs(reads: &impl Reads) -> PinResult<Rows> {
        let mut refs = Rows::new();
        for page in reads.pages("git/matching-refs/tags/lean-modules-?per_page=100")? {
            for row in page.as_array().ok_or("invalid publication refs")? {
                if let Some(source) = field(row, "ref")?
                    .strip_prefix("refs/tags/lean-modules-")
                    .filter(|s| commit_id(s.as_bytes()))
                {
                    refs.insert(
                        source.to_owned(),
                        row.get("object").ok_or("missing tag object")?.clone(),
                    );
                }
            }
        }
        Ok(refs)
    }

    fn bytes(value: &Value) -> &[u8] {
        value.as_str().unwrap_or_default().as_bytes()
    }

    fn exact_release(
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

    fn uploaded<'a>(assets: &'a Rows, name: &str) -> PinResult<Option<&'a Value>> {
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

    fn read_asset(reads: &impl Reads, row: &Value) -> PinResult<Value> {
        let id = row["id"]
            .as_u64()
            .filter(|&id| id > 0)
            .ok_or("expected a positive GitHub ID")?;
        let data = reads.asset(id)?;
        let name = field(row, "name")?;
        if !authentic(row, &data) {
            return Err(format!("Release asset {name} differs from its digest or size").into());
        }
        let value = decode(&data)?;
        if !value.is_object() {
            return Err(format!("expected an object in Release asset {name}").into());
        }
        Ok(value)
    }

    fn document(value: &Value) -> Document<'_> {
        Document {
            kind: value.get("kind").map(bytes),
            version: bytes(&value["version"]),
            source: bytes(&value["source"]),
            schema: bytes(&value["schema"]),
        }
    }

    fn published(
        reads: &impl Reads,
        tag: &str,
        source: &str,
        assets: &Rows,
        marker: Option<&str>,
    ) -> PinResult<bool> {
        let Some(index) = uploaded(assets, INDEX_ASSET)? else {
            uploaded(assets, CANDIDATE)?;
            return Ok(false);
        };
        if needs_receipt(
            marker.map(str::as_bytes),
            source.as_bytes(),
            bytes(&index["label"]),
        ) {
            let Some(receipt) = uploaded(assets, RECEIPT)? else {
                return Ok(false);
            };
            // Historical receipts commit to these exact compact bytes, not a
            // second download or a reserialization of the index itself.
            let evidence =
                serde_json::to_vec(&json!({"index_digest": index["digest"], "version": tag}))?;
            if !authentic(receipt, &evidence) {
                return Err(format!("compiler promotion differs from its index for {tag}").into());
            }
        }
        let index = read_asset(reads, index)?;
        if !matches!(
            bound_document(
                &document(&index),
                &Role::Published,
                tag.as_bytes(),
                source.as_bytes(),
            ),
            Admission::Accept
        ) {
            return Err(format!("compiler index differs from its source for {tag}").into());
        }
        Ok(true)
    }

    fn published_source(reads: &impl Reads, tip: &str) -> PinResult<Option<String>> {
        let marker = marker_source(reads)?;
        let mut refs = publication_refs(reads)?;
        if refs.is_empty() {
            return Ok(None);
        }
        let mut recent = reads.history(tip, marker.as_deref())?;
        recent.extend(marker.iter().cloned());
        let scan = |refs: &mut Rows, source: String| -> PinResult<Option<String>> {
            let Some(object) = refs.remove(&source) else {
                return Ok(None);
            };
            let tag = format!("lean-modules-{source}");
            let assets = exact_release(reads, &tag, &source, &object)?;
            Ok(published(reads, &tag, &source, &assets, marker.as_deref())?.then_some(source))
        };
        for source in recent {
            if let Some(found) = scan(&mut refs, source)? {
                return Ok(Some(found));
            }
        }
        if let Some(marker) = marker.as_deref().filter(|_| !refs.is_empty()) {
            for source in reads.history(marker, None)?.into_iter().skip(1) {
                if let Some(found) = scan(&mut refs, source)? {
                    return Ok(Some(found));
                }
            }
        }
        Ok(None)
    }

    fn compiler_source(
        reads: &impl Reads,
        tip: &str,
        marker: Option<&str>,
        preferred: Option<&str>,
    ) -> PinResult<String> {
        let preferred = preferred.filter(|s| !s.is_empty());
        if preferred.is_some_and(|s| !commit_id(s.as_bytes())) {
            return Err("COMPILER_RESUME_SOURCE must be a lowercase full commit SHA".into());
        }
        if marker == Some(tip) {
            return Ok(tip.to_owned());
        }
        // A release can be created or promoted between the two walks.
        let refs = publication_refs(reads)?;
        if refs.is_empty() {
            return Ok(tip.to_owned());
        }
        let mut candidates = reads.history(tip, marker)?;
        candidates.retain(|s| refs.contains_key(s));
        let first = preferred.and_then(|sha| candidates.iter().position(|s| s == sha));
        for step in 0..candidates.len() {
            let source = &candidates[resume_index(candidates.len(), first, step)];
            let tag = format!("lean-modules-{source}");
            let assets = exact_release(reads, &tag, source, &refs[source])?;
            if published(reads, &tag, source, &assets, None)? {
                continue;
            }
            for (name, role) in [
                (CANDIDATE, Role::Plan),
                (LAYOUT, Role::Layout),
                (PLAN_ASSET, Role::Plan),
                (INDEX_ASSET, Role::PendingIndex),
            ] {
                let Some(row) = uploaded(&assets, name)? else {
                    continue;
                };
                let plan = read_asset(reads, row)?;
                let doc = document(&plan);
                match bound_document(&doc, &role, tag.as_bytes(), source.as_bytes()) {
                    Admission::Accept => return Ok(source.clone()),
                    Admission::Skip => continue,
                    Admission::Reject => {
                        return Err(
                            format!("compiler plan {tag}/{name} differs from its source").into(),
                        );
                    }
                }
            }
        }
        Ok(tip.to_owned())
    }

    pub(crate) fn select(
        reads: &impl Reads,
        tip: &str,
        preferred: Option<&str>,
    ) -> PinResult<(Option<String>, String)> {
        if !commit_id(tip.as_bytes()) {
            return Err("invalid protected dev tip".into());
        }
        let published = published_source(reads, tip)?;
        let selected = compiler_source(reads, tip, published.as_deref(), preferred)?;
        Ok((published, selected))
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
