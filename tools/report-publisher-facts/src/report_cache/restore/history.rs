#![cfg(not(verus_keep_ghost))]
//! Published Report pairs and unpromoted first-parent releases have separate
//! two-minute read budgets. Only the latter have a five-version lookback.
use super::{
    super::{
        base::{version_source, Reader},
        catalog_reader::commit,
        evidence::History,
        evidence_base::validate_report_pair,
        reuse::{Names, Result},
    },
    archive::{admit, matching, Recovery},
};
use serde_json::Value;
use std::{
    collections::BTreeMap,
    env,
    path::PathBuf,
    process::Command,
    time::{Duration, Instant},
};

const BUDGET: Duration = Duration::from_secs(120);
const MARKER: &str = "heads/lean-modules-published-report";

pub(super) fn promoted(
    recovery: &mut Recovery<'_>,
    wanted: &Names,
    restored: &mut Names,
) -> Result<()> {
    let mut reader = Reader::for_listing(Instant::now() + BUDGET)?;
    let index = reader.latest(false)?;
    if let Some(index) = index.as_ref().filter(|i| i["mathlib"] == recovery.mathlib) {
        let compiler = index["compiler_version"]
            .as_str()
            .ok_or("missing compiler version")?;
        let paired = reader
            .published(compiler)?
            .ok_or("promoted reports lack their published compiler")?;
        validate_report_pair(index, &paired, recovery.mathlib)?;
        recovery.published(&mut reader, index, wanted, restored)?;
    }
    let missing = wanted - &*restored;
    if missing.is_empty() {
        return Ok(());
    }
    let mut latest = reader.latest(true)?;
    if index.is_none() {
        if let Some(tag) = latest
            .as_ref()
            .and_then(|v| v["combined_report_version"].as_str())
            .filter(|s| !s.is_empty())
        {
            latest = reader.published(tag)?;
        }
    }
    if let Some(index) = latest.filter(|i| i["kind"].is_null() && i["mathlib"] == recovery.mathlib)
    {
        recovery.published(&mut reader, &index, &missing, restored)?;
    }
    Ok(())
}

fn marker(reader: &Reader) -> Result<Option<String>> {
    let row = match reader.api(&format!("git/ref/{MARKER}")) {
        Ok(row) => row,
        Err(e) if e.status == Some(404) => return Ok(None),
        Err(e) => return Err(e.into()),
    };
    if row["ref"] != format!("refs/{MARKER}") {
        return Err("invalid published module cache ref".into());
    }
    Ok(Some(
        commit(
            row["object"]["sha"]
                .as_str()
                .ok_or("missing published source")?,
        )?
        .to_owned(),
    ))
}

fn first_parents(
    reader: &Reader,
    tip: &str,
    stop: Option<&str>,
    deadline: Instant,
) -> Result<Vec<String>> {
    let tool = env::var_os("TRURETURING_REPORT_COMPILER")
        .map(PathBuf::from)
        .filter(|p| p.is_absolute())
        .ok_or("Report history requires an absolute TRURETURING_REPORT_COMPILER path")?;
    let comparison = match stop {
        Some(marker) if marker != tip => {
            reader.api(&format!("compare/{marker}...{tip}?per_page=1"))?
        }
        _ => Value::Null,
    };
    let ms = deadline
        .saturating_duration_since(Instant::now())
        .as_millis();
    if ms == 0 {
        return Err("Report history deadline exhausted".into());
    }
    let mut command = Command::new(tool);
    command
        .args(["report-history", tip, &ms.to_string()])
        .args(stop);
    let output =
        crate::operation_budget::compiler_output(&mut command, &serde_json::to_vec(&comparison)?)?;
    if !output.status.success() {
        return Err(format!(
            "report-history failed for {tip}: {}",
            String::from_utf8_lossy(&output.stderr)
        )
        .into());
    }
    if Instant::now() >= deadline {
        return Err("Report history deadline exhausted".into());
    }
    Ok(serde_json::from_slice(&output.stdout)?)
}

fn tags(refs: &Value) -> Result<BTreeMap<&str, &str>> {
    let mut tags = BTreeMap::new();
    for entry in refs.as_array().ok_or("missing report tags")? {
        let name = entry["ref"].as_str().ok_or("invalid report ref")?;
        let tag = name.strip_prefix("refs/tags/").unwrap_or(name);
        if let Ok(source) = version_source(tag, true, false) {
            if entry["object"]["type"] == "commit" && entry["object"]["sha"] == source {
                tags.insert(source, tag);
            }
        }
    }
    Ok(tags)
}

fn restore_version(
    reader: &mut Reader,
    recovery: &Recovery<'_>,
    tag: &str,
    wanted: &Names,
    restored: &mut Names,
    seed: Option<(&str, Instant)>,
) -> Result<bool> {
    let layout = reader.document(tag, "report-progress-v1.json")?;
    let owners = reader
        .document(tag, "report-compiler-owners-v1.json")?
        .filter(|v| !v.is_null() && v.as_object().is_none_or(|o| !o.is_empty()));
    let mut current = Recovery::new(
        recovery.root,
        recovery.modules,
        recovery.targets,
        version_source(tag, true, false)?,
        recovery.mathlib,
        recovery.destination,
    )?;
    current.projections = seed.is_none() && recovery.projections;
    let selected = layout
        .as_ref()
        .filter(|row| row.as_object().is_none_or(|o| !o.is_empty()))
        .map(|row| {
            matching(
                row,
                version_source(tag, true, false)?,
                current.mathlib,
                wanted,
                current.targets,
            )
        })
        .transpose()?;
    if owners.is_none() && selected.as_ref().is_none_or(|(_, s)| s.is_empty()) {
        return Ok(false);
    }
    if let Some((tip, deadline)) = seed {
        let source = version_source(tag, true, false)?;
        if tip != source {
            first_parents(reader, tip, Some(source), deadline)?;
        }
    }
    let prior = restored.len();
    if let Some(owners) = owners {
        restored.extend(current.owners(reader, &owners, wanted)?);
    }
    if let Some((rows, selections)) = selected {
        restored.extend(current.verified(reader, &rows, &selections)?);
    }
    Ok(restored.len() > prior)
}

fn protected_tip(reader: &Reader) -> Result<String> {
    let branch = reader.api("branches/dev")?;
    if branch["name"] != "dev" || branch["protected"] != true {
        return Err("invalid protected dev branch".into());
    }
    Ok(commit(
        branch["commit"]["sha"]
            .as_str()
            .ok_or("missing protected dev tip")?,
    )?
    .to_owned())
}

// A seed application is pinned to exactly one source. If the source is
// unfinished, validate that it lies on the tip's first-parent chain before
// opening a single shard. An empty layout never requests history.
pub(in crate::report_cache) fn seed_version(
    reader: &mut Reader,
    recovery: &mut Recovery<'_>,
    source: &str,
    wanted: &Names,
    limit: Instant,
) -> Result<Names> {
    let tip = protected_tip(reader)?;
    let tag = format!("lean-modules-{source}-report");
    let mut restored = Names::new();
    restore_version(
        reader,
        recovery,
        &tag,
        wanted,
        &mut restored,
        Some((&tip, limit)),
    )?;
    Ok(restored)
}

pub(super) fn early(
    recovery: &Recovery<'_>,
    mut wanted: Names,
    restored: &mut Names,
    versions: &mut Vec<String>,
) -> Result<()> {
    let deadline = Instant::now() + BUDGET;
    let mut reader = Reader::for_listing(deadline)?;
    let tip = protected_tip(&reader)?;
    let tip = tip.as_str();
    let marker = marker(&reader)?;
    if Some(tip) == marker.as_deref() {
        return Ok(());
    }
    let refs = reader.api("git/matching-refs/tags/lean-modules-")?;
    let tags = tags(&refs)?;
    if tags.keys().all(|s| Some(*s) == marker.as_deref()) {
        return Ok(());
    }
    let history = first_parents(&reader, tip, marker.as_deref(), deadline)?;
    let mut remaining = 5;
    for tag in history.iter().rev().filter_map(|s| tags.get(s.as_str())) {
        if reader.accepted(tag)? {
            continue;
        }
        if admit(
            false,
            restore_version(&mut reader, recovery, tag, &wanted, restored, None),
            tag,
        )? {
            versions.push((*tag).to_owned())
        }
        wanted.retain(|n| !restored.contains(n));
        remaining -= 1;
        if remaining == 0 || wanted.is_empty() {
            break;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn only_direct_plain_report_tags_enter_the_history_walk() -> Result<()> {
        let source = "a".repeat(40);
        let tag = format!("lean-modules-{source}-report");
        let entry = |tag: &str, kind: &str, sha: &str| json!({"ref":format!("refs/tags/{tag}"),"object":{"type":kind,"sha":sha}});
        let bad = json!([
            entry(&tag, "commit", &"b".repeat(40)),
            entry(&tag, "tag", &source),
            entry(&format!("{tag}-part-2"), "commit", &source),
            entry(&format!("lean-modules-{source}"), "commit", &source)
        ]);
        assert!(tags(&bad)?.is_empty());
        let good = json!([entry(&tag, "commit", &source)]);
        assert_eq!(
            tags(&good)?,
            BTreeMap::from([(source.as_str(), tag.as_str())])
        );
        Ok(())
    }
}
