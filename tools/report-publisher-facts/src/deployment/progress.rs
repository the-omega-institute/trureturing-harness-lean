//! Read progress from the selected Report run. A legacy group only supplies
//! coverage for the members whose current inputs still match its layout.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> (uploaded && bytes > 0 && digest),
))]
fn published(uploaded: bool, bytes: u64, digest: bool) -> bool {
    uploaded && bytes > 0 && digest
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> (commit && source && (primary || numbered)),
))]
fn part(commit: bool, source: bool, primary: bool, numbered: bool) -> bool {
    commit && source && (primary || numbered)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> (uploaded && (!physical || same_input)),
))]
fn covered(uploaded: bool, physical: bool, same_input: bool) -> bool {
    uploaded && (!physical || same_input)
}

#[cfg_attr(verus_keep_ghost, verus_spec(active => ensures
    active == (if current {Some(true)} else if backlog {Some(false)} else {None}),
))]
fn phase(current: bool, backlog: bool) -> Option<bool> {
    if current {
        Some(true)
    } else if backlog {
        Some(false)
    } else {
        None
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) use runtime::snapshot;

#[cfg(not(verus_keep_ghost))]
mod runtime {
    use super::super::{lifecycle, members, summary, Api, Result, REPO};
    use serde_json::{Map, Value};
    use std::{
        collections::{BTreeMap, BTreeSet},
        io::{Cursor, Read},
    };

    pub(crate) fn snapshot(
        api: &mut dyn Api,
        run: u64,
        attempt: u64,
    ) -> Result<Option<(String, String)>> {
        let mut jobs = lifecycle::attempt_jobs(api, run, attempt)?;
        for job in &mut jobs {
            if let Some(name) = job["name"]
                .as_str()
                .ok_or("missing job name")?
                .strip_prefix("writer / ")
            {
                job["name"] = Value::from(name.to_owned());
            }
        }
        let active: Vec<_> = jobs
            .iter()
            .filter(|j| j["status"] == "queued" || j["status"] == "in_progress")
            .filter_map(|j| j["name"].as_str())
            .collect();
        let has = |prefix: &str| active.iter().any(|n| n.starts_with(prefix));
        let phase = match super::phase(has("current / "), has("backlog / ")) {
            Some(true) => "current",
            Some(false) => "backlog",
            None => return Ok(None),
        };
        let stages: BTreeSet<_> = active
            .iter()
            .filter_map(|n| {
                let (owner, name) = n.split_once(" / ")?;
                (owner == phase).then_some(name.split_whitespace().next()?)
            })
            .collect();
        let stage = [
            "confirm",
            "publish",
            "compiler-ready",
            "coordinate",
            "progress",
            "prepare",
            "pin",
            "backfill-final-units",
            "cache-published-reports",
        ]
        .into_iter()
        .find(|s| stages.contains(s))
        .unwrap_or(phase);
        let activity = format!("{phase}/{stage}");
        let attempt_url =
            format!("https://github.com/{REPO}/actions/runs/{run}/attempts/{attempt}");
        let Some(source) = source_pin(api, run, phase)? else {
            return Ok(Some((activity, attempt_url)));
        };
        let label = format!("{activity} {}", &source[..7]);
        let tag = format!("lean-modules-{source}-report");
        let tags = matching_tags(api, &tag, &source)?;
        if !tags.contains(&tag) {
            return Ok(Some((label, attempt_url)));
        }
        let release_url = format!("https://github.com/{REPO}/releases/tag/{tag}");
        let mut assets = members::release_assets(api, &tag)?;
        let legacy = members::read_layout(api, &assets, "report-progress-v1.json", &source)?;
        let owners = members::read_layout(
            api,
            &assets,
            crate::publication_policy::REPORT_OWNERS_ASSET,
            &source,
        )?;
        if legacy.is_none() && owners.is_none() {
            return Ok(Some((label, release_url)));
        }
        for extra in tags.into_iter().filter(|s| s != &tag) {
            assets.extend(members::release_assets(api, &extra)?);
        }
        let created = |a: &Value| a["created_at"].as_str().unwrap_or_default().to_owned();
        assets.sort_by_cached_key(created);
        let mut rows = BTreeMap::new();
        for asset in &assets {
            let digest = asset["digest"]
                .as_str()
                .and_then(|s| s.strip_prefix("sha256:"))
                .is_some_and(|s| crate::policy::report_digest(s.as_bytes()));
            if super::published(
                asset["state"] == "uploaded",
                asset["size"].as_u64().unwrap_or(0),
                digest,
            ) {
                rows.insert(asset["name"].as_str().ok_or("missing asset name")?, asset);
            }
        }
        let mut old = BTreeMap::new();
        if let Some(layout) = &legacy {
            if let Some(groups) = layout.get("groups") {
                for group in groups.as_object().ok_or("invalid early groups")?.values() {
                    old.insert(
                        group["asset"].as_str().ok_or("missing early asset")?,
                        group_members(group)?,
                    );
                }
            }
        }
        let mut keys = BTreeMap::new();
        let mut namespaces = BTreeSet::new();
        let mut groups = vec![];
        if let Some(layout) = &owners {
            if layout["layout_kind"] != "compiler-owners" {
                return Err("unexpected physical report layout".into());
            }
            for (name, group) in layout["groups"]
                .as_object()
                .ok_or("missing report groups")?
            {
                namespaces.insert(name.as_str());
                let members = group_members(group)?;
                groups.push(members);
                for (name, key) in members {
                    keys.insert(
                        name.clone(),
                        key.as_str().ok_or("missing Report member key")?.to_owned(),
                    );
                }
            }
        }
        let mut seen = BTreeSet::new();
        let mut uploaded = 0;
        let mut total = 0;
        let mut last = "";
        for (asset, members) in &old {
            let row = rows.get(asset);
            total += members.len();
            if let Some(row) = row {
                uploaded += 1;
                last = last.max(
                    row["created_at"]
                        .as_str()
                        .ok_or("missing upload timestamp")?,
                );
            }
            for (name, key) in *members {
                if super::covered(
                    row.is_some(),
                    owners.is_some(),
                    keys.get(name)
                        .is_some_and(|k| key.as_str() == Some(k.as_str())),
                ) {
                    seen.insert(name.clone());
                }
            }
        }
        let Some(layout) = owners.as_ref() else {
            let when = if last.is_empty() { "none" } else { last };
            return Ok(Some((format!("{label} | {uploaded}/{} early groups | {}/{total} modules | last upload {when}",
                old.len(),seen.len()),release_url)));
        };
        for name in keys.keys() {
            let mut ns = name.as_str();
            while !ns.is_empty() {
                namespaces.insert(ns);
                ns = ns.rsplit_once('.').map(|(parent, _)| parent).unwrap_or("");
            }
        }
        let prefix = format!(
            "{}-",
            layout["mathlib_version"]
                .as_str()
                .ok_or("missing mathlib version")?
        );
        let mut physical = vec![];
        for (name, asset) in rows {
            if name
                .strip_prefix(&prefix)
                .and_then(|n| n.strip_suffix(".tar.gz-report"))
                .is_some_and(|n| namespaces.contains(n))
            {
                last = last.max(
                    asset["created_at"]
                        .as_str()
                        .ok_or("missing upload timestamp")?,
                );
                physical.push(asset.clone());
            }
        }
        let mathlib = layout["mathlib"]
            .as_str()
            .ok_or("missing Mathlib revision")?;
        let pending = members::count_members(api, &source, mathlib, &keys, &mut seen, &physical)?;
        let full = groups
            .iter()
            .filter(|g| g.keys().all(|n| seen.contains(n)))
            .count();
        let observation = summary::Progress {
            run,
            attempt,
            phase,
            stage,
            label,
            source: &source,
            attempt_url,
            release_url,
            keys: &keys,
            pending,
            seen: seen.len(),
            physical: physical.len(),
            last,
            full,
            groups: groups.len(),
        };
        Ok(Some(observation.render(api, jobs)?))
    }

    fn group_members(group: &Value) -> Result<&Map<String, Value>> {
        group["members"]
            .as_object()
            .ok_or_else(|| "missing group members".into())
    }

    fn source_pin(api: &mut dyn Api, run: u64, phase: &str) -> Result<Option<String>> {
        let name = format!("report-pin-{phase}-{run}");
        let rows = api.api(
            &format!("actions/runs/{run}/artifacts?name={name}&per_page=100"),
            None,
            false,
        )?;
        let mut matches = rows["artifacts"]
            .as_array()
            .ok_or("missing Report pins")?
            .iter()
            .filter(|row| {
                row["name"] == name && row["expired"] == false && row["workflow_run"]["id"] == run
            });
        let Some(pin) = matches.next() else {
            return Ok(None);
        };
        if matches.next().is_some() {
            return Err("duplicate report source pin".into());
        }
        let id = pin["id"].as_u64().ok_or("missing pin id")?;
        let data = api.download(&format!("actions/artifacts/{id}/zip"), false)?;
        let mut zip = zip::ZipArchive::new(Cursor::new(data))?;
        if zip.len() != 1 {
            return Err("unexpected report source pin".into());
        }
        let entry = zip.by_index(0)?;
        if entry.name()? != "selection.json" || entry.size() > 4096 {
            return Err("unexpected report source pin".into());
        }
        let mut bytes = vec![];
        entry.take(4097).read_to_end(&mut bytes)?;
        if bytes.len() > 4096 {
            return Err("oversize report source pin".into());
        }
        let pin: Value = serde_json::from_slice(&bytes)?;
        let source = pin.get("source").ok_or("missing report source")?;
        if source.is_null() || source == "" {
            return Ok(None);
        }
        let sha = source
            .as_str()
            .filter(|s| lifecycle::revision(s.as_bytes()))
            .ok_or("invalid report source")?;
        Ok(Some(sha.to_owned()))
    }

    fn matching_tags(api: &mut dyn Api, tag: &str, source: &str) -> Result<BTreeSet<String>> {
        let refs = api.api(&format!("git/matching-refs/tags/{tag}"), None, false)?;
        let mut tags = BTreeSet::new();
        for row in refs.as_array().ok_or("missing Report tags")? {
            let Some(name) = row["ref"]
                .as_str()
                .and_then(|s| s.strip_prefix("refs/tags/"))
            else {
                continue;
            };
            let numbered = name
                .strip_prefix(tag)
                .and_then(|s| s.strip_prefix("-part-"))
                .is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()));
            if super::part(
                row["object"]["type"] == "commit",
                row["object"]["sha"] == source,
                name == tag,
                numbered,
            ) {
                tags.insert(name.to_owned());
            }
        }
        Ok(tags)
    }
}
