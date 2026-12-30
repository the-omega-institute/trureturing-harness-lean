//! Prefer the latest assignment bound to this publisher. The historical
//! module cache sample covers current inputs regardless of creation source.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> (source && attempt && run && batch > 0 && !expired),
))]
fn assignment(source: bool, attempt: bool, run: bool, batch: u64, expired: bool) -> bool {
    source && attempt && run && batch > 0 && !expired
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> (dev && version && expected),
))]
fn record(dev: bool, version: bool, expected: bool) -> bool {
    dev && version && expected
}

#[cfg_attr(verus_keep_ghost, verus_spec(next => ensures
    rows < 100 ==> next == Some(2u64),
    rows >= 100 && page == 1 ==> next == Some(cursor),
    rows >= 100 && page != 1 && page < u64::MAX ==> (next matches Some(n) && n == page + 1),
    rows >= 100 && page == u64::MAX ==> next.is_none(),
))]
fn advance(page: u64, rows: usize, cursor: u64) -> Option<u64> {
    if rows < 100 {
        Some(2)
    } else if page == 1 {
        Some(cursor)
    } else {
        page.checked_add(1)
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) use runtime::{modules, units};

#[cfg(not(verus_keep_ghost))]
mod runtime {
    use super::super::{mark_updated, Api, Result};
    use crate::report_inventory::native::Domain;
    use serde_json::{json, Value};
    use std::{
        collections::{BTreeMap, BTreeSet},
        env, fs,
        path::{Path, PathBuf},
    };

    type Counters = [u64; 4];

    fn label(name: &str) -> Option<(u64, &str, Counters)> {
        let (batch, rest) = name.split_once("-source-")?;
        if batch.starts_with('0') || !batch.bytes().all(|v| v.is_ascii_digit()) {
            return None;
        }
        let (source, mut rest) = rest.split_at_checked(40)?;
        let mut counts = [0; 4];
        for (slot, part) in counts
            .iter_mut()
            .zip(["-ready-", "-cached-", "-modules-", "-shards-"])
        {
            rest = rest.strip_prefix(part)?;
            let end = rest.bytes().take_while(u8::is_ascii_digit).count();
            *slot = rest[..end].parse().ok()?;
            rest = &rest[end..];
        }
        if !rest.is_empty() {
            return None;
        }
        Some((batch.parse().ok()?, source, counts))
    }

    pub(crate) fn units(
        api: &mut dyn Api,
        run: u64,
        attempt: u64,
        phase: &str,
        source: &str,
    ) -> Result<Option<(Counters, String)>> {
        let listing = api.api(
            &format!("actions/runs/{run}/artifacts?per_page=100"),
            None,
            false,
        )?;
        let prefix = format!("report-work-{phase}-");
        let mut best = None;
        for artifact in listing["artifacts"]
            .as_array()
            .ok_or("invalid assignment list")?
        {
            let name = artifact["name"].as_str().ok_or("missing artifact name")?;
            let Some((owner, worker)) = name.strip_prefix(&prefix).and_then(|s| s.split_once('-'))
            else {
                continue;
            };
            let Some((batch, pinned, counts)) = label(worker) else {
                continue;
            };
            if super::assignment(
                pinned == source,
                owner == attempt.to_string(),
                artifact["workflow_run"]["id"] == run,
                batch,
                artifact["expired"] != false,
            ) {
                let time = artifact["created_at"]
                    .as_str()
                    .ok_or("missing assignment time")?;
                let row = (batch, counts, time);
                best = Some(best.map_or(row, |old| row.max(old)));
            }
        }
        Ok(best.map(|(_, counts, stamp)| (counts, stamp.to_owned())))
    }

    pub(crate) type Sample = (usize, Option<[String; 2]>);

    pub(crate) fn modules(
        api: &mut dyn Api,
        source: &str,
        keys: &BTreeMap<String, String>,
    ) -> Result<Sample> {
        let path = env::var_os("REPORT_OBSERVER_CACHE")
            .filter(|v| !v.is_empty())
            .map(|root| PathBuf::from(root).join(source).join("report-cache.json"));
        let (sample, changed) = observe_cache(api, keys, path.as_deref())?;
        if changed {
            mark_updated()?;
        }
        Ok(sample)
    }

    pub(crate) fn observe_cache(
        api: &mut dyn Api,
        keys: &BTreeMap<String, String>,
        state: Option<&Path>,
    ) -> Result<(Sample, bool)> {
        let expected: BTreeMap<_, _> = keys
            .iter()
            .map(|(name, key)| (key.as_str(), name.as_str()))
            .collect();
        let prior: Value = match state.filter(|path| path.is_file()) {
            Some(path) => serde_json::from_slice(&fs::read(path)?)?,
            None => json!({}),
        };
        let mut seen = BTreeSet::new();
        if let Some(known) = prior.get("seen") {
            for key in known.as_array().ok_or("invalid cached module keys")? {
                if let Some(value) = key.as_str().filter(|k| expected.contains_key(k)) {
                    seen.insert(value.to_owned());
                }
            }
        }
        let mut newest: Option<[String; 2]> = serde_json::from_value(prior["newest"].clone())?;
        let mut cursor = prior["cursor"].as_u64().unwrap_or(2).max(2);
        let domain = Domain::new(false);
        // The observer samples keys. An address with no separate size_in_bytes
        // is still evidence of an upload, but never authorizes a restore.
        let attempt = (|| -> Result<()> {
            for index in 0..=5 {
                let page = if index == 0 { 1 } else { cursor };
                let path=format!("actions/caches?ref=refs%2Fheads%2Fdev&key={}&sort=created_at&direction=desc&per_page=100&page={page}",domain.prefix);
                let reply = api.api(&path, None, false)?;
                let rows = reply["actions_caches"]
                    .as_array()
                    .ok_or("missing cache entries")?;
                for row in rows {
                    let key = row["key"].as_str().ok_or("missing address")?;
                    let Some((id, _)) = domain.parts(key) else {
                        continue;
                    };
                    let name = expected.get(id);
                    if super::record(
                        row["ref"] == "refs/heads/dev",
                        row["version"] == domain.version,
                        name.is_some(),
                    ) {
                        seen.insert(id.to_owned());
                        let stamp = row["created_at"].as_str().ok_or("missing cache time")?;
                        let observed =
                            [stamp.to_owned(), name.ok_or("missing module")?.to_string()];
                        if newest.as_ref().is_none_or(|prior| prior < &observed) {
                            newest = Some(observed);
                        }
                    }
                }
                cursor = super::advance(page, rows.len(), cursor).ok_or("invalid cache cursor")?;
                if rows.len() < 100 {
                    break;
                }
            }
            Ok(())
        })();
        if let Err(error) = attempt {
            eprintln!("Report cache sample incomplete: {error}");
        }
        let sample = json!({"seen":seen, "newest":newest,"cursor":cursor});
        let mut changed = false;
        if let Some(path) = state.filter(|_| sample != prior) {
            fs::create_dir_all(path.parent().ok_or("missing cache directory")?)?;
            fs::write(path, serde_json::to_vec(&sample)?)?;
            changed = true;
        }
        Ok(((seen.len(), newest), changed))
    }
}
