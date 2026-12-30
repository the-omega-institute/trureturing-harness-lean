#![cfg(not(verus_keep_ghost))]
//! Inventory order is authoritative. A runtime prefix hit is only a hint.
use super::blob::{download, lookup, Location};
use super::transport::{retry, Failure, Remote, Result};
use super::{Phase, Progress};
use crate::cache::{self, Family, Hit, Plan, Selection};
use crate::policy::report_digest;
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
    sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed},
    thread,
};

// Workers can finish out of order. Consume their results in request order,
// especially across prefetched inventory pages.
fn parallel<'a, I: Sync, T: Send>(
    items: &'a [I],
    width: usize,
    f: impl Fn(&'a I) -> T + Sync,
) -> Vec<T> {
    if items.len() <= 1 {
        return items.iter().map(f).collect();
    }
    let next = AtomicUsize::new(0);
    thread::scope(|scope| {
        let work = || {
            let mut out = Vec::new();
            loop {
                let i = next.fetch_add(1, Relaxed);
                let Some(item) = items.get(i) else {
                    return out;
                };
                out.push((i, f(item)));
            }
        };
        let workers: Vec<_> = (0..width.min(items.len()))
            .map(|_| scope.spawn(work))
            .collect();
        let mut out: Vec<_> = workers
            .into_iter()
            .flat_map(|w| w.join().unwrap())
            .collect();
        out.sort_unstable_by_key(|(i, _)| *i);
        out.into_iter().map(|(_, v)| v).collect()
    })
}

fn inventory(
    remote: &impl Remote,
    selection: &mut Selection,
    first: Option<Value>,
    whole: bool,
) -> Result<()> {
    let mut next = 1;
    let mut last = 1u64;
    let mut initial = first;
    while !selection.done() {
        let pages = if let Some(page) = initial.take() {
            vec![Ok(page)]
        } else {
            let width = if whole { 4 } else { 1 };
            let ids: Vec<_> = (next..=last.max(next)).take(width).collect();
            let prefix = selection.request_prefix();
            parallel(&ids, width, |&index| remote.page(prefix, index))
        };
        for page in pages {
            let page = page.inspect_err(|failure| failure.inventory_error(next))?;
            if selection.page(&page).map_err(Failure::invalid)? {
                return Ok(());
            }
            // Totals size the next prefetch. Only a short page terminates a scan.
            if let Some(total) = page["total_count"]
                .as_u64()
                .filter(|&n| n <= 9_007_199_254_740_991)
            {
                last = total.div_ceil(100);
            }
            next += 1;
        }
    }
    Ok(())
}

pub(super) fn sources(remote: &impl Remote, request: &Value, path: &Path) -> Result<()> {
    let invalid = || Failure::invalid("Invalid Report catalog lookup");
    let id = request["id"].as_str().ok_or_else(invalid)?;
    let sources: Vec<String> =
        serde_json::from_value(request["sources"].clone()).map_err(|_| invalid())?;
    let mut sel = Selection::catalog(id, Some(&sources)).map_err(Failure::invalid)?;
    inventory(remote, &mut sel, None, false)?;
    let keys: BTreeMap<_, _> = sel
        .finish()
        .into_iter()
        .map(|hit| (hit.source, hit.key))
        .collect();
    fs::write(path, json!(keys).to_string())?;
    Ok(())
}

pub(super) struct Query<'a> {
    pub family: Family,
    pub source: Option<&'a str>,
    pub strict: bool,
    pub assigned: bool,
    pub pull: bool,
    pub final_lane: bool,
}

// Keep the field order of the existing on-disk hits.json receipt.
#[derive(serde::Serialize)]
struct Identity {
    sha256: String,
    bytes: u64,
    source: String,
}
struct Reader<'a, R> {
    remote: &'a R,
    version: String,
    temp: tempfile::TempDir,
    directory: &'a Path,
    strict: bool,
    unavailable: AtomicUsize,
}
type Entry = (Hit, Option<Location>);

impl<R: Remote> Reader<'_, R> {
    fn checkpoint(&self, hits: &BTreeMap<String, Identity>) -> Result<()> {
        let file = self.temp.path().join("hits.json");
        let encoded = serde_json::to_vec(hits)
            .map_err(|_| Failure::invalid("invalid Report cache checkpoint"))?;
        fs::write(&file, encoded)?;
        fs::rename(file, self.directory.join("hits.json"))?;
        Ok(())
    }
    fn restore(&self, entry: &Hit, hint: Option<&Location>) -> Result<bool> {
        let exact;
        let location = if let Some(value) = hint {
            value
        } else {
            let found = retry(self.remote, Phase::Lookup, || {
                lookup(self.remote, &entry.key, &self.version, None)
            })?;
            let Some(value) = found else {
                return Ok(false);
            };
            exact = value;
            &exact
        };
        if !entry.exact(Some(&location.key)) {
            return Ok(false);
        }
        let staged = self.temp.path().join(&entry.id);
        retry(self.remote, Phase::Download, || {
            download(
                self.remote,
                &location.url,
                entry,
                fs::File::create(&staged)?,
            )
        })?;
        fs::rename(staged, self.directory.join(format!("{}.tar.gz", entry.id)))?;
        Ok(true)
    }
    fn consume(&self, (hit, hint): &Entry) -> Result<Option<(String, Identity)>> {
        match self.restore(hit, hint.as_ref()) {
            Ok(true) => Ok(Some((
                hit.id.clone(),
                Identity {
                    sha256: hit.sha256.clone(),
                    bytes: hit.bytes,
                    source: hit.source.clone(),
                },
            ))),
            Ok(false) if self.strict => {
                Err(Failure::invalid("Listed protected catalog unavailable"))
            }
            Err(e) if self.strict => Err(e),
            Ok(false) => Ok(None),
            Err(e) => {
                self.unavailable(&e);
                Ok(None)
            }
        }
    }
    fn unavailable(&self, failure: &Failure) {
        if self.unavailable.fetch_add(1, Relaxed) == 0 {
            println!("Report cache read unavailable: {failure}");
        }
    }
    fn discover(&self, family: Family, ids: &[String]) -> Result<Vec<Entry>> {
        let hints = parallel(ids, 4, |id| {
            let key = family.prefix(id).map_err(Failure::invalid)?;
            let result = retry(self.remote, Phase::Lookup, || {
                lookup(self.remote, &key, &self.version, Some(&key))
            });
            match result {
                Ok(Some(hint)) => Ok(Some((id, hint))),
                Ok(None) => Ok(None),
                Err(e) => {
                    self.unavailable(&e);
                    Ok(None)
                }
            }
        });
        let hints: Vec<_> = hints
            .into_iter()
            .collect::<Result<Vec<_>>>()?
            .into_iter()
            .flatten()
            .collect();
        let searches = parallel(&hints, 4, |(id, hint)| {
            let mut query = Selection::prefix(family, id, &hint.key)?;
            if let Err(e) = inventory(self.remote, &mut query, None, false) {
                self.unavailable(&e);
            }
            query.finish().into_iter().next()
        });
        Ok(hints
            .into_iter()
            .zip(searches)
            .filter_map(|((_, hint), hit)| {
                let hit = hit?;
                let loc = hit.reuse.then_some(hint);
                Some((hit, loc))
            })
            .collect())
    }
}
impl Query<'_> {
    pub(super) fn get(
        &self,
        remote: &impl Remote,
        request: &Value,
        directory: &Path,
        mut progress: Progress,
    ) -> Result<()> {
        let family = self.family;
        let mut entries = Vec::new();
        let mut ids = Vec::new();
        if self.assigned {
            let invalid = || Failure::invalid("Invalid assigned report address");
            let mapping = request.as_object().ok_or_else(invalid)?;
            if family == Family::Catalog && (mapping.len() != 1 || self.source.is_none()) {
                return Err(Failure::invalid("Invalid assigned Report catalog lookup"));
            }
            for (id, key) in mapping {
                let hit =
                    cache::assigned(family, id, key.as_str().ok_or_else(invalid)?, self.source)
                        .map_err(Failure::invalid)?;
                entries.push((hit, None));
            }
        } else {
            let invalid = || Failure::invalid("Invalid report input key");
            let list = request.as_array().ok_or_else(invalid)?;
            if family == Family::Catalog && list.len() != 1 {
                return Err(Failure::invalid("Invalid Report catalog lookup"));
            }
            let mut seen = BTreeSet::new();
            for item in list {
                let id = item
                    .as_str()
                    .filter(|s| report_digest(s.as_bytes()))
                    .ok_or_else(invalid)?;
                if seen.insert(id) {
                    ids.push(id.to_owned());
                }
            }
        }
        let requested = entries.len() + ids.len();
        fs::create_dir_all(directory)?;
        let reader = Reader {
            remote,
            version: family.domain().version,
            directory,
            strict: self.strict,
            temp: tempfile::Builder::new()
                .prefix("pending-")
                .tempdir_in(directory)?,
            unavailable: AtomicUsize::new(0),
        };
        let mut hits = BTreeMap::new();
        reader.checkpoint(&hits)?;
        let mut checkpoint = |hits: &BTreeMap<String, Identity>| {
            reader.checkpoint(hits)?;
            progress.log("download", || {
                json!({"requested":requested,"downloaded":hits.len(),
                "unavailable":reader.unavailable.load(Relaxed)})
            });
            Ok::<_, Failure>(())
        };

        if !self.assigned && family == Family::Catalog {
            let sources = self.source.map(|s| [s.to_owned()]);
            let mut selection = Selection::catalog(&ids[0], sources.as_ref().map(|s| s.as_slice()))
                .map_err(Failure::invalid)?;
            inventory(remote, &mut selection, None, false)?;
            entries.extend(selection.finish().into_iter().map(|v| (v, None)));
        } else if !self.assigned {
            let mut plan = cache::plan(family, ids.len(), self.pull, self.final_lane);
            let mut first = None;
            if plan == Plan::Probe {
                match remote.page(family.domain().prefix, 1) {
                    Ok(page) => {
                        let total = page["total_count"].as_u64();
                        plan = cache::after_probe(ids.len(), total);
                        println!("Final Report cache lookup: {requested} inputs, catalog size {total:?}, plan {plan:?}");
                        first = Some(page);
                    }
                    Err(e) => {
                        reader.unavailable(&e);
                        return Ok(());
                    }
                }
            }
            match plan {
                Plan::Prefix => entries = reader.discover(family, &ids)?,
                Plan::Whole => {
                    let mut selection = Selection::whole(family, &ids).map_err(Failure::invalid)?;
                    if let Err(e) = inventory(remote, &mut selection, first, true) {
                        reader.unavailable(&e);
                    }
                    entries.extend(selection.finish().into_iter().map(|v| (v, None)));
                }
                Plan::PerInput => {
                    let exhausted = AtomicBool::new(false);
                    for chunk in ids.chunks(16) {
                        let result = parallel(chunk, 8, |id| {
                            if exhausted.load(Relaxed) {
                                return Ok(None);
                            }
                            let mut selection =
                                Selection::one(family, id).map_err(Failure::invalid)?;
                            if let Err(e) = inventory(remote, &mut selection, None, false) {
                                reader.unavailable(&e);
                                if super::stop_search(self.final_lane, e.status) {
                                    exhausted.store(true, Relaxed);
                                }
                            }
                            match selection.finish().pop() {
                                Some(hit) => reader.consume(&(hit, None)),
                                None => Ok(None),
                            }
                        });
                        for row in result {
                            hits.extend(row?);
                        }
                        checkpoint(&hits)?;
                        if exhausted.load(Relaxed) {
                            break;
                        }
                    }
                }
                Plan::Probe => unreachable!("the first page resolves the search plan"),
            }
        }
        for chunk in entries.chunks(8) {
            for row in parallel(chunk, 4, |entry| reader.consume(entry)) {
                hits.extend(row?);
            }
            checkpoint(&hits)?;
        }
        println!(
            "Report Actions Cache lookup {}",
            json!({"requested":requested,
           "downloaded":hits.len(),"unavailable":reader.unavailable.load(Relaxed)})
        );
        Ok(())
    }
}
