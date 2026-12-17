#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed <==> (!occupied && available && (!published || (!coherent && !cached))),
))]
fn physical_owner(
    occupied: bool,
    available: bool,
    published: bool,
    coherent: bool,
    cached: bool,
) -> bool {
    !occupied && available && !(published && (coherent || cached))
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed <==> (!occupied && available && !cached),
))]
fn compiler_unit(occupied: bool, available: bool, cached: bool) -> bool {
    !occupied && available && !cached
}

#[cfg_attr(verus_keep_ghost, verus_spec(split => ensures
    split <==> (count > 0 && total > 64 && (count >= limit || missing > 64)),
))]
fn new_batch(count: usize, total: usize, limit: usize, missing: usize) -> bool {
    count > 0 && total > 64 && (count >= limit || missing > 64)
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed <==> (sources == 1 && published == size && size > 0),
))]
fn movable(sources: usize, published: usize, size: usize) -> bool {
    size > 0 && sources == 1 && published == size
}

#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed <==> (after < before),
))]
fn fewer_downloads(before: usize, after: usize) -> bool {
    after < before
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::*;

#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::archives::dispatch_capacity;
    use serde_json::{json, Value};
    use std::collections::{BTreeMap, BTreeSet};
    use std::error::Error;

    type Names = BTreeSet<String>;
    type Groups = BTreeMap<String, Names>;

    fn batches(
        lanes: &mut Vec<Value>,
        workers: usize,
        groups: Groups,
        reusable: &Names,
        limit: usize,
        units: bool,
    ) {
        let mut keys = Vec::new();
        let mut names = Names::new();
        let mut missing = 0;
        let lane = |keys: &[String], names: &Names| {
            if units {
                json!({"modules": names, "owners": [], "units": keys})
            } else {
                json!({"modules": names, "owners": keys})
            }
        };
        for (key, members) in groups {
            let cold = members.difference(reusable).count();
            // A single large owner stays intact. Warm owners can share its worker.
            if super::new_batch(
                keys.len(),
                names.len() + members.len(),
                limit,
                missing + cold,
            ) {
                lanes.push(lane(&keys, &names));
                if lanes.len() == workers {
                    return;
                }
                names.clear();
                keys.clear();
                missing = 0;
            }
            names.extend(members);
            keys.push(key);
            missing += cold;
        }
        if !keys.is_empty() {
            lanes.push(lane(&keys, &names));
        }
    }

    pub(crate) fn assign(request: Value) -> Result<Value, Box<dyn Error>> {
        type Request = (
            usize,
            usize,
            Groups,
            Names,
            Names,
            Names,
            Names,
            Groups,
            Names,
            Option<Vec<(String, Names)>>,
            Groups,
        );
        let (
            workers,
            limit,
            inputs,
            usable,
            cached,
            restorable,
            mut reserved,
            physical,
            published,
            units,
            layout,
        ): Request = serde_json::from_value(request)?;
        if !dispatch_capacity(workers, 0) || !(1..=64).contains(&limit) {
            return Err("invalid report wave bounds".into());
        }
        let mut reusable = cached.clone();
        reusable.extend(restorable);
        let mut uploaded = Names::new();
        for key in &published {
            uploaded.extend(
                physical
                    .get(key)
                    .ok_or("unknown published owner")?
                    .iter()
                    .cloned(),
            );
        }
        reusable.extend(uploaded.iter().cloned());
        let mut available = reusable.clone();
        available.extend(
            inputs
                .into_iter()
                .filter_map(|(key, deps)| deps.is_subset(&usable).then_some(key)),
        );
        let mut packs = Groups::new();
        for (key, members) in physical {
            if !members.is_empty()
                && super::physical_owner(
                    !members.is_disjoint(&reserved),
                    members.is_subset(&available),
                    published.contains(&key),
                    units.is_some(),
                    members.is_subset(&cached),
                )
            {
                reserved.extend(members.iter().cloned());
                packs.insert(key, members);
            }
        }
        let mut lanes = Vec::new();
        batches(&mut lanes, workers, packs, &reusable, limit, false);
        if lanes.len() == workers {
            return Ok(json!(lanes));
        }
        if let Some(units) = units {
            // Reservation follows compiler receipt order. Dispatch is sorted by key.
            let mut ready = Groups::new();
            for (key, members) in units {
                if super::compiler_unit(
                    !members.is_disjoint(&reserved),
                    members.is_subset(&available),
                    members.is_subset(&cached),
                ) {
                    reserved.extend(members.iter().cloned());
                    if ready.insert(key, members).is_some() {
                        return Err("duplicate report unit".into());
                    }
                }
            }
            batches(&mut lanes, workers, ready, &reusable, 1, true);
        } else {
            let mut batch = Vec::new();
            for name in layout.into_values().flatten() {
                if available.contains(&name)
                    && !cached.contains(&name)
                    && !uploaded.contains(&name)
                    && reserved.insert(name.clone())
                {
                    batch.push(name);
                    if batch.len() == 64 {
                        lanes.push(json!({"modules": batch, "owners": []}));
                        batch.clear();
                        if lanes.len() == workers {
                            break;
                        }
                    }
                }
            }
            if !batch.is_empty() {
                lanes.push(json!({"modules": batch, "owners": []}));
            }
        }
        Ok(json!(lanes))
    }

    pub(crate) fn group_reads(request: Value) -> Result<Value, Box<dyn Error>> {
        type Unit = (String, Vec<(String, Option<String>)>);
        let lanes: Vec<Vec<Unit>> = serde_json::from_value(request)?;
        let mut sources = BTreeMap::new();
        let mut members = BTreeMap::new();
        let mut by_size: BTreeMap<usize, Vec<&str>> = BTreeMap::new();
        let mut before = Vec::new();
        for lane in &lanes {
            let mut batch = Vec::new();
            for (key, rows) in lane {
                let key = key.as_str();
                let groups: BTreeSet<_> = rows.iter().filter_map(|(_, g)| g.as_deref()).collect();
                let known = rows.iter().filter(|(_, g)| g.is_some()).count();
                if super::movable(groups.len(), known, rows.len()) {
                    by_size.entry(rows.len()).or_default().push(key);
                }
                if sources.insert(key, groups).is_some() {
                    return Err("duplicate lane unit".into());
                }
                members.insert(key, rows);
                batch.push(key);
            }
            before.push(batch);
        }
        let mut replacement = BTreeMap::new();
        for keys in by_size.into_values() {
            let mut ordered = keys.clone();
            ordered.sort_by_key(|key| (sources[key].first(), *key));
            replacement.extend(keys.into_iter().zip(ordered));
        }
        let mut after = before.clone();
        for key in after.iter_mut().flatten() {
            if let Some(next) = replacement.get(key) {
                *key = next;
            }
        }
        let downloads = |batches: &[Vec<&str>]| -> usize {
            batches
                .iter()
                .map(|keys| {
                    keys.iter()
                        .flat_map(|key| &sources[key])
                        .collect::<BTreeSet<_>>()
                        .len()
                })
                .sum()
        };
        if !super::fewer_downloads(downloads(&before), downloads(&after)) {
            return Ok(json!([]));
        }
        let result: Vec<_> = after
            .into_iter()
            .map(|keys| {
                let mut names: Vec<_> = keys
                    .iter()
                    .flat_map(|key| members[key].iter().map(|(n, _)| n))
                    .collect();
                names.sort();
                (keys, names)
            })
            .collect();
        Ok(json!(result))
    }
}
