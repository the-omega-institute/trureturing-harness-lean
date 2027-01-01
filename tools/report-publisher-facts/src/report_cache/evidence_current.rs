//! Confirm current-source Report groups against their Release archives.
use std::collections::{BTreeMap, BTreeSet};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// A replacement keeps the group's position in the layout. New physical groups
// follow the layout groups when resolving asset names to groups.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires vstd::laws_cmp::obeys_cmp::<K>(),
    ensures groups@ == old(groups)@.insert(group, row),
        order@ == if old(groups)@.contains_key(group) {
            old(order)@
        } else {
            old(order)@.push(group)
        },
))]
fn overlay<K: Copy + Ord, V>(groups: &mut BTreeMap<K, V>, order: &mut Vec<K>, group: K, row: V) {
    if groups.insert(group, row).is_none() {
        order.push(group);
    }
}

// The primary tag has already been checked. Inspect a part's tag only if its
// catalog contains a requested asset.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires wanted && !primary ==> check.requires(()),
    ensures
        (result == Ok::<bool, E>(false)) == !wanted,
        wanted && primary ==> result == Ok::<bool, E>(true),
        wanted && !primary ==> match result {
            Ok(keep) => keep && check.ensures((), Ok::<(), E>(())),
            Err(error) => check.ensures((), Err::<(), E>(error)),
        },
))]
fn admit_catalog<E>(
    wanted: bool,
    primary: bool,
    check: impl FnOnce() -> Result<(), E>,
) -> Result<bool, E> {
    if !wanted {
        return Ok(false);
    }
    if !primary {
        check()?;
    }
    Ok(true)
}

enum HeaderEvidence<E> {
    Known,
    Matched,
    Different,
    Unavailable(E),
}

#[cfg_attr(verus_keep_ghost, verus_spec(evidence =>
    requires !known ==> read.requires(()), vstd::laws_cmp::obeys_cmp::<String>(),
    ensures
        published@ == if physical && (evidence is Known || evidence is Matched) {
            old(published)@.insert(group)
        } else { old(published)@ },
        published@.contains(group) && !old(published)@.contains(group) ==>
            physical && (known || read.ensures((), Ok::<bool, E>(true))),
        (evidence is Known) == known,
        !known ==> match evidence {
            HeaderEvidence::Known => false,
            HeaderEvidence::Matched => read.ensures((), Ok::<bool, E>(true)),
            HeaderEvidence::Different => read.ensures((), Ok::<bool, E>(false)),
            HeaderEvidence::Unavailable(error) => read.ensures((), Err::<bool, E>(error)),
        },
))]
fn corroborate<E>(
    published: &mut BTreeSet<String>,
    group: String,
    physical: bool,
    known: bool,
    read: impl FnOnce() -> Result<bool, E>,
) -> HeaderEvidence<E> {
    let evidence = if known {
        HeaderEvidence::Known
    } else {
        match read() {
            Ok(true) => HeaderEvidence::Matched,
            Ok(false) => return HeaderEvidence::Different,
            Err(error) => return HeaderEvidence::Unavailable(error),
        }
    };
    if physical {
        published.insert(group);
    }
    evidence
}

#[cfg(not(verus_keep_ghost))]
pub(super) use native::catalog_rows;
#[cfg(not(verus_keep_ghost))]
pub(crate) use native::current;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{admit_catalog, corroborate, overlay, BTreeMap, HeaderEvidence};
    use crate::{
        archives::{candidates, Candidate},
        inputs::early_groups,
        report_cache::evidence::{Checkpoints, Header, Result},
    };
    use serde_json::{json, Value};
    use std::collections::BTreeSet;

    pub(in crate::report_cache) fn catalog_rows(
        remote: &mut impl Checkpoints,
        version: &str,
        source: &str,
        wanted: BTreeMap<&str, &str>,
    ) -> Result<(
        Vec<Candidate>,
        BTreeMap<String, crate::report_cache::base::Catalog>,
    )> {
        remote.check_tag(version, source)?;
        let mut catalogs = BTreeMap::new();
        let mut rows: Vec<Candidate> = Vec::new();
        for tag in remote.parts(version)? {
            let Some(catalog) = remote.assets(&tag)? else {
                continue;
            };
            let matching: Vec<_> = wanted
                .iter()
                .filter_map(|(&asset, &group)| catalog.get(asset).map(|row| (group, row)))
                .collect();
            match admit_catalog(!matching.is_empty(), tag == version, || {
                remote.check_tag(&tag, source)
            }) {
                Ok(true) => (),
                Ok(false) => continue,
                Err(error) if crate::final_report::interrupted(error.as_ref()) => {
                    return Err(error)
                }
                Err(error) => {
                    eprintln!("Report part {tag} unavailable: {error}");
                    continue;
                }
            }
            for (group, row) in matching {
                rows.push((
                    group.to_owned(),
                    tag.clone(),
                    row["state"].clone(),
                    row["size"].clone(),
                    row["digest"].clone(),
                ));
            }
            catalogs.insert(tag, catalog);
        }
        Ok((rows, catalogs))
    }

    pub(crate) fn current(
        remote: &mut impl Checkpoints,
        source: &str,
        mathlib: &str,
        keys: &BTreeMap<String, String>,
        physical: &BTreeMap<String, Value>,
        headers: &mut BTreeSet<Header>,
    ) -> Result<(BTreeSet<String>, BTreeSet<String>)> {
        let version = format!("lean-modules-{source}-report");
        let legacy: Vec<(String, Value, serde::de::IgnoredAny)> = match remote.layout(&version)? {
            Some(layout) => {
                serde_json::from_value(early_groups(json!([layout, source, mathlib, keys]))?)?
            }
            None => Vec::new(),
        };
        let mut groups = BTreeMap::new();
        let mut order = Vec::new();
        for (group, row, _) in &legacy {
            overlay(&mut groups, &mut order, group.as_str(), row);
        }
        for (group, row) in physical {
            overlay(&mut groups, &mut order, group.as_str(), row);
        }
        let mut legacy_names = BTreeSet::new();
        let mut published = BTreeSet::new();
        if order.is_empty() {
            return Ok((legacy_names, published));
        }

        let mut wanted = BTreeMap::new();
        for group in order {
            let asset = groups[group]["asset"]
                .as_str()
                .ok_or("missing Report asset name")?;
            wanted.insert(asset, group);
        }
        let (rows, catalogs) = catalog_rows(remote, &version, source, wanted)?;
        let (selected, conflicts) = candidates(&rows);
        for group in conflicts {
            eprintln!("Conflicting early Report addresses for {group}");
        }
        for (group, (tag, bytes, sha256)) in selected {
            let shard = groups[group];
            let asset = shard["asset"].as_str().ok_or("missing Report asset name")?;
            let fingerprint = shard["fingerprint"]
                .as_str()
                .ok_or("missing Report fingerprint")?;
            // Use the same catalog row that supplied the selected address.
            let row = catalogs
                .get(tag)
                .and_then(|catalog| catalog.get(asset))
                .ok_or("selected Report asset missing from its catalog")?;
            let identity = (
                group.to_owned(),
                sha256.to_owned(),
                bytes,
                fingerprint.to_owned(),
            );
            let current = physical.contains_key(group);
            match corroborate(
                &mut published,
                group.to_owned(),
                current,
                headers.contains(&identity),
                || remote.matches(tag, asset, row, sha256, fingerprint),
            ) {
                HeaderEvidence::Known => (),
                HeaderEvidence::Matched => {
                    headers.insert(identity);
                }
                HeaderEvidence::Different => continue,
                HeaderEvidence::Unavailable(error) => {
                    eprintln!("Report header for {group} unavailable: {error}");
                    continue;
                }
            }
            if !current {
                let members: Vec<String> = serde_json::from_value(shard["members"].clone())?;
                legacy_names.extend(members);
            }
        }
        Ok((legacy_names, published))
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use crate::report_cache::base::Catalog;
        use std::{cell::RefCell, sync::Arc};

        #[derive(Default)]
        struct Remote {
            layout: Option<Value>,
            parts: Vec<String>,
            catalogs: BTreeMap<String, Catalog>,
            bad_tag: Option<String>,
            bad_catalog: Option<String>,
            checked: Vec<String>,
            headers: RefCell<Vec<String>>,
        }

        impl Checkpoints for Remote {
            fn layout(&mut self, _: &str) -> Result<Option<Value>> {
                Ok(self.layout.clone())
            }

            fn check_tag(&mut self, tag: &str, _: &str) -> Result<()> {
                self.checked.push(tag.to_owned());
                if self.bad_tag.as_deref() == Some(tag) {
                    return Err("tag read failed".into());
                }
                Ok(())
            }

            fn parts(&mut self, _: &str) -> Result<Vec<String>> {
                Ok(self.parts.clone())
            }

            fn assets(&mut self, tag: &str) -> Result<Option<Catalog>> {
                if self.bad_catalog.as_deref() == Some(tag) {
                    return Err("catalog read failed".into());
                }
                Ok(self.catalogs.get(tag).cloned())
            }

            fn matches(
                &self,
                tag: &str,
                asset: &str,
                row: &Value,
                sha256: &str,
                fingerprint: &str,
            ) -> Result<bool> {
                self.headers.borrow_mut().push(format!("{tag}/{asset}"));
                assert_eq!(row["digest"], format!("sha256:{sha256}"));
                Ok(row["header"].as_str().ok_or("header read failed")? == fingerprint)
            }
        }

        fn asset(fingerprint: Option<&str>, digest: &str) -> Value {
            json!({"state": "uploaded", "size": 75, "digest": format!("sha256:{digest}"), "header": fingerprint})
        }

        #[test]
        fn physical_replaces_legacy_group_and_cached_headers_bind_exact_input() {
            let source = "1".repeat(40);
            let mathlib = "2".repeat(40);
            let [a, b, c, d, digest] = ["a", "b", "c", "d", "e"].map(|s| s.repeat(64));
            let abc = "b4a948b1d11ec343b958bab34026c84e5f8a10d8de8965a96534632b5d6cb486";
            let cd = "e92f5d690f6fbaa9bba8317bc24a01ae944a8769594169552f11cfba2ccf5447";
            let old_asset = format!("early-report-{abc}.tar.gz");
            let replaced_asset = format!("early-report-{cd}.tar.gz");
            let version = format!("lean-modules-{source}-report");
            let layout = json!({
                "schema": "report-progress-v1", "source": source, "mathlib": mathlib,
                "groups": [
                    ["legacy", {"members": {"A": a, "B": b, "C": c}, "fingerprint": abc, "asset": old_asset}],
                    ["replace", {"members": {"C": c, "D": d}, "fingerprint": cd, "asset": replaced_asset}]
                ]
            });
            let mut remote = Remote {
                layout: Some(layout),
                parts: vec![version.clone()],
                catalogs: BTreeMap::from([(
                    version.clone(),
                    Arc::new(
                        [
                            (old_asset, asset(Some(abc), &digest)),
                            (replaced_asset, asset(Some(cd), &digest)),
                            ("new.tar.gz-report".into(), asset(Some(&a), &digest)),
                        ]
                        .into_iter()
                        .collect(),
                    ),
                )]),
                ..Remote::default()
            };
            let keys = BTreeMap::from([("A".into(), a.clone()), ("D".into(), d)]);
            let mut physical = BTreeMap::from([(
                "replace".into(),
                json!({"asset": "new.tar.gz-report", "fingerprint": a}),
            )]);
            let mut headers = BTreeSet::new();
            let names = BTreeSet::from(["A".into(), "B".into(), "C".into()]);
            let published = BTreeSet::from(["replace".into()]);
            for _ in 0..2 {
                assert_eq!(
                    current(
                        &mut remote,
                        &source,
                        &mathlib,
                        &keys,
                        &physical,
                        &mut headers
                    )
                    .unwrap(),
                    (names.clone(), published.clone())
                );
                assert_eq!(remote.headers.borrow().len(), 2);
            }
            physical.get_mut("replace").unwrap()["fingerprint"] = json!(b);
            assert_eq!(
                current(
                    &mut remote,
                    &source,
                    &mathlib,
                    &keys,
                    &physical,
                    &mut headers
                )
                .unwrap(),
                (names, BTreeSet::new())
            );
            assert_eq!(remote.headers.borrow().len(), 3);
            assert_eq!(headers.len(), 2);
        }

        #[test]
        fn part_tag_and_header_failures_skip_only_their_items() {
            let source = "1".repeat(40);
            let version = format!("lean-modules-{source}-report");
            let [empty, invalid, first, second] =
                [2, 3, 9, 4].map(|n| format!("{version}-part-{n}"));
            let digest = "a".repeat(64);
            let different = "b".repeat(64);
            let catalog = |rows: &[(&str, Option<&str>, &str)]| {
                Arc::new(
                    rows.iter()
                        .map(|&(name, fp, digest)| (name.to_owned(), asset(fp, digest)))
                        .collect(),
                )
            };
            let mut remote = Remote {
                parts: vec![
                    version.clone(),
                    empty.clone(),
                    invalid.clone(),
                    first.clone(),
                    second.clone(),
                ],
                catalogs: BTreeMap::from([
                    (empty, catalog(&[("unrequested", Some(&digest), &digest)])),
                    (
                        invalid.clone(),
                        catalog(&[("good", Some(&digest), &different)]),
                    ),
                    (
                        first.clone(),
                        catalog(&[
                            ("good", Some(&digest), &digest),
                            ("unreadable", None, &digest),
                        ]),
                    ),
                    (
                        second.clone(),
                        catalog(&[
                            ("good", None, &digest),
                            ("unreadable", Some(&digest), &digest),
                        ]),
                    ),
                ]),
                bad_tag: Some(invalid.clone()),
                ..Remote::default()
            };
            let physical = ["good", "unreadable"]
                .into_iter()
                .map(|name| (name.into(), json!({"asset": name, "fingerprint": digest})))
                .collect();
            let mut headers = BTreeSet::new();
            assert_eq!(
                current(
                    &mut remote,
                    &source,
                    "mathlib",
                    &BTreeMap::new(),
                    &physical,
                    &mut headers
                )
                .unwrap(),
                (BTreeSet::new(), BTreeSet::from(["good".into()]))
            );
            assert_eq!(
                remote.checked,
                [version.clone(), invalid, first.clone(), second.clone()]
            );
            assert_eq!(
                *remote.headers.borrow(),
                [format!("{first}/good"), format!("{first}/unreadable")]
            );
            assert_eq!(headers.len(), 1);

            remote.bad_catalog = Some(second);
            assert_eq!(
                current(
                    &mut remote,
                    &source,
                    "mathlib",
                    &BTreeMap::new(),
                    &physical,
                    &mut headers
                )
                .unwrap_err()
                .to_string(),
                "catalog read failed"
            );
            remote.bad_tag = Some(version);
            assert_eq!(
                current(
                    &mut remote,
                    &source,
                    "mathlib",
                    &BTreeMap::new(),
                    &physical,
                    &mut headers
                )
                .unwrap_err()
                .to_string(),
                "tag read failed"
            );
        }
    }
}
