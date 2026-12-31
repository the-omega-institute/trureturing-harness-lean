//! Coordinator evidence from published Report indexes.
use crate::publication_policy::{equal_bytes, group_matches, joined};
use crate::report_pair::compiler_key;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

enum CompilerOrigin<T> {
    Published(T),
    CurrentCombined,
    Missing,
}

// The coordinator follows a historical pointer even on a combined index.
#[cfg_attr(verus_keep_ghost, verus_spec(origin => ensures
    match linked {
        Some(version) => origin == CompilerOrigin::Published(version),
        None => (origin is CurrentCombined) == combined && (origin is Missing) == !combined,
    },
))]
fn compiler_origin<T>(linked: Option<T>, combined: bool) -> CompilerOrigin<T> {
    if let Some(version) = linked {
        CompilerOrigin::Published(version)
    } else if combined {
        CompilerOrigin::CurrentCombined
    } else {
        CompilerOrigin::Missing
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(hit => ensures
    hit == (report_inputs && match published {
        Some(key) => key@ == current@,
        None => false,
    }),
))]
fn matching_target(report_inputs: bool, published: Option<&[u8]>, current: &[u8]) -> bool {
    report_inputs
        && match published {
            Some(key) => equal_bytes(key, current),
            None => false,
        }
}

struct Identity<'a> {
    version: &'a [u8],
    source: &'a [u8],
    mathlib: &'a [u8],
}

#[cfg_attr(verus_keep_ghost, verus_spec(paired => ensures
    paired == (declared.version@ == compiler.version@ && declared.source@ == compiler.source@
        && declared.mathlib@ == compiler.mathlib@),
))]
fn paired_publications(declared: Identity<'_>, compiler: Identity<'_>) -> bool {
    equal_bytes(declared.version, compiler.version)
        && equal_bytes(declared.source, compiler.source)
        && equal_bytes(declared.mathlib, compiler.mathlib)
}

#[cfg_attr(verus_keep_ghost, verus_spec(paired => ensures
    paired == (match (input, compiler_owner) {
        (Some(input), Some(group)) => owner@ == group@ && match declared {
            Some(Some(key)) => input@ == key@,
            Some(None) => false,
            None => match legacy_key {
                Some(key) => input@ == key@,
                None => false,
            },
        },
        _ => false,
    }),
))]
fn paired_target(
    input: Option<&[u8]>,
    owner: &[u8],
    declared: Option<Option<&[u8]>>,
    legacy_key: Option<&[u8]>,
    compiler_owner: Option<&[u8]>,
) -> bool {
    let (Some(input), Some(group), Some(key)) =
        (input, compiler_owner, compiler_key(declared, legacy_key))
    else {
        return false;
    };
    equal_bytes(owner, group) && equal_bytes(input, key)
}

// The saved Report row binds the complete member list and its fingerprint to
// the paired compiler shard's Report address.
#[cfg_attr(verus_keep_ghost, verus_spec(paired => ensures
    paired == (members && fingerprint && key@ == asset@
        && key@.len() == compiler@.len() + "-report".spec_bytes().len()
        && key@.subrange(0, compiler@.len() as int) == compiler@
        && key@.subrange(compiler@.len() as int, key@.len() as int) == "-report".spec_bytes()
        && kind@ == "report".spec_bytes()),
))]
fn paired_shard(
    members: bool,
    fingerprint: bool,
    key: &[u8],
    asset: &[u8],
    compiler: &[u8],
    kind: &[u8],
) -> bool {
    group_matches(members, fingerprint)
        && equal_bytes(key, asset)
        && joined(key, compiler, "-report".as_bytes())
        && equal_bytes(kind, "report".as_bytes())
}

enum Evidence {
    Missing,
    Names,
    NamesAndHeader,
}

#[cfg_attr(verus_keep_ghost, verus_spec(evidence => ensures
    (evidence is Missing) == !confirmed,
    (evidence is Names) == (confirmed && !separate),
    (evidence is NamesAndHeader) == (confirmed && separate),
))]
fn confirmed_evidence(confirmed: bool, separate: bool) -> Evidence {
    if !confirmed {
        Evidence::Missing
    } else if separate {
        Evidence::NamesAndHeader
    } else {
        Evidence::Names
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::baseline;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{
        compiler_origin, confirmed_evidence, matching_target, paired_publications, paired_shard,
        paired_target, CompilerOrigin, Evidence, Identity,
    };
    use crate::inputs::member_digest;
    use crate::report_cache::evidence::{Header, History, Result};
    use serde::Deserialize;
    use serde_json::Value;
    use std::collections::{BTreeMap, BTreeSet};

    fn required<'a>(row: &'a Value, field: &str) -> Result<&'a str> {
        row[field]
            .as_str()
            .ok_or_else(|| format!("missing publication field {field}").into())
    }

    fn bytes(value: &Value) -> Option<&[u8]> {
        value.as_str().map(str::as_bytes)
    }

    fn validate_report_pair(report: &Value, compiler: &Value, mathlib: &str) -> Result<()> {
        if !paired_publications(
            Identity {
                version: required(report, "compiler_version")?.as_bytes(),
                source: required(report, "source")?.as_bytes(),
                mathlib: mathlib.as_bytes(),
            },
            Identity {
                version: required(compiler, "version")?.as_bytes(),
                source: required(compiler, "source")?.as_bytes(),
                mathlib: required(compiler, "mathlib")?.as_bytes(),
            },
        ) {
            return Err("report publication differs from compiler release".into());
        }
        let targets = report["targets"]
            .as_object()
            .ok_or("missing Report targets")?;
        let shards = report["shards"]
            .as_object()
            .ok_or("missing Report shards")?;
        let compiler_targets = compiler["targets"]
            .as_object()
            .ok_or("missing compiler targets")?;
        let compiler_shards = compiler["shards"]
            .as_object()
            .ok_or("missing compiler shards")?;
        let mut owners: BTreeMap<&str, Vec<(String, String)>> = BTreeMap::new();
        for (name, row) in targets {
            let owner = required(row, "shard")?;
            let published = compiler_targets.get(name).unwrap_or(&Value::Null);
            if !paired_target(
                bytes(&row["compiler_input"]),
                owner.as_bytes(),
                published.get("compiler_input").map(bytes),
                bytes(&published["key"]),
                bytes(&published["shard"]),
            ) {
                return Err(
                    format!("report publication differs from compiler target {name}").into(),
                );
            }
            owners
                .entry(owner)
                .or_default()
                .push((name.clone(), required(row, "key")?.to_owned()));
        }
        if owners.len() != shards.len() {
            return Err("report publication shard owners differ from targets".into());
        }
        for (name, mut members) in owners {
            let row = shards.get(name).ok_or("missing paired Report shard")?;
            let compiled = compiler_shards
                .get(name)
                .ok_or("missing paired compiler shard")?;
            members.sort_unstable_by(|a, b| a.0.cmp(&b.0));
            let saved = Vec::<&str>::deserialize(&row["members"])?;
            let parent = BTreeSet::<&str>::deserialize(&compiled["members"])?;
            let same_members = members.iter().map(|(name, _)| name.as_str()).eq(saved)
                && members
                    .iter()
                    .all(|(name, _)| parent.contains(name.as_str()));
            let fingerprint = member_digest(mathlib, &members)?;
            if !paired_shard(
                same_members,
                row["fingerprint"] == fingerprint,
                required(row, "key")?.as_bytes(),
                required(row, "asset")?.as_bytes(),
                required(compiled, "key")?.as_bytes(),
                required(row, "artifact_kind")?.as_bytes(),
            ) {
                return Err(
                    format!("report shard differs from paired compiler shard {name}").into(),
                );
            }
        }
        Ok(())
    }

    // The history reader binds each index to its publication. A received
    // independent index owns the choice, including when its Mathlib differs.
    fn published_report_index(
        remote: &mut impl History,
        mathlib: &str,
    ) -> Result<Option<(Value, bool)>> {
        if let Some(report) = remote.latest(false)? {
            if required(&report, "mathlib")? != mathlib {
                return Ok(None);
            }
            if report["kind"] != "report" {
                return Err("invalid independent Report publication".into());
            }
            let version = required(&report, "compiler_version")?;
            let compiler = remote
                .published(version)?
                .ok_or("published report lacks its paired compiler index")?;
            validate_report_pair(&report, &compiler, mathlib)?;
            return Ok(Some((report, true)));
        }

        let Some(index) = remote.latest(true)? else {
            return Ok(None);
        };
        let linked = match &index["combined_report_version"] {
            Value::Null => None,
            Value::String(version) => Some(version.as_str()).filter(|s| !s.is_empty()),
            _ => return Err("invalid historical combined publication version".into()),
        };
        let combined = match compiler_origin(linked, index["kind"].is_null()) {
            CompilerOrigin::Published(version) => remote.published(version)?,
            CompilerOrigin::CurrentCombined => Some(index),
            CompilerOrigin::Missing => None,
        };
        if let Some(index) = combined {
            if index["kind"].is_null() && required(&index, "mathlib")? == mathlib {
                return Ok(Some((index, false)));
            }
        }
        Ok(None)
    }

    /// Return confirmed previous names and the confirmed independent Report headers.
    pub(crate) fn baseline(
        remote: &mut impl History,
        mathlib: &str,
        keys: &BTreeMap<String, String>,
    ) -> Result<(BTreeSet<String>, BTreeSet<Header>)> {
        let (mut names, mut headers) = (BTreeSet::new(), BTreeSet::new());
        let Some((index, separate)) = published_report_index(remote, mathlib)? else {
            return Ok((names, headers));
        };
        let targets = index["targets"]
            .as_object()
            .ok_or("missing published targets")?;
        let mut groups: BTreeMap<&str, Vec<&String>> = BTreeMap::new();
        for (name, key) in keys {
            let Some(row) = targets.get(name) else {
                continue;
            };
            let row = row.as_object().ok_or("invalid published target")?;
            let report_inputs = row.contains_key("report_inputs");
            let published = match (report_inputs, row.get("key")) {
                (true, None) => return Err("missing published target key".into()),
                (_, value) => value.and_then(bytes),
            };
            if matching_target(report_inputs, published, key.as_bytes()) {
                let owner = row
                    .get("shard")
                    .and_then(Value::as_str)
                    .ok_or("missing published target shard")?;
                groups.entry(owner).or_default().push(name);
            }
        }
        let shards = groups
            .into_iter()
            .map(|(group, members)| {
                let row = index["shards"]
                    .get(group)
                    .ok_or("missing published shard")?;
                Ok((group, members, row))
            })
            .collect::<Result<Vec<_>>>()?;
        for (group, members, row) in shards {
            match confirmed_evidence(remote.confirmed(!separate, group, row)?, separate) {
                Evidence::Missing => continue,
                Evidence::Names => (),
                Evidence::NamesAndHeader => {
                    headers.insert((
                        group.to_owned(),
                        required(row, "sha256")?.to_owned(),
                        row["bytes"]
                            .as_u64()
                            .ok_or("missing published shard size")?,
                        required(row, "fingerprint")?.to_owned(),
                    ));
                }
            }
            names.extend(members.into_iter().cloned());
        }
        Ok((names, headers))
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use serde_json::json;

        #[derive(Default)]
        struct ReadHistory {
            report: Option<Value>,
            compiler: Option<Value>,
            publications: BTreeMap<String, Value>,
            calls: Vec<String>,
        }

        impl History for ReadHistory {
            fn latest(&mut self, compiler: bool) -> Result<Option<Value>> {
                self.calls.push(format!("latest:{compiler}"));
                Ok(if compiler {
                    self.compiler.take()
                } else {
                    self.report.take()
                })
            }

            fn published(&mut self, version: &str) -> Result<Option<Value>> {
                self.calls.push(format!("published:{version}"));
                Ok(self.publications.remove(version))
            }

            fn confirmed(&mut self, compiler: bool, group: &str, row: &Value) -> Result<bool> {
                self.calls.push(format!("confirmed:{compiler}:{group}"));
                Ok(row["version"] == "physical-part-2")
            }
        }

        #[test]
        fn linked_combined_version_takes_precedence_and_never_prefills_headers() -> Result<()> {
            let latest = json!({"combined_report_version":"history", "mathlib":"old"});
            let combined = json!({"mathlib":"math",
                "targets":{
                    "A":{"key":"a","shard":"G","report_inputs":[]},
                    "B":{"key":"b","shard":"G"},
                    "C":{"key":"c","shard":"H","report_inputs":[]},
                },
                "shards":{"G":{"version":"physical-part-2"},"H":{"version":"missing"}}
            });
            let keys = BTreeMap::from([
                ("A".into(), "a".into()),
                ("B".into(), "b".into()),
                ("C".into(), "c".into()),
            ]);
            let mut remote = ReadHistory {
                compiler: Some(latest),
                publications: BTreeMap::from([("history".into(), combined.clone())]),
                ..Default::default()
            };
            assert_eq!(
                baseline(&mut remote, "math", &keys)?,
                (BTreeSet::from(["A".into()]), BTreeSet::new())
            );
            assert_eq!(
                remote.calls,
                [
                    "latest:false",
                    "latest:true",
                    "published:history",
                    "confirmed:true:G",
                    "confirmed:true:H"
                ]
            );

            let mut missing = combined.clone();
            missing["combined_report_version"] = json!("missing");
            remote.compiler = Some(missing);
            remote.calls.clear();
            assert_eq!(baseline(&mut remote, "math", &keys)?, Default::default());
            assert_eq!(
                remote.calls,
                ["latest:false", "latest:true", "published:missing"]
            );

            remote.compiler = Some(combined.clone());
            remote.calls.clear();
            assert_eq!(
                baseline(&mut remote, "math", &keys)?.0,
                BTreeSet::from(["A".into()])
            );
            assert_eq!(
                remote.calls,
                [
                    "latest:false",
                    "latest:true",
                    "confirmed:true:G",
                    "confirmed:true:H"
                ]
            );

            let mut malformed = combined;
            malformed["targets"]["C"] = json!({"report_inputs":[]});
            remote.compiler = Some(malformed);
            remote.calls.clear();
            assert!(baseline(&mut remote, "math", &keys).is_err());
            assert_eq!(remote.calls, ["latest:false", "latest:true"]);
            Ok(())
        }

        fn separate() -> Result<(ReadHistory, String)> {
            let fingerprint = member_digest(
                "math",
                &[
                    ("A".into(), "a".into()),
                    ("B".into(), "b".into()),
                    ("C".into(), "c".into()),
                ],
            )?;
            let report = json!({"kind":"report", "compiler_version":"compiler", "source":"old-src", "mathlib":"math",
                "targets":{
                    "A":{"key":"a","shard":"G","compiler_input":"in-a","report_inputs":[]},
                    "B":{"key":"b","shard":"G","compiler_input":"in-b","report_inputs":[]},
                    "C":{"key":"c","shard":"G","compiler_input":"in-c"},
                },
                "shards":{"G":{"key":"g-report","asset":"g-report","artifact_kind":"report",
                    "members":["A","B","C"],"version":"physical-part-2","fingerprint":fingerprint,
                    "sha256":"digest","bytes":17}}
            });
            let compiler = json!({"kind":"compiler", "version":"compiler", "source":"old-src", "mathlib":"math",
                "targets":{
                    "A":{"key":"stale","shard":"G","compiler_input":"in-a"},
                    "B":{"key":"in-b","shard":"G"},
                    "C":{"key":"in-c","shard":"G"},
                },
                "shards":{"G":{"key":"g","members":["A","B","C","CompilerOnly"]}}
            });
            Ok((
                ReadHistory {
                    report: Some(report),
                    publications: BTreeMap::from([("compiler".into(), compiler)]),
                    ..Default::default()
                },
                fingerprint,
            ))
        }

        #[test]
        fn separate_report_confirms_each_selected_group_once_and_prefills_its_header() -> Result<()>
        {
            let (mut remote, fingerprint) = separate()?;
            let keys = BTreeMap::from([
                ("A".into(), "a".into()),
                ("B".into(), "b".into()),
                ("C".into(), "c".into()),
            ]);
            assert_eq!(
                baseline(&mut remote, "math", &keys)?,
                (
                    BTreeSet::from(["A".into(), "B".into()]),
                    BTreeSet::from([("G".into(), "digest".into(), 17, fingerprint)]),
                )
            );
            assert_eq!(
                remote.calls,
                ["latest:false", "published:compiler", "confirmed:false:G"]
            );

            let (mut remote, _) = separate()?;
            assert_eq!(
                baseline(&mut remote, "different-mathlib", &keys)?,
                Default::default()
            );
            assert_eq!(remote.calls, ["latest:false"]);
            Ok(())
        }

        #[test]
        fn independent_pair_is_validated_before_confirming_any_group() -> Result<()> {
            for invalid in [
                "parent",
                "source",
                "compiler_input",
                "owner",
                "members",
                "asset",
                "kind",
                "fingerprint",
                "coverage",
            ] {
                let (mut remote, _) = separate()?;
                let report = remote.report.as_mut().unwrap();
                let compiler = remote.publications.get_mut("compiler").unwrap();
                match invalid {
                    "parent" => remote.publications.clear(),
                    "source" => compiler["source"] = json!("different-src"),
                    "compiler_input" => compiler["targets"]["C"]["compiler_input"] = Value::Null,
                    "owner" => compiler["targets"]["C"]["shard"] = json!("H"),
                    "members" => compiler["shards"]["G"]["members"] = json!(["A", "B"]),
                    "asset" => report["shards"]["G"]["asset"] = json!("another-report"),
                    "kind" => report["shards"]["G"]["artifact_kind"] = json!("compiler"),
                    "fingerprint" => report["shards"]["G"]["fingerprint"] = json!("different"),
                    "coverage" => report["shards"]["H"] = json!({}),
                    _ => unreachable!(),
                }
                let keys = BTreeMap::from([("A".into(), "a".into())]);
                assert!(baseline(&mut remote, "math", &keys).is_err(), "{invalid}");
                assert_eq!(remote.calls, ["latest:false", "published:compiler"]);
            }
            Ok(())
        }
    }
}
