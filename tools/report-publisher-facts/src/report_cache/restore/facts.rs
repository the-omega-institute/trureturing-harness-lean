#![cfg(not(verus_keep_ghost))]
//! PR cut points are authenticated unit members. The fact file is published
//! after all waves and any required named materials have been restored.
use super::{
    super::{
        reuse::{Names, Result},
        reuse_units,
        unit_restore::Downloads,
    },
    archive::{admit, Recovery},
};
use crate::{coordinator_wave, frontier};
use serde::Serialize;
use serde_json::Value;
use std::{collections::BTreeMap, env, fs::OpenOptions, io::Write, path::Path};

type Keys = BTreeMap<String, String>;
type Graph = BTreeMap<String, Names>;

#[derive(Serialize)]
pub(super) struct Summary {
    report_roots: usize,
    fact_hits: usize,
    fact_covered: usize,
    report_frontier: usize,
    named_material_owners: usize,
}

// Each cached root is canonical, but a later frontier may supply an earlier
// module name. Python's manifest preserves the first occurrence across roots.
#[derive(Default)]
struct Entries {
    order: Vec<String>,
    values: Keys,
}

impl Entries {
    fn record(&mut self, name: &str, value: &str) -> Result<()> {
        if let Some(previous) = self.values.get(name) {
            if previous != value {
                return Err(format!("incompatible protected Report facts for {name}").into());
            }
        } else {
            self.order.push(name.to_owned());
            self.values.insert(name.to_owned(), value.to_owned());
        }
        Ok(())
    }
}

impl Serialize for Entries {
    fn serialize<S: serde::Serializer>(
        &self,
        serializer: S,
    ) -> std::result::Result<S::Ok, S::Error> {
        serializer.collect_map(self.order.iter().map(|name| (name, &self.values[name])))
    }
}

#[derive(Default)]
struct Facts {
    keys: Entries,
    rows: Entries,
    owners: Names,
}

impl Facts {
    fn add(&mut self, name: &str, key: &str, content: &Value) -> Result<Names> {
        let facts = content["facts"].as_object().ok_or("missing Report facts")?;
        let mut declarations = Graph::new();
        for (module, row) in facts {
            let sha = row["origin"]["report_sha256"]
                .as_str()
                .ok_or("missing Report origin")?;
            self.rows.record(module, sha)?;
            let names = declarations.entry(module.clone()).or_default();
            for d in row["declarations"]
                .as_array()
                .ok_or("missing Report declarations")?
            {
                names.insert(
                    d[0].as_str()
                        .ok_or("invalid Report declaration")?
                        .to_owned(),
                );
            }
        }
        for row in facts.values() {
            let header = row["header"].as_object().ok_or("missing Report header")?;
            if let Some(templates) = header.get("information_templates") {
                self.materials(templates, &declarations);
            }
        }
        self.keys.record(name, key)?;
        Ok(facts.keys().cloned().collect())
    }

    fn materials(&mut self, templates: &Value, declarations: &Graph) {
        let mut pending = vec![templates];
        while let Some(value) = pending.pop() {
            match value {
                Value::Array(items) => pending.extend(items),
                Value::Object(fields) => {
                    pending.extend(fields.values());
                    let Some(owner) = value["source_binding"]["definition_entry"]["owner"].as_str()
                    else {
                        continue;
                    };
                    let Some(names) = declarations.get(owner) else {
                        continue;
                    };
                    if value["extraction_inputs"].as_array().is_some_and(|items| {
                        items.iter().any(|i| {
                            i["owner"] == owner
                                && i["name"].as_str().is_some_and(|n| names.contains(n))
                        })
                    }) {
                        self.owners.insert(owner.to_owned());
                    }
                }
                _ => (),
            }
        }
    }

    fn write_manifest(&self, destination: &Path) -> Result<()> {
        #[derive(Serialize)]
        struct Manifest<'a> {
            schema: &'static str,
            keys: &'a Entries,
            rows: &'a Entries,
        }
        let destination_parent = destination
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        let mut file = tempfile::NamedTempFile::new_in(destination_parent)?;
        serde_json::to_writer(
            file.as_file_mut(),
            &Manifest {
                schema: "lean-report-fact-selection-v1",
                keys: &self.keys,
                rows: &self.rows,
            },
        )?;
        file.persist(destination)?;
        Ok(())
    }

    fn publish(&self, destination: &Path) -> Result<()> {
        self.write_manifest(destination)?;
        if let Some(output) =
            env::var_os("GITHUB_OUTPUT").filter(|v| !self.keys.order.is_empty() && !v.is_empty())
        {
            let mut writer = OpenOptions::new().append(true).create(true).open(output)?;
            writeln!(writer, "facts-manifest={}", destination.display())?;
        }
        Ok(())
    }
}

impl Recovery<'_> {
    pub(super) fn pull_request(
        &mut self,
        workspace: &super::activation::Workspace,
        roots: &Names,
        reports: &Names,
        present: &Names,
        destination: Option<&Path>,
    ) -> Result<(Summary, Names, usize)> {
        let catalog = admit(
            false,
            self.units(workspace, reports),
            "unit catalog lookup unavailable",
        )?;
        let units = &catalog.units;
        let mut restored = Names::new();
        let mut facts = Facts::default();
        let mut downloads = Downloads::new()?;
        let mut install = |names: &Names, keys: Option<&Keys>| {
            admit(
                false,
                self.install_units(&mut downloads, units, names, keys),
                "unit lookup unavailable",
            )
        };
        let (visited, covered) = if destination.is_some()
            && units
                .iter()
                .any(|(_, u)| u["facts"].as_object().is_some_and(|v| !v.is_empty()))
        {
            let inputs = self
                .targets
                .as_object()
                .ok_or("missing Report targets")?
                .iter()
                .filter(|(_, row)| row.get("report_inputs").is_some())
                .filter_map(|(n, row)| Some((n.clone(), row["key"].as_str()?.to_owned())))
                .collect();
            let (keys, parents) =
                coordinator_wave::restore_facts(self.root, self.targets, &inputs)?;
            let mut advertised = Keys::new();
            for (_, unit) in units {
                if let Some(entries) = unit["facts"].as_object() {
                    for (name, address) in entries {
                        if let Some(key) = keys
                            .get(name)
                            .filter(|k| reports.contains(name) && address == *k)
                        {
                            advertised.insert(name.clone(), key.clone());
                        }
                    }
                }
            }
            let available: Names = advertised.keys().cloned().collect();
            frontier::traverse(roots, reports, &parents, |names| {
                let names = names.intersection(&available).cloned().collect();
                let mut hits = Graph::new();
                for name in install(&names, Some(&advertised))? {
                    restored.insert(name.clone());
                    let key = &advertised[&name];
                    if let Some(content) = reuse_units::read_fact(self.root, &name, key)? {
                        let rows = facts.add(&name, key, &content)?;
                        hits.insert(name, rows);
                    }
                }
                Ok(hits)
            })?
        } else {
            (reports.clone(), Names::new())
        };
        let named: Names = facts.owners.intersection(reports).cloned().collect();
        let remaining: Names = visited
            .union(&named)
            .filter(|n| {
                super::raw(
                    self.targets[*n]["key"]
                        .as_str()
                        .is_some_and(|k| !k.is_empty()),
                    present.contains(*n),
                    restored.contains(*n),
                )
            })
            .cloned()
            .collect();
        restored.extend(install(&remaining, None)?);
        drop(downloads);
        let missing = &remaining - &restored;
        if !missing.is_empty() {
            restored.extend(self.actions(&missing)?)
        }
        if let Some(path) = destination {
            facts.publish(path)?
        }
        let summary = Summary {
            report_roots: roots.len(),
            fact_hits: facts.keys.order.len(),
            fact_covered: reports.intersection(&covered).count(),
            report_frontier: visited.len(),
            named_material_owners: named.len(),
        };
        let rows = reports
            .iter()
            .map(|name| {
                (
                    present.contains(name),
                    restored.contains(name),
                    covered.contains(name),
                )
            })
            .collect::<Vec<_>>();
        let missed = super::misses(&rows);
        Ok((summary, restored, missed))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn registered_material_must_match_an_extraction_in_the_declaring_owner() -> Result<()> {
        let mut row = json!({"facts":{
            "A":{"origin":{"report_sha256":"sha-a"},"declarations":[["theorem","id"]],"header":{}},
            "B":{"origin":{"report_sha256":"sha-b"},"declarations":[],"header":{
                "information_templates":[{"nested":{"source_binding":{"definition_entry":{"owner":"A"}},
                "extraction_inputs":[{"owner":"B","name":"theorem"},{"owner":"A","name":"other"}]}}]}}
        }});
        let mut facts = Facts::default();
        assert_eq!(
            facts.add("B", "key", &row)?,
            Names::from(["A".into(), "B".into()])
        );
        assert!(facts.owners.is_empty());
        row["facts"]["B"]["header"]["information_templates"][0]["nested"]["extraction_inputs"][0]
            ["owner"] = json!("A");
        facts.add("B", "key", &row)?;
        assert_eq!(facts.owners, Names::from(["A".into()]));
        row["facts"]["A"]["origin"]["report_sha256"] = json!("changed");
        assert!(facts.add("B", "key", &row).is_err());
        Ok(())
    }

    #[test]
    fn cut_points_cover_inherited_rows_but_disconnected_members_still_run() -> Result<()> {
        let roots = Names::from(["B".into()]);
        let members = Names::from(["A".into(), "B".into(), "C".into()]);
        let ab = Names::from(["A".into(), "B".into()]);
        let graph = Graph::from([("B".into(), Names::from(["A".into()]))]);
        let mut waves = Vec::new();
        let (visited, covered) = frontier::traverse(&roots, &members, &graph, |request| {
            waves.push(request.clone());
            Ok(if request == &roots {
                Graph::from([("B".into(), ab.clone())])
            } else {
                Graph::new()
            })
        })?;
        assert_eq!(waves, [roots, Names::from(["C".into()])]);
        assert_eq!(covered, ab);
        assert_eq!(visited, Names::from(["B".into(), "C".into()]));
        assert!(
            frontier::traverse(&members, &members, &graph, |_| Ok(Graph::from([(
                "B".into(),
                Names::new()
            )])))
            .is_err()
        );
        Ok(())
    }

    #[test]
    fn manifest_preserves_first_hits_and_shared_rows_across_waves() -> Result<()> {
        let roots = Names::from(["D5.A".into(), "D5.Z".into()]);
        let members = Names::from(["D5.A".into(), "D5.B".into(), "D5.Z".into()]);
        let graph = Graph::from([("D5.A".into(), Names::from(["D5.B".into()]))]);
        let row = |sha: &str| json!({"origin":{"report_sha256":sha},"declarations":[],"header":{}});
        let mut facts = Facts::default();
        let mut waves = Vec::new();
        frontier::traverse(&roots, &members, &graph, |names| {
            waves.push(names.clone());
            let (name, key, content) = if names.contains("D5.Z") {
                ("D5.Z", "kz", json!({"facts":{"D5.Z":row("z")}}))
            } else {
                (
                    "D5.B",
                    "kb",
                    json!({"facts":{"D5.B":row("b"),"D5.Z":row("z")}}),
                )
            };
            Ok(Graph::from([(
                name.into(),
                facts.add(name, key, &content)?,
            )]))
        })?;
        assert_eq!(waves, [roots, Names::from(["D5.B".into()])]);
        let dir = tempfile::tempdir()?;
        let path = dir.path().join("selection");
        facts.write_manifest(&path)?;
        let expected = br#"{"schema":"lean-report-fact-selection-v1","keys":{"D5.Z":"kz","D5.B":"kb"},"rows":{"D5.Z":"z","D5.B":"b"}}"#;
        assert_eq!(std::fs::read(&path)?, expected);
        assert!(facts
            .add("D5.B", "kb", &json!({"facts":{"D5.Z":row("bad")}}))
            .is_err());
        assert_eq!(std::fs::read(&path)?, expected);
        Ok(())
    }

    #[test]
    fn empty_facts_replace_only_the_named_destination() -> Result<()> {
        use std::fs;
        let dir = tempfile::tempdir()?;
        let target = dir.path().join("selection");
        fs::write(&target, "old")?;
        Facts::default().publish(&target)?;
        assert_eq!(
            fs::read_to_string(&target)?,
            r#"{"schema":"lean-report-fact-selection-v1","keys":{},"rows":{}}"#
        );
        assert_eq!(fs::read_dir(dir.path())?.count(), 1);
        Ok(())
    }
}
