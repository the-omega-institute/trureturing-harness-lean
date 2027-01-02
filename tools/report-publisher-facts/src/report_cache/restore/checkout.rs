#![cfg(not(verus_keep_ghost))]
//! Read a PR selection exactly once. Only reads after selection and argument
//! validation are optional. A failed PR read never falls through to Releases.
use super::{
    super::{
        batch, catalog_checkout,
        catalog_resolver::{self, Resolved},
        reuse::{Names, Result},
        unit_install::Installer,
        unit_restore::{Downloads, Selection},
    },
    activation::Workspace,
    archive::{admit, modules_for, Recovery},
    facts, history,
};
use crate::{coordinator_wave, inputs, policy, report_shard};
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::{
    collections::BTreeMap,
    env, fs,
    path::{Path, PathBuf},
};

#[derive(Default, Serialize)]
struct Stats {
    requested: usize,
    already_present: usize,
    restored: usize,
    missed: usize,
    versions: Vec<String>,
    actions_cache_restored: usize,
    release_restored: usize,
    #[serde(flatten)]
    pr: Option<facts::Summary>,
    #[serde(skip_serializing_if = "Names::is_empty")]
    actions_cache_module_names: Names,
    #[serde(skip_serializing_if = "Names::is_empty")]
    restored_module_names: Names,
}

impl Stats {
    fn finish(&mut self) -> Result<()> {
        self.restored = self.restored_module_names.len();
        (self.release_restored, self.missed) = super::counts(
            self.requested,
            self.already_present,
            self.restored,
            self.actions_cache_restored,
        )
        .ok_or("inconsistent restored Report counts")?;
        Ok(())
    }
}

struct Input {
    roots: Names,
    requested: Vec<String>,
    pr: bool,
}

impl Input {
    fn parse(bytes: &[u8], pr: bool) -> Result<Self> {
        if !pr {
            let requested = std::str::from_utf8(bytes)?
                .split_whitespace()
                .map(String::from)
                .collect::<Vec<_>>();
            return Ok(Self {
                roots: requested.iter().cloned().collect(),
                requested,
                pr,
            });
        }
        let value: Value = serde_json::from_slice(bytes)?;
        let read = |key: &str| -> Result<Names> {
            Names::deserialize(&value[key]).map_err(|_| "invalid PR Report selection".into())
        };
        let roots = read("roots")?;
        let members = read("members")?;
        let valid = roots.union(&members).all(|name| inputs::report_name(name));
        if !policy::accepts_report_selection(valid, roots.difference(&members).count()) {
            return Err("invalid PR Report selection".into());
        }
        Ok(Self {
            roots,
            requested: members.into_iter().collect(),
            pr,
        })
    }

    fn reports(&self, inventory: &Value) -> Result<Names> {
        let targets = inventory["targets"]
            .as_object()
            .ok_or("missing Report targets")?;
        let reported = inventory["reported"]
            .as_object()
            .ok_or("missing Report selection")?;
        let mut pending = self.requested.clone();
        if !self.pr && !inventory["scope_roots"].is_null() {
            pending.extend(Vec::<String>::deserialize(&inventory["scope_roots"])?);
        }
        let mut visited = Names::new();
        let mut reports = Names::new();
        while let Some(name) = pending.pop() {
            let Some(row) = targets.get(&name) else {
                continue;
            };
            if !visited.insert(name.clone()) {
                continue;
            }
            if !self.pr {
                pending.extend(Vec::<String>::deserialize(&row["deps"])?);
            }
            if reported.contains_key(&name) {
                if !inputs::report_name(&name) {
                    return Err("invalid checkout Report name".into());
                }
                reports.insert(name);
            }
        }
        Ok(reports)
    }
}

fn present(root: &Path, name: &str) -> bool {
    let mut build = root.to_owned();
    for component in [".lake", "build", "lean-inspector", "modules"] {
        build.push(component);
        if build.is_symlink() {
            return false;
        }
    }
    report_shard::report_outputs(name).iter().all(|file| {
        root.join(".lake/build")
            .join(file)
            .symlink_metadata()
            .is_ok_and(|m| m.is_file())
    })
}

type Units = [(String, Value)];

impl Recovery<'_> {
    pub(super) fn units(&self, workspace: &Workspace, wanted: &Names) -> Result<Resolved> {
        let targets = self
            .targets
            .as_object()
            .ok_or("missing Report targets")?
            .iter()
            .map(|(n, v)| (n.clone(), v["key"].as_str().map(str::to_owned)))
            .collect();
        let query = catalog_resolver::Request {
            source: None,
            mathlib: self.mathlib.into(),
            wanted: wanted.clone(),
            targets,
            runtime_files: None,
        };
        let mut pending = None;
        catalog_resolver::resolve(
            query,
            &mut |args, seconds| batch::final_read(args, seconds, &mut pending),
            &|k| env::var(k).unwrap_or_default(),
            |missing, _| workspace.supplement(self.root, missing),
        )
    }

    pub(super) fn install_units(
        &self,
        downloads: &mut Downloads,
        units: &Units,
        wanted: &Names,
        fact_keys: Option<&BTreeMap<String, String>>,
    ) -> Result<Names> {
        if wanted.is_empty() || units.is_empty() {
            return Ok(Names::new());
        }
        let modules = modules_for(self.modules, wanted)?;
        let mut pending = None;
        let mut installer = Installer::at(
            self.root,
            self.destination,
            &modules,
            self.trusted,
            self.projections,
            Names::new(),
        )?;
        let request = Selection {
            units,
            wanted,
            addresses: None,
            fact_keys,
        };
        downloads
            .selected(
                request,
                &mut |args, seconds| batch::final_read(args, seconds, &mut pending),
                &|k| env::var(k).unwrap_or_default(),
                |file, unit, receipt, members| installer.install(file, unit, receipt, members),
            )
            .inspect_err(|_| installer.stop_reader())
    }

    fn cache(&mut self, workspace: &Workspace, wanted: &Names, stats: &mut Stats) -> Result<()> {
        let units = (|| {
            let catalog = self.units(workspace, wanted)?;
            self.install_units(
                &mut Downloads::new()?,
                &catalog.units,
                &catalog.matches,
                None,
            )
        })();
        stats
            .restored_module_names
            .extend(admit(false, units, "unit cache lookup unavailable")?);
        let missing = wanted - &stats.restored_module_names;
        if !missing.is_empty() {
            stats.restored_module_names.extend(self.actions(&missing)?);
        }
        stats.actions_cache_restored = stats.restored_module_names.len();
        stats
            .actions_cache_module_names
            .clone_from(&stats.restored_module_names);
        Ok(())
    }
}

fn lookup(root: &Path, workspace: &Workspace, input: &Input, stats: &mut Stats) -> Result<()> {
    if input.roots.is_empty() {
        return Ok(());
    }
    let inventory = workspace.restore(root, &input.requested, input.pr)?;
    let reports = input.reports(&inventory)?;
    let present: Names = reports
        .iter()
        .filter(|name| present(root, name))
        .cloned()
        .collect();
    stats.requested = reports.len();
    stats.already_present = present.len();
    let targets = &inventory["targets"];
    let wanted: Names = reports
        .difference(&present)
        .filter(|name| {
            targets[*name]["key"]
                .as_str()
                .is_some_and(|k| !k.is_empty())
        })
        .cloned()
        .collect();
    let cache = env::var_os("TRURETURING_REPORT_CACHE").is_some_and(|v| !v.is_empty());
    if (input.pr && !cache) || (!input.pr && wanted.is_empty()) {
        return Ok(());
    }
    let modules = coordinator_wave::module_rows(&inventory)?;
    let mathlib = catalog_checkout::publication_mathlib(root)?;
    let build = root.join(".lake/build");
    let mut recovery = Recovery::new(root, &modules, targets, "", &mathlib, &build)?;
    let direct = env::var_os("STRATALINT_SCOPED_REPORT_DRIVER").is_none_or(|v| v == "direct");
    recovery.projections = input.pr || direct;
    recovery.trusted = input.pr;
    if input.pr {
        let destination = env::var_os("STRATALINT_REPORT_FACT_SELECTION")
            .filter(|v| direct && !v.is_empty())
            .map(PathBuf::from);
        let (details, restored, missed) = recovery.pull_request(
            workspace,
            &input.roots,
            &reports,
            &present,
            destination.as_deref(),
        )?;
        stats.pr = Some(details);
        stats.restored = restored.difference(&present).count();
        stats.actions_cache_restored = stats.restored;
        stats.actions_cache_module_names.clone_from(&restored);
        stats.restored_module_names = restored;
        stats.missed = missed;
        return Ok(());
    }
    if cache {
        admit(
            false,
            recovery.cache(workspace, &wanted, stats),
            "Actions Cache lookup unavailable",
        )?;
    }
    let restored = &mut stats.restored_module_names;
    let missing = &wanted - &*restored;
    if !missing.is_empty() {
        admit(
            false,
            history::promoted(&mut recovery, &missing, restored),
            "promoted reports unavailable",
        )?;
    }
    let missing = &wanted - &*restored;
    if !missing.is_empty() {
        history::early(&recovery, missing, restored, &mut stats.versions)?;
    }
    Ok(())
}

fn command(pr: bool) -> Result<()> {
    let verb = if pr {
        "report-restore-pr"
    } else {
        "report-restore"
    };
    super::super::reuse::supervised_in(
        "TRURETURING_REPORT_RESTORE_PARENT",
        verb,
        || restore(pr),
        |cmd| {
            let input = env::args_os().nth(2).ok_or("missing Report input")?;
            let selected = if pr {
                let bytes = fs::read(&input)?;
                Input::parse(&bytes, true)?;
                Some(bytes)
            } else {
                None
            };
            let scratch = Workspace::scratch(&env::current_dir()?.canonicalize()?)?;
            cmd.arg(verb);
            if let Some(bytes) = selected {
                let path = scratch.path().join("selection.json");
                fs::write(&path, bytes)?;
                cmd.arg(path);
            } else {
                cmd.arg(input);
            }
            Ok((scratch, || Ok(())))
        },
    )
}

fn restore(pr: bool) -> Result<()> {
    let path = env::args_os().nth(2).ok_or("missing Report input")?;
    let root = env::current_dir()?.canonicalize()?;
    // The historical launcher freezes PR authority before installing anything.
    // Push accepts an ordinary targets file and opens it only after activation.
    let read = || Input::parse(&fs::read(&path)?, pr);
    let selection = pr.then(read).transpose()?;
    let workspace = Workspace::open(&root)?;
    let input = match selection {
        Some(input) => input,
        None => read()?,
    };
    let mut stats = Stats::default();
    admit(
        false,
        lookup(&root, &workspace, &input, &mut stats),
        "lookup unavailable",
    )?;
    if stats.pr.is_none() {
        stats.finish()?
    }
    println!("{}", serde_json::to_string(&stats)?);
    Ok(())
}

pub(crate) fn run() -> Result<()> {
    command(false)
}
pub(crate) fn pr() -> Result<()> {
    command(true)
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;
    use std::os::unix::fs::symlink;

    #[test]
    fn pr_authority_precedes_optional_reads_and_ignores_duplicate_names() -> Result<()> {
        for row in [
            json!({"roots":["A"],"members":[]}),
            json!({"roots":["A"],"members":["A","../B"]}),
            json!({"roots":["A"],"members":["A",false]}),
            json!({"roots":null,"members":[]}),
            json!({"members":[]}),
        ] {
            assert!(Input::parse(&serde_json::to_vec(&row)?, true).is_err());
        }
        let input = Input::parse(br#"{"roots":["A","A"],"members":["C","A","C"]}"#, true)?;
        assert_eq!(input.roots, Names::from(["A".into()]));
        assert_eq!(input.requested, ["A", "C"]);
        Ok(())
    }

    #[test]
    fn pr_members_are_final_but_push_expands_imports_and_utility_roots() -> Result<()> {
        let inventory = json!({
            "reported":{"A":"a","B":"b","Utility":"u","Skipped":"s"},
            "targets":{"A":{"deps":["Compiler"]},"B":{"deps":["A"]},"Compiler":{"deps":["B"]},
                "Utility":{"deps":[]},"Skipped":{"deps":[]}},
            "scope_roots":["Utility"]
        });
        let pr = Input::parse(
            br#"{"roots":["A"],"members":["A","Compiler","Missing"]}"#,
            true,
        )?;
        assert_eq!(pr.reports(&inventory)?, Names::from(["A".into()]));
        let push = Input::parse(b" A\nA  ", false)?;
        assert_eq!(
            push.reports(&inventory)?,
            Names::from(["A".into(), "B".into(), "Utility".into()])
        );
        Ok(())
    }

    #[test]
    fn already_present_requires_three_real_files_and_real_parents() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = dir.path();
        let live = root.join(".lake/build/lean-inspector/modules");
        fs::create_dir_all(&live)?;
        let trace = live.join("A.zip.trace");
        for path in ["A.zip", "A.zip.hash"] {
            fs::write(live.join(path), [])?;
        }
        assert!(!present(root, "A"));
        symlink("A.zip", &trace)?;
        assert!(!present(root, "A"));
        fs::remove_file(&trace)?;
        fs::write(&trace, [])?;
        assert!(present(root, "A"));
        fs::rename(&live, root.join("other"))?;
        symlink(root.join("other"), live)?;
        assert!(!present(root, "A"));
        Ok(())
    }
}
