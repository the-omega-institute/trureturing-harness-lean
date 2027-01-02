//! Prepare the assigned Report inputs once, before the first publication attempt.
use std::collections::{BTreeMap, BTreeSet};
#[cfg(verus_keep_ghost)]
use vstd::{laws_cmp::obeys_cmp, prelude::*};

// Keep the pinned planner's distinction between external and internal
// imports. Only the external set reaches this test.
#[cfg_attr(verus_keep_ghost, verus_spec(keep => ensures
    keep == (name.len() >= 7 && name@[0] == 65 && name@[1] == 114 &&
        name@[2] == 99 && name@[3] == 104 && name@[4] == 105 &&
        name@[5] == 118 && name@[6] == 101 &&
        (name.len() == 7 || name@[7] == 46)),
))]
pub(super) fn archive(name: &[u8]) -> bool {
    name.len() >= 7
        && name[0] == 65
        && name[1] == 114
        && name[2] == 99
        && name[3] == 104
        && name[4] == 105
        && name[5] == 118
        && name[6] == 101
        && (name.len() == 7 || name[7] == 46)
}

#[cfg(verus_keep_ghost)]
verus! {
    pub(super) open spec fn closed<K>(graph: Map<K,Vec<K>>, scope: Set<K>) -> bool {
        forall|n:K| #[trigger] scope.contains(n) && graph.dom().contains(n)
            ==> graph[n]@.to_set().subset_of(scope)
    }
}

// A successful walk is the least dependency-closed set containing all
// direct Report inputs. The planner may report the same input many times.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires obeys_cmp::<K>(), graph@.dom().finite(),
    ensures
        result.is_none() ==> !(exists|s:Set<K>| roots@.to_set().subset_of(s) &&
            #[trigger] closed(graph@,s) && s.subset_of(graph@.dom())),
        result is Some ==> {
        let set = result.unwrap();
        &&& roots@.to_set().subset_of(set@)
        &&& set@.subset_of(graph@.dom())
        &&& closed(graph@,set@)
        &&& forall|s:Set<K>| roots@.to_set().subset_of(s) && #[trigger] closed(graph@,s) ==> set@.subset_of(s)
    },
))]
pub(super) fn closure<K: Ord + Copy>(
    graph: &BTreeMap<K, Vec<K>>,
    roots: Vec<K>,
) -> Option<BTreeSet<K>> {
    let mut stack = roots;
    let mut seen = BTreeSet::<K>::new();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            graph@.dom().finite(), obeys_cmp::<K>(),
            seen@.finite(), seen@.subset_of(graph@.dom()),
            roots@.to_set().subset_of(seen@ + stack@.to_set()),
            forall|n:K| #[trigger] seen@.contains(n) ==> graph@[n]@.to_set().subset_of(seen@ + stack@.to_set()),
            forall|s:Set<K>| roots@.to_set().subset_of(s) && #[trigger] closed(graph@,s) ==> (seen@ + stack@.to_set()).subset_of(s),
        decreases graph@.dom().difference(seen@).len(), stack.len(),
    ))]
    while !stack.is_empty() {
        let name = take(&mut stack)?;
        if !seen.contains(&name) {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|s:Set<K>| roots@.to_set().subset_of(s) && #[trigger] closed(graph@,s) &&
                    s.subset_of(graph@.dom()) implies graph@.dom().contains(name) by {
                    assert(s.contains(name));
                }
            }
            let deps = graph.get(&name)?;
            #[cfg(verus_keep_ghost)]
            proof! {
                graph@.dom().lemma_set_insert_diff_decreases(seen@, name);
                assert forall|s:Set<K>| roots@.to_set().subset_of(s) && #[trigger] closed(graph@,s)
                    implies deps@.to_set().subset_of(s) by {
                    assert(s.contains(name));
                }
            }
            seen.insert(name);
            extend(&mut stack, deps);
        }
    }
    Some(seen)
}

#[cfg_attr(verus_keep_ghost, verus_spec(name =>
    ensures name.is_some() == (old(s).len()>0),
        name is Some ==> old(s)@.to_set() == s@.to_set().insert(name.unwrap()) && s.len() < old(s).len(),
))]
fn take<K: Copy>(s: &mut Vec<K>) -> Option<K> {
    let item = s.pop()?;
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(old(s)@ =~= s@.push(item));
        s@.lemma_push_to_set_commute(item);
    }
    Some(item)
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures s@.to_set() == old(s)@.to_set() + deps@.to_set(),
))]
fn extend<K: Copy>(s: &mut Vec<K>, deps: &[K]) {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= deps.len(),
            old(s)@.to_set().subset_of(s@.to_set()),
            s@.to_set().subset_of(old(s)@.to_set() + deps@.to_set()),
            forall|j:int| 0 <= j < i ==> s@.to_set().contains(#[trigger] deps@[j]),
        decreases deps.len() - i,
    ))]
    while i < deps.len() {
        #[cfg(verus_keep_ghost)]
        proof! { s@.lemma_push_to_set_commute(deps@[i as int]); }
        s.push(deps[i]);
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|x:K| deps@.to_set().contains(x) implies s@.to_set().contains(x) by {
            assert(deps@.contains(x));
        }
        assert(s@.to_set() =~= old(s)@.to_set()+deps@.to_set());
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) use native::install_facets;
#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{members, prepare, Facets, Imports};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{archive, closure, BTreeMap, BTreeSet};
    use crate::report_cache::{
        batch::{self, Attempt, Batch},
        catalog_checkout::{self, Assignment, External, Projection, Sources},
        catalog_resolver, request,
        unit_install::{Cancelled, Installer},
        unit_restore,
    };
    use crate::{child, final_report, inputs, policy, report_shard::InstallMask};
    use serde_json::{json, Value};
    use std::{
        env,
        path::Path,
        process::{Command, Stdio},
    };

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    type Names = BTreeSet<String>;
    type Modules = BTreeMap<String, (String, Value)>;

    pub(crate) fn members(plan: &Value, lane: usize) -> Result<Vec<String>> {
        let mut names = Names::new();
        for group in plan["lanes"][lane]
            .as_array()
            .ok_or("missing Report assignment")?
        {
            let group = group.as_str().ok_or("invalid Report assignment")?;
            for name in plan["shards"][group]["members"]
                .as_array()
                .ok_or("missing Report members")?
            {
                names.insert(name.as_str().ok_or("invalid Report member")?.to_owned());
            }
        }
        Ok(names.into_iter().collect())
    }

    fn imports(row: &Value) -> Result<Vec<&str>> {
        row.as_array()
            .ok_or("missing Report imports")?
            .iter()
            .map(|name| name.as_str().ok_or_else(|| "invalid Report import".into()))
            .collect()
    }

    // Materialization takes only direct inputs. Archive lookup and compiler
    // restoration need their transitive imports from the same checked rows.
    fn direct_inputs<'a, 'b>(
        names: impl IntoIterator<Item = &'b str>,
        projection: &'a Projection,
    ) -> Result<BTreeSet<&'a str>> {
        let mut roots = BTreeSet::new();
        for name in names {
            let row = projection
                .targets
                .get(name)
                .ok_or("missing Report target")?;
            roots.extend(imports(
                row.get("report_inputs").ok_or("missing Report inputs")?,
            )?);
        }
        Ok(roots)
    }

    // The worker companion consumes [reports, direct inputs]. Keep the
    // direct inputs separate from the compiler closure.
    #[derive(Debug, serde::Serialize)]
    pub(crate) struct Facets(Vec<String>, BTreeSet<String>);

    impl Facets {
        pub(crate) fn count(&self) -> usize {
            self.0.len()
        }

        pub(crate) fn pending(
            names: &[String],
            restored: &Names,
            projection: &Projection,
        ) -> Result<Option<Self>> {
            let missing = final_report::positions(names, restored, false);
            if missing.is_empty() {
                return Ok(None);
            }
            let reports: Vec<_> = missing.into_iter().map(|i| names[i].clone()).collect();
            let inputs = direct_inputs(reports.iter().map(String::as_str), projection)?
                .into_iter()
                .map(str::to_owned)
                .collect();
            Ok(Some(Self(reports, inputs)))
        }
    }

    fn dependencies(projection: &Projection) -> Result<BTreeMap<&str, Vec<&str>>> {
        let mut graph = BTreeMap::new();
        for (name, row) in &projection.targets {
            graph.insert(
                name.as_str(),
                imports(row.get("deps").ok_or("missing compiler imports")?)?,
            );
        }
        Ok(graph)
    }

    // Intern in module order once per full checkout. The sentinel for a
    // missing import is outside the graph, so an unrelated gap stays lazy.
    pub(crate) struct Imports {
        names: Vec<String>,
        graph: BTreeMap<usize, Vec<usize>>,
    }

    impl Imports {
        pub(crate) fn new(projection: &Projection) -> Result<Self> {
            let deps = dependencies(projection)?;
            let ids: BTreeMap<_, _> = deps
                .keys()
                .copied()
                .enumerate()
                .map(|(i, name)| (name, i))
                .collect();
            let graph = deps
                .into_values()
                .enumerate()
                .map(|(i, edges)| {
                    (
                        i,
                        edges
                            .into_iter()
                            .map(|n| ids.get(n).copied().unwrap_or(ids.len()))
                            .collect(),
                    )
                })
                .collect();
            Ok(Self {
                names: projection.targets.keys().cloned().collect(),
                graph,
            })
        }

        pub(crate) fn scope(&self, facets: &Facets) -> Result<Vec<String>> {
            let ids = facets
                .1
                .iter()
                .map(String::as_str)
                .map(|name| {
                    self.names
                        .binary_search_by(|n| n.as_str().cmp(name))
                        .unwrap_or(self.names.len())
                })
                .collect();
            let scope = closure(&self.graph, ids).ok_or("unknown Report input")?;
            Ok(scope.into_iter().map(|i| self.names[i].clone()).collect())
        }
    }

    // #631 has already asked Lean for the external imports of each module.
    fn archives<'a>(
        names: &[String],
        projection: &Projection,
        external: Option<&'a External>,
    ) -> Result<BTreeSet<&'a str>> {
        let roots = direct_inputs(names.iter().map(String::as_str), projection)?;
        let mut archives = BTreeSet::new();
        if roots.is_empty() {
            return Ok(archives);
        }
        let external = external.ok_or("missing external imports from the pinned Report planner")?;
        let graph = dependencies(projection)?;
        let scope = closure(&graph, roots.into_iter().collect()).ok_or("unknown Report input")?;
        for name in scope {
            for module in external
                .get(name)
                .ok_or("incomplete external imports from the pinned Report planner")?
            {
                if archive(module.as_bytes()) {
                    archives.insert(module.as_str());
                }
            }
        }
        Ok(archives)
    }

    fn prepare_archives(
        root: &Path,
        names: &[String],
        projection: &Projection,
        external: Option<&External>,
        run: impl FnOnce(&mut Command) -> Result<std::process::ExitStatus>,
    ) -> Result<()> {
        if !root.join(".lake/packages/mathlib/Archive").is_dir() {
            return Ok(());
        }
        let selected = archives(names, projection, external)?;
        if selected.is_empty() {
            return Ok(());
        }
        let mut child = Command::new("lake");
        child
            .current_dir(root)
            .stdin(Stdio::null())
            .stdout(Stdio::from(std::io::stderr()))
            .args(["-d", "tools/lean-inspector-reg", "--no-cache", "build"])
            .args(
                selected
                    .iter()
                    .map(|name| format!("@mathlib/+{name}:leanArts")),
            );
        let status = run(&mut child)?;
        if !status.success() {
            return Err(format!("preparing pinned Mathlib Report inputs failed: {status}").into());
        }
        Ok(())
    }

    fn local_key<'a>(projection: &'a Projection, name: &str) -> Option<&'a str> {
        projection.targets.get(name)?.get("key")?.as_str()
    }

    fn matches(plan: &Value, names: &[String], projection: &Projection) -> bool {
        final_report::all_match(names.len(), |i| {
            let name = &names[i];
            plan["targets"][name]["key"].as_str().is_some_and(|key| {
                policy::report_digest(key.as_bytes()) && local_key(projection, name) == Some(key)
            })
        })
    }

    fn bindings(
        names: &[String],
        mut sources: Sources,
        projection: &Projection,
    ) -> Result<Modules> {
        names
            .iter()
            .map(|name| {
                let source = sources.remove(name).ok_or("missing Report source")?.source;
                let path = projection
                    .reported
                    .get(name)
                    .ok_or("unregistered Report target")?;
                let utility = projection
                    .utilities
                    .get(path)
                    .cloned()
                    .unwrap_or(Value::Null);
                Ok((name.clone(), (source, utility)))
            })
            .collect()
    }

    // The same archive and Lake checks apply to units and legacy singletons.
    // Never request the old single-member key for a verified unit hit.
    fn facets(
        root: &Path,
        mathlib: &str,
        names: &[String],
        projection: &Projection,
        modules: &Modules,
        mut hits: Names,
        attempt: &mut Attempt<'_>,
    ) -> Result<Names> {
        let mut keys = BTreeMap::new();
        for i in final_report::positions(names, &hits, false) {
            let name = &names[i];
            let key = local_key(projection, name).ok_or("missing Report key")?;
            if keys.insert(key, name).is_some() {
                return Err("duplicate Report key".into());
            }
        }
        if keys.is_empty() {
            return Ok(hits);
        }
        // The installer restores a pending signal after the directory drops.
        let mut installer = Installer::protected(root, modules, false);
        hits.extend(install_facets(
            &mut installer,
            mathlib,
            keys,
            attempt,
            false,
        )?);
        Ok(hits)
    }

    pub(in crate::report_cache) fn install_facets(
        installer: &mut Installer<'_>,
        mathlib: &str,
        keys: BTreeMap<&str, &String>,
        attempt: &mut Attempt<'_>,
        standalone: bool,
    ) -> Result<Names> {
        let mut hits = Names::new();
        let dir = tempfile::tempdir()?;
        let receipts = Batch::facets(
            dir.path(),
            keys.keys().copied().collect(),
            attempt,
            standalone,
        )?;
        for (key, receipt) in receipts
            .as_object()
            .ok_or("invalid Report facet receipts")?
        {
            let name = keys
                .get(key.as_str())
                .ok_or("unexpected Report facet receipt")?;
            let result = (|| -> Result<Names> {
                let fingerprint = inputs::shard_fingerprint(json!([mathlib, [[name, key]]]))?;
                let unit = json!({"members":[name],"fingerprint":fingerprint});
                installer.install(
                    &dir.path().join(format!("{key}.tar.gz")),
                    &unit,
                    receipt,
                    &Names::from([(*name).clone()]),
                )
            })();
            match result {
                Ok(installed) => hits.extend(installed),
                Err(error) if error.is::<Cancelled>() => return Err(error),
                Err(error) => eprintln!("Early report Actions Cache input {key}: {error}"),
            }
        }
        Ok(hits)
    }

    fn restore(
        root: &Path,
        plan: &Value,
        names: &[String],
        modules: Modules,
        projection: Projection,
        manifest: &Path,
        attempt: &mut Attempt<'_>,
        environment: &impl Fn(&str) -> String,
    ) -> Result<Names> {
        let mathlib = plan["mathlib"].as_str().ok_or("missing Report Mathlib")?;
        let source = plan["source"].as_str().ok_or("missing Report source")?;
        let request = catalog_resolver::Request {
            mathlib: mathlib.into(),
            source: Some(source.into()),
            wanted: names.iter().cloned().collect(),
            targets: projection
                .targets
                .keys()
                .map(|n| (n.clone(), local_key(&projection, n).map(str::to_owned)))
                .collect(),
            runtime_files: None,
        };
        let catalog = catalog_resolver::resolve(request, attempt, environment, |missing, _| {
            catalog_checkout::supplement(root, manifest, missing)
        })?;
        let (hits, modules) =
            unit_restore::restore_lane(root, catalog, modules, attempt, environment)?;
        facets(root, mathlib, names, &projection, &modules, hits, attempt)
    }

    fn assigned(
        root: &Path,
        plan: &Value,
        names: &[String],
        checkout: Assignment,
        environment: &impl Fn(&str) -> String,
        run: impl FnOnce(&mut Command) -> Result<std::process::ExitStatus>,
        attempt: &mut Attempt<'_>,
    ) -> Result<Option<Names>> {
        let Assignment {
            sources,
            projection,
            external,
            manifest,
        } = checkout;
        if !matches(plan, names, &projection) {
            return Err("final report cache inputs differ from the pinned checkout".into());
        }
        prepare_archives(root, names, &projection, external.as_ref(), run)?;
        drop(external);
        if environment("LEAN_MODULE_ACTIONS_CACHE") != "1" {
            return Ok(None);
        }
        let modules = bindings(names, sources, &projection)?;
        restore(
            root,
            plan,
            names,
            modules,
            projection,
            &manifest,
            attempt,
            environment,
        )
        .map(Some)
    }

    // Standalone archive reads have no authority to run Lake builds. The
    // worker owns the installation lock and the original protected plan.
    pub(crate) fn prepare(root: &Path, plan: &Value, lane: usize) -> Result<bool> {
        let environment = |key: &str| env::var(key).unwrap_or_default();
        prepare_with(plan, lane, &environment, |names| {
            let checkout = catalog_checkout::assigned(root, names)?;
            let mut pending = None;
            if let Some(hits) = assigned(
                root,
                plan,
                names,
                checkout,
                &environment,
                |cmd| {
                    let mask = InstallMask::block()?;
                    mask.restore_in_child(cmd);
                    child::group_status(cmd, || mask.check())
                },
                &mut |args, seconds| batch::final_read(args, seconds, &mut pending),
            )? {
                eprintln!(
                    "Final report lane {lane}: restored {}/{} reports from CI Cache.",
                    hits.len(),
                    names.len()
                );
            }
            Ok(())
        })
    }

    fn prepare_with(
        plan: &Value,
        lane: usize,
        environment: &impl Fn(&str) -> String,
        read: impl FnOnce(&[String]) -> Result<()>,
    ) -> Result<bool> {
        if !request::publisher(environment, &environment("GITHUB_EVENT_NAME")) {
            return Ok(false);
        }
        let names = members(plan, lane)?;
        if names.is_empty() {
            return Ok(false);
        }
        if let Err(error) = read(&names) {
            if error.is::<Cancelled>()
                || error.is::<child::GroupCleanup>()
                || error.is::<crate::report_cache::catalog_reader::InvalidMapping>()
                || error
                    .downcast_ref::<std::io::Error>()
                    .is_some_and(|e| e.kind() == std::io::ErrorKind::Interrupted)
            {
                return Err(error);
            }
            eprintln!("Existing report cache entries unavailable: {error}");
        }
        Ok(true)
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use crate::report_cache::{
            batch::Outcome,
            catalog_reader::identity,
            service_tests::{environment, Service, SOURCE},
        };
        use std::{fs, os::unix::process::ExitStatusExt, process::ExitStatus};
        const MATHLIB: &str = "56a005855ea17e0b0958f73ec801ae140b0a1679";

        fn projection() -> Projection {
            serde_json::from_value(json!({
                "targets":{
                    "A":{"key":"1".repeat(64),"report_inputs":["A","Claim"],"deps":[]},
                    "B":{"key":"2".repeat(64),"report_inputs":["B"],"deps":[]},
                    "Claim":{"deps":["D","A"]},"D":{"deps":["Claim"]},
                    "Elsewhere":{"deps":[]}
                },
                "reported":{"A":"alias","B":"B.lean"},
                "utilities":{"alias":{"claimModule":"Claim"}}
            }))
            .unwrap()
        }
        fn plan() -> Value {
            json!({
                "source":SOURCE,"mathlib":MATHLIB,"lanes":[["All","Saved"],[],["Other"]],
                "shards":{"All":{"members":["B"]},"Saved":{"members":["A"]},"Other":{"members":["Elsewhere"]}},
                "inherited":{"Saved":{}},"targets":{"A":{"key":"1".repeat(64)},"B":{"key":"2".repeat(64)}}
            })
        }

        #[test]
        fn inherited_members_and_transitive_utility_imports_precede_any_cache_read() -> Result<()> {
            let dir = tempfile::tempdir()?;
            let root = dir.path();
            let lane = members(&plan(), 0)?;
            assert_eq!(lane, ["A", "B"]);
            assert!(members(&plan(), 1)?.is_empty());
            let mut rows = projection();
            assert!(matches(&plan(), &lane, &rows));
            let sources = serde_json::from_value(
                json!({"A":{"source":"foo/A.lean"},"B":{"source":"B.lean"}}),
            )?;
            let modules = bindings(&lane, sources, &rows)?;
            assert_eq!(modules["A"].1["claimModule"], "Claim");
            assert!(modules["B"].1.is_null());
            let mut external: External = serde_json::from_value(json!({
                "A":["Mathlib.Init","Archived","ArchiveExtra.M"], "B":["Archive.Z"],
                "Claim":["Archive.Z"],"D":["Archive","Archive.A"],"Elsewhere":["Archive.Out"]
            }))?;
            prepare_archives(root, &lane, &rows, None, |_| panic!())?;
            fs::create_dir_all(root.join(".lake/packages/mathlib/Archive"))?;
            assert!(archives(&lane, &rows, None).is_err());
            for code in [0, 23, 0] {
                let mut calls = 0;
                let result = prepare_archives(root, &lane, &rows, Some(&external), |cmd| {
                    calls += 1;
                    assert_eq!(cmd.get_current_dir(), Some(root));
                    assert_eq!(cmd.get_program(), "lake");
                    assert_eq!(
                        cmd.get_args().collect::<Vec<_>>(),
                        [
                            "-d",
                            "tools/lean-inspector-reg",
                            "--no-cache",
                            "build",
                            "@mathlib/+Archive:leanArts",
                            "@mathlib/+Archive.A:leanArts",
                            "@mathlib/+Archive.Z:leanArts"
                        ]
                    );
                    Ok(ExitStatus::from_raw(code << 8))
                });
                assert_eq!(calls, 1);
                assert_eq!(result.is_ok(), code == 0);
            }
            // A failed child is a recoverable read error. The worker's
            // own cancellation takes the installer's rollback path.
            assert!(prepare_with(&plan(), 0, &environment, |names| {
                prepare_archives(root, names, &rows, Some(&external), |_| {
                    Ok(ExitStatus::from_raw(libc::SIGKILL))
                })
            })?);
            external.remove("D");
            assert!(archives(&lane, &rows, Some(&external)).is_err());
            rows.targets
                .get_mut("A")
                .unwrap()
                .insert("report_inputs".into(), json!(["A"]));
            prepare_archives(root, &lane[..1], &rows, Some(&external), |_| panic!())?;
            rows.targets
                .get_mut("A")
                .unwrap()
                .insert("deps".into(), json!(["Missing"]));
            assert!(archives(&lane, &rows, Some(&external)).is_err());
            rows.targets
                .get_mut("A")
                .unwrap()
                .insert("key".into(), Value::Null);
            assert!(!matches(&plan(), &lane, &rows));
            Ok(())
        }

        #[test]
        fn only_unrestored_reports_need_their_own_inputs_and_uninstalled_dependencies() -> Result<()>
        {
            let mut rows = projection();
            rows.targets
                .get_mut("B")
                .unwrap()
                .insert("deps".into(), json!(["D"]));
            let graph = Imports::new(&rows)?;
            let group = ["A", "B"].map(String::from);
            let request = Facets::pending(&group, &Names::new(), &rows)?.unwrap();
            assert_eq!(json!(request), json!([["A", "B"], ["A", "B", "Claim"]]));
            let restored = Names::from(["A".into()]);
            let request = Facets::pending(&group, &restored, &rows)?.unwrap();
            assert_eq!(json!(request), json!([["B"], ["B"]]));
            // A was restored as a report, but B still imports its compiler input.
            let scope = graph.scope(&request)?;
            assert_eq!(scope, ["A", "B", "Claim", "D"]);
            let mut installed = Names::from(["D".into(), "Elsewhere".into()]);
            assert_eq!(
                final_report::positions(&scope, &installed, false),
                [0, 1, 2]
            );
            installed.insert("A".into());
            let remaining = final_report::positions(&scope, &installed, false);
            assert_eq!(scope[remaining[0]], "B");
            installed.extend(["Claim", "B"].map(String::from));
            assert!(final_report::positions(&scope, &installed, false).is_empty());
            installed.clear();
            assert_eq!(
                final_report::positions(&scope, &installed, false),
                [0, 1, 2, 3]
            );
            assert_eq!(
                final_report::positions(&["B", "A", "B"].map(String::from), &restored, true),
                [1]
            );
            assert!(Facets::pending(&group, &Names::from(group.clone()), &rows)?.is_none());
            Ok(())
        }

        #[test]
        fn disabled_cache_still_prepares_archives_after_checking_all_lane_keys() -> Result<()> {
            let root = tempfile::tempdir()?;
            fs::create_dir_all(root.path().join(".lake/packages/mathlib/Archive"))?;
            let mut plan = plan();
            let mut calls = 0;
            for valid in [true, false] {
                if !valid {
                    plan["targets"]["B"]["key"] = json!("0".repeat(64));
                }
                let checkout = Assignment {
                    sources: Sources::new(),
                    projection: projection(),
                    external: Some(serde_json::from_value(json!({
                        "A":[],"B":[],"Claim":[],"D":["Archive.A"]
                    }))?),
                    manifest: root.path().join("unused"),
                };
                let checked = prepare_with(&plan, 0, &environment, |names| {
                    let result = assigned(
                        root.path(),
                        &plan,
                        names,
                        checkout,
                        &environment,
                        |cmd| {
                            calls += 1;
                            assert_eq!(
                                cmd.get_args().last().unwrap(),
                                "@mathlib/+Archive.A:leanArts"
                            );
                            Ok(ExitStatus::from_raw(0))
                        },
                        &mut |_, _| panic!("disabled cache"),
                    );
                    assert_eq!(result.is_ok(), valid);
                    assert!(result?.is_none());
                    Ok(())
                })?;
                assert!(checked);
                assert_eq!(calls, 1);
            }
            Ok(())
        }

        #[test]
        fn unit_hits_exclude_only_verified_names_from_the_legacy_checkpoint() -> Result<()> {
            let root = tempfile::tempdir()?;
            let names = members(&plan(), 0)?;
            let hits = Names::from(["A".into()]);
            let mut calls = 0;
            let found = facets(
                root.path(),
                MATHLIB,
                &names,
                &projection(),
                &Modules::new(),
                hits.clone(),
                &mut |args, seconds| {
                    calls += 1;
                    assert_eq!(seconds, 120);
                    assert_eq!(args[0], "get");
                    assert_eq!(
                        serde_json::from_slice::<Value>(&fs::read(&args[1])?)?,
                        json!(["2".repeat(64)])
                    );
                    fs::write(Path::new(&args[2]).join("hits.json"), "{}")?;
                    Ok(Outcome::Interrupted)
                },
            )?;
            assert_eq!(calls, 1);
            assert_eq!(found, hits);
            facets(
                root.path(),
                MATHLIB,
                &names,
                &projection(),
                &Modules::new(),
                names.iter().cloned().collect(),
                &mut |_, _| panic!(),
            )?;
            assert!(facets(
                root.path(),
                MATHLIB,
                &names,
                &projection(),
                &Modules::new(),
                hits,
                &mut |_, _| Ok(Outcome::Timeout)
            )
            .is_err());
            Ok(())
        }

        #[test]
        fn pinned_catalog_then_unit_then_facets_and_no_fallback_after_bad_catalog() -> Result<()> {
            let root = tempfile::tempdir()?;
            let names = members(&plan(), 0)?;
            let compiler = "b".repeat(64);
            let row = inputs::unit_row(json!([
                compiler,
                ["a".repeat(64), "c".repeat(64), 12],
                MATHLIB,
                [["A", "1".repeat(64)]],
                null
            ]))?;
            let id = identity(MATHLIB, Some(SOURCE));
            for bad in [false, true, false] {
                let service = Service::default();
                let body = json!({"schema":crate::catalog::SCHEMA,"mathlib":MATHLIB,"source":if bad {MATHLIB} else {SOURCE},
                    "keys":{"A":"1".repeat(64)},"units":{(compiler.clone()):row}});
                service.seed_catalog(&id, SOURCE, serde_json::to_vec(&body)?);
                let mut calls = Vec::new();
                let result = restore(
                    root.path(),
                    &plan(),
                    &names,
                    Modules::new(),
                    projection(),
                    root.path(),
                    &mut |args, seconds| {
                        assert_eq!(seconds, 120);
                        let ids: Value = serde_json::from_slice(&fs::read(&args[1])?)?;
                        match args[0].as_str() {
                            "get-catalog" => {
                                assert_eq!(ids, json!([id]));
                                assert_eq!(args[3], SOURCE)
                            }
                            "get-unit" => assert_eq!(ids, json!([row["id"]])),
                            "get" => assert_eq!(ids, json!(["1".repeat(64), "2".repeat(64)])),
                            _ => panic!("unexpected cache operation"),
                        }
                        calls.push(args[0].clone());
                        request::dispatch(&service, args, environment)?;
                        Ok(Outcome::Complete)
                    },
                    &environment,
                );
                if bad {
                    assert!(result.is_err());
                    assert_eq!(calls, ["get-catalog"]);
                } else {
                    assert!(result?.is_empty());
                    assert_eq!(calls, ["get-catalog", "get-unit", "get"]);
                }
                assert!(!root.path().join(".lake").exists());
            }
            Ok(())
        }
        #[test]
        fn cancellation_during_a_cache_read_reaps_the_child_before_removing_downloads() -> Result<()>
        {
            use crate::child::Managed;
            use std::time::{Duration, Instant};
            const MODE: &str = "REPORT_FINAL_DOWNLOAD_TEST_MODE";
            const TEST: &str = "report_cache::lane_restore::native::tests::cancellation_during_a_cache_read_reaps_the_child_before_removing_downloads";
            let child = |mode| -> std::io::Result<Command> {
                let mut cmd = Command::new(env::current_exe()?);
                cmd.args(["--exact", TEST])
                    .env(MODE, mode)
                    .stdout(Stdio::null());
                Ok(cmd)
            };
            match env::var(MODE).as_deref() {
                Ok("lake-helper") => {
                    let lock = fs::File::create("helper.lock")?;
                    lock.lock()?;
                    fs::write("locked", [])?;
                    std::thread::sleep(Duration::from_secs(12));
                    return Ok(());
                }
                Ok("lake-leader") => {
                    // Simulate a successful Lake leader leaving a helper
                    // with a checkout lock and no open output pipes.
                    let _helper = child("lake-helper")?.stderr(Stdio::null()).spawn()?;
                    let start = Instant::now();
                    while !Path::new("locked").exists() {
                        assert!(start.elapsed() < Duration::from_secs(5));
                        std::thread::sleep(Duration::from_millis(5));
                    }
                    return Ok(());
                }
                Ok("downloader") => {
                    std::thread::sleep(std::time::Duration::from_secs(8));
                    return Ok(());
                }
                Ok(mode @ ("int" | "term" | "archive-int" | "archive-term")) => {
                    let signal = if mode.ends_with("int") {
                        libc::SIGINT
                    } else {
                        libc::SIGTERM
                    };
                    if mode.starts_with("archive-") {
                        use rustix::process::{waitid, WaitId, WaitIdOptions};
                        let with_helper = mode == "archive-term";
                        let mask = InstallMask::block()?;
                        let mut cmd = child(if with_helper {
                            "lake-leader"
                        } else {
                            "downloader"
                        })?;
                        mask.restore_in_child(&mut cmd);
                        let started = Instant::now();
                        let calls = std::cell::Cell::new(0);
                        let result = prepare_with(&plan(), 0, &environment, |_| {
                            child::group_status(&mut cmd, || {
                                // First check precedes spawn. Interrupt the
                                // worker alone once its Lake double is live.
                                if calls.replace(calls.get() + 1) == 1 {
                                    if with_helper {
                                        // This isolated process has a single child.
                                        // Observe its exit without reaping it.
                                        waitid(
                                            WaitId::All,
                                            WaitIdOptions::EXITED | WaitIdOptions::NOWAIT,
                                        )?;
                                        assert!(Path::new("locked").exists());
                                        assert!(fs::File::open("helper.lock")?.try_lock().is_err());
                                    }
                                    // SAFETY: the masked thread in this isolated test.
                                    assert_eq!(unsafe { libc::raise(signal) }, 0);
                                    // Leave a signal pending between the last
                                    // successful check and observing leader exit.
                                    if with_helper {
                                        return Ok(());
                                    }
                                }
                                mask.check()
                            })?;
                            panic!("continued after worker cancellation");
                        });
                        let error = result.unwrap_err().downcast::<std::io::Error>().unwrap();
                        assert_eq!(error.kind(), std::io::ErrorKind::Interrupted);
                        if with_helper {
                            let lock = fs::File::open("helper.lock")?;
                            while let Err(error) = lock.try_lock() {
                                assert!(matches!(error, std::fs::TryLockError::WouldBlock));
                                assert!(
                                    started.elapsed() < Duration::from_secs(7),
                                    "helper still holds lock"
                                );
                                std::thread::sleep(Duration::from_millis(5));
                            }
                        } else {
                            assert!(started.elapsed() < Duration::from_secs(3));
                        }
                        // SAFETY: this isolated worker owns just the Lake double.
                        assert_eq!(
                            unsafe { libc::waitpid(-1, std::ptr::null_mut(), libc::WNOHANG) },
                            -1
                        );
                        assert_eq!(
                            std::io::Error::last_os_error().raw_os_error(),
                            Some(libc::ECHILD)
                        );
                        fs::write("reaped", [])?;
                        drop(mask);
                        panic!("lost cancellation");
                    }
                    let mut pending = None;
                    let result = prepare_with(&plan(), 0, &environment, |names| {
                        facets(
                            Path::new("."),
                            MATHLIB,
                            names,
                            &projection(),
                            &Modules::new(),
                            Names::new(),
                            &mut |args, seconds| {
                                assert_eq!(args[0], "get");
                                assert_eq!(seconds, 120);
                                fs::write("directory", &args[2])?;
                                let started = std::time::Instant::now();
                                let mut pid = 0;
                                let result = batch::guarded_read(3, &mut pending, |mask| {
                                    let mut cmd = child("downloader")?;
                                    mask.restore_in_child(&mut cmd);
                                    let downloader = Managed(cmd.spawn()?);
                                    pid = downloader.0.id() as libc::pid_t;
                                    // SAFETY: only the masked worker thread in the isolated process.
                                    assert_eq!(unsafe { libc::raise(signal) }, 0);
                                    Ok(downloader)
                                });
                                assert!(
                                    started.elapsed() < std::time::Duration::from_secs(3),
                                    "cancel waited until timeout"
                                );
                                assert!(pid > 0 && Path::new(&args[2]).is_dir());
                                // SAFETY: query our own child while the download directory is live.
                                assert_eq!(
                                    unsafe {
                                        libc::waitpid(pid, std::ptr::null_mut(), libc::WNOHANG)
                                    },
                                    -1
                                );
                                assert_eq!(
                                    std::io::Error::last_os_error().raw_os_error(),
                                    Some(libc::ECHILD)
                                );
                                result
                            },
                        )
                        .map(|_| ())
                    });
                    assert!(result.unwrap_err().is::<Cancelled>());
                    assert!(!Path::new(&fs::read_to_string("directory")?).exists());
                    fs::write("reaped", [])?;
                    drop(pending);
                    panic!("lost cancellation");
                }
                _ => {
                    for (mode, signal) in [
                        ("term", libc::SIGTERM),
                        ("int", libc::SIGINT),
                        ("archive-term", libc::SIGTERM),
                        ("archive-int", libc::SIGINT),
                    ] {
                        let dir = tempfile::tempdir()?;
                        let status = child(mode)?.current_dir(dir.path()).status()?;
                        assert_eq!(status.signal(), Some(signal));
                        assert!(dir.path().join("reaped").exists());
                    }
                }
            }
            Ok(())
        }

        #[test]
        fn only_recoverable_cache_failures_continue_to_the_full_checkout() -> Result<()> {
            let plan = plan();
            let root = tempfile::tempdir()?;
            let denied = |_: &str| String::new();
            assert!(!prepare_with(&plan, 0, &denied, |_| panic!())?);
            assert!(!prepare_with(&plan, 1, &environment, |_| panic!())?);
            assert!(
                prepare_with(&plan, 0, &environment, |_| Err(std::io::Error::from(
                    std::io::ErrorKind::Interrupted
                )
                .into()))
                .is_err()
            );
            let catalog = |keys: Value, units: Value| {
                json!({
                    "schema":crate::catalog::SCHEMA,"mathlib":MATHLIB,"source":SOURCE,
                    "keys":keys,"units":units
                })
            };
            let mut absent = catalog(json!({}), json!([]));
            absent.as_object_mut().unwrap().remove("keys");
            for (body, proceed) in [
                (b"[]".to_vec(), false),
                (
                    catalog(json!([]), json!({})).to_string().into_bytes(),
                    false,
                ),
                (
                    catalog(json!({}), Value::Null).to_string().into_bytes(),
                    false,
                ),
                (absent.to_string().into_bytes(), true),
                (b"[".to_vec(), true),
            ] {
                let service = Service::default();
                service.seed_catalog(&identity(MATHLIB, Some(SOURCE)), SOURCE, body);
                let mut calls = 0;
                let result = prepare_with(&plan, 0, &environment, |names| {
                    assert_eq!(names, ["A", "B"]);
                    restore(
                        root.path(),
                        &plan,
                        names,
                        Modules::new(),
                        projection(),
                        root.path(),
                        &mut |args, _| {
                            calls += 1;
                            assert_eq!(args[0], "get-catalog");
                            request::dispatch(&service, args, environment)?;
                            Ok(Outcome::Complete)
                        },
                        &environment,
                    )
                    .map(|_| ())
                });
                assert_eq!(calls, 1);
                assert_eq!(result.is_ok_and(|again| again), proceed);
            }
            Ok(())
        }
    }
}
