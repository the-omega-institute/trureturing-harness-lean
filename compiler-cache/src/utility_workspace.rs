//! Git-backed utility inputs for the report publication planner.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(take => ensures
    take == (managed || (scoped && registration))
))]
fn included(managed: bool, registration: bool, scoped: bool) -> bool {
    managed || (scoped && registration)
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use crate::lean_imports::{imports, resolved};
    use crate::{
        report_selection::runtime::directory,
        utility_inputs::runtime::{read, references},
    };
    use rustix::{
        fs::{self, AtFlags, FileType, Mode, OFlags},
        io::Errno,
    };
    use serde_json::{Value, json};
    use std::{
        collections::{BTreeMap, BTreeSet},
        error::Error,
        ffi::OsString,
        fs::File,
        io::Read,
        process::ExitCode,
    };
    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    pub(crate) type Sources = BTreeMap<String, String>;

    struct Inventory {
        paths: Vec<String>,
        releases: BTreeMap<String, bool>,
    }

    fn inventory(scoped: bool, inspector: bool, extra: &[String]) -> Result<Inventory> {
        let mut patterns = vec!["D5", "Trureturing.lean", ":(glob)Meta/*"];
        if scoped {
            patterns.push("Reg");
        }
        let literal: Vec<_> = extra
            .iter()
            .map(|path| format!(":(literal){path}"))
            .collect();
        patterns.extend(literal.iter().map(String::as_str));
        let mut entries = if inspector {
            crate::git_inventory::inspector_inventory(&patterns)?
        } else {
            crate::git_inventory::inventory(&patterns, false)?
        };
        // Each scoped collection reads the pin after enumerating Git, even when
        // the only paths selected are outside tools/.
        let releases = if inspector {
            crate::inspector_release::files()?
        } else {
            BTreeMap::new()
        };
        for path in releases.keys().filter(|path| {
            extra.iter().any(|p| {
                *path == p
                    || path
                        .strip_prefix(p)
                        .is_some_and(|rest| rest.starts_with('/'))
            })
        }) {
            if entries.insert(path.clone(), None).flatten().is_some() {
                return Err(crate::inspector_release::producer(
                    "candidate contains both tracked tools and a tools release pin",
                ));
            }
        }
        let mut paths: Vec<_> = entries.into_keys().collect();
        if inspector {
            paths.sort_by(|a, b| a.encode_utf16().cmp(b.encode_utf16()));
        }
        Ok(Inventory { paths, releases })
    }

    pub(crate) fn capture(scoped: bool, inspector: bool) -> Result<Sources> {
        let mut input = inventory(scoped, inspector, &[])?;
        let (mut files, mut snapshot) = collect(scoped, inspector, &input)?;
        if inspector && !snapshot.links.is_empty() {
            // SnapshotReader widens once: chained links cannot be admitted.
            let mut missing: Vec<_> = snapshot
                .links
                .iter()
                .filter_map(|(path, target)| crate::inspector_links::referent(path, target))
                .filter(|path| {
                    input
                        .paths
                        .binary_search_by(|p| p.encode_utf16().cmp(path.encode_utf16()))
                        .is_err()
                })
                .collect();
            missing.sort_by(|a, b| a.encode_utf16().cmp(b.encode_utf16()));
            missing.dedup();
            if !missing.is_empty() {
                input = inventory(scoped, true, &missing)?;
                (files, snapshot) = collect(scoped, true, &input)?;
            }
        }
        snapshot.validate()?;
        Ok(files)
    }

    fn collect(
        scoped: bool,
        inspector: bool,
        input: &Inventory,
    ) -> Result<(Sources, crate::inspector_links::Snapshot)> {
        let root = File::open(".")?;
        let mut files = Sources::new();
        let mut seen = BTreeSet::new();
        let mut snapshot = crate::inspector_links::Snapshot::default();
        let mut last = None;
        for path in input.paths.iter().cloned() {
            let pinned = input.releases.get(&path);
            let differs = || {
                crate::inspector_release::producer(format!(
                    "installed file differs from pinned tools release: {path}"
                ))
            };
            let (prefix, base) = path.rsplit_once('/').unwrap_or(("", &path));
            if last
                .as_ref()
                .is_none_or(|(p, _): &(String, Option<File>)| p != prefix)
            {
                last = Some((prefix.to_owned(), directory(&root, prefix)?));
            }
            let Some((_, Some(dir))) = &last else {
                if pinned.is_some() {
                    return Err(differs());
                }
                continue;
            };
            let stat = match fs::statat(dir, base, AtFlags::SYMLINK_NOFOLLOW) {
                Err(Errno::NOENT) if pinned.is_some() => return Err(differs()),
                Err(Errno::NOENT) => continue,
                other => other?,
            };
            if pinned.is_some_and(|exec| {
                FileType::from_raw_mode(stat.st_mode) != FileType::RegularFile
                    || (stat.st_mode & 0o111 != 0) != *exec
            }) {
                return Err(differs());
            }
            let link = inspector && FileType::from_raw_mode(stat.st_mode) == FileType::Symlink;
            if (!link && FileType::from_raw_mode(stat.st_mode) != FileType::RegularFile)
                || !seen.insert(path.to_uppercase())
            {
                return Err(format!("unsafe or duplicate workspace path: {path}").into());
            }
            let managed =
                path == "Trureturing.lean" || path.starts_with("D5/") && path.ends_with(".lean");
            let take = included(
                managed,
                path.starts_with("Reg/") && path.ends_with(".lean"),
                scoped,
            );
            let policy =
                prefix == "Meta" && base.starts_with("FILEMAP.") && base.ends_with(".toml");
            if link {
                let bytes = fs::readlinkat(dir, base, Vec::new())?.into_bytes();
                let target = String::from_utf8(bytes)?;
                snapshot.links.insert(path.clone(), target.clone());
                if take {
                    files.insert(path, target);
                }
                continue;
            }
            if inspector {
                snapshot.regular.insert(path.clone());
            }
            if !take && !policy {
                continue;
            }
            let mut file = File::from(fs::openat(
                dir,
                base,
                OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC,
                Mode::empty(),
            )?);
            if !file.metadata()?.is_file() {
                return Err("invalid workspace source".into());
            }
            let mut text = String::new();
            if let Err(e) = file.read_to_string(&mut text) {
                if inspector && e.kind() == std::io::ErrorKind::InvalidData {
                    return Err(format!("Repository file must be strict UTF-8: {path}.").into());
                }
                return Err(e.into());
            }
            if take {
                files.insert(path, text);
            } else if inspector && policy {
                snapshot.documents.insert(path, text);
            }
        }
        Ok((files, snapshot))
    }

    pub(crate) fn workspace(args: &[OsString]) -> Result<Value> {
        let targets = match args {
            [] => return read(capture(false, false)?),
            [flag, names] if flag == "--targets" => names.to_str().ok_or("invalid targets")?,
            _ => return Err("usage: report-utility-workspace [--targets MODULES]".into()),
        };
        let (files, modules) = selected(targets, false)?;
        let mut result = read(files)?;
        result["modules"] = json!(modules);
        Ok(result)
    }

    pub(crate) fn selected(targets: &str, inspector: bool) -> Result<(Sources, Vec<String>)> {
        let snapshot = if inspector {
            Some(capture(true, true)?)
        } else {
            None
        };
        let normalized;
        let targets = if inspector {
            normalized = targets.replace('/', ".");
            if normalized
                .split_whitespace()
                .any(|name| name.contains('\\') || name.split('.').any(str::is_empty))
            {
                return Err("Invalid repository path. (Parameter 'value')".into());
            }
            normalized.as_str()
        } else {
            targets
        };
        let roots: BTreeSet<_> = targets.split_whitespace().collect();
        if roots.is_empty() {
            if inspector {
                return Err(
                    "scoped Lean report targets must be nonempty (Parameter 'requestedTargets')"
                        .into(),
                );
            }
            return Err("no targets".into());
        }
        let files = match snapshot {
            Some(files) => files,
            None => capture(true, false)?,
        };
        select_sources(files, &roots, inspector)
    }

    fn select_sources(
        mut files: Sources,
        roots: &BTreeSet<&str>,
        inspector: bool,
    ) -> Result<(Sources, Vec<String>)> {
        let mut paths = BTreeMap::new();
        for path in files.keys() {
            let module = path
                .strip_suffix(".lean")
                .ok_or("invalid module path")?
                .replace('/', ".");
            if paths.insert(module.clone(), path).is_some() {
                if inspector {
                    return Err(format!(
                        "An item with the same key has already been added. Key: {module}"
                    )
                    .into());
                }
                return Err("duplicate module".into());
            }
        }
        let mut pending: Vec<_> = roots.iter().map(|&name| name.to_owned()).collect();
        let source = |name: &str| format!("{}.lean", name.replace('.', "/"));
        if inspector {
            pending.sort_by_cached_key(|name| source(name).encode_utf16().collect::<Vec<_>>());
        }
        for name in &pending {
            let expected = source(name);
            if inspector && !files.contains_key(&expected) {
                return Err(format!(
                    "scoped Lean report target does not exist or is not a report module: {expected}"
                )
                .into());
            }
            let path = paths
                .get(name)
                .ok_or_else(|| format!("missing target {name}"))?;
            if **path != expected {
                return Err("invalid target".into());
            }
        }
        let mut seen = BTreeSet::new();
        while let Some(name) = pending.pop() {
            if !seen.insert(name.clone()) {
                continue;
            }
            let path = paths[&name];
            let text = &files[path];
            let root = roots.contains(name.as_str());
            let refs = if inspector {
                // GIDs resolve to literal source paths. Only imports use the module index.
                for stem in crate::utility_inputs::runtime::reference_stems(text, root) {
                    let expected = format!("{stem}.lean");
                    if !files.contains_key(&expected) {
                        return Err(format!(
                            "scoped Lean report utility input source is missing: {expected}"
                        )
                        .into());
                    }
                    pending.push(stem.replace('/', "."));
                }
                BTreeSet::new()
            } else {
                references(text, root)
            };
            let mut dependencies = imports(text)?;
            if !inspector {
                dependencies.sort_unstable();
            }
            for (dep, reference) in dependencies
                .into_iter()
                .map(|s| (s, false))
                .chain(refs.into_iter().map(|s| (s, true)))
            {
                let owned =
                    dep == "Trureturing" || dep.starts_with("D5.") || dep.starts_with("Reg.");
                let present = paths.contains_key(&dep);
                if !resolved(present, owned, reference) {
                    if inspector {
                        return Err(format!("scoped Lean report import closure is missing module {dep} imported by {path}").into());
                    }
                    return Err(format!("missing dependency {dep} of {name}").into());
                }
                if present {
                    pending.push(dep)
                }
            }
        }
        drop(paths);
        files.retain(|path, _| {
            seen.contains(&path.strip_suffix(".lean").unwrap().replace('/', "."))
        });
        let mut modules: Vec<_> = seen.into_iter().collect();
        modules.sort_by(|a, b| a.encode_utf16().cmp(b.encode_utf16()));
        Ok((files, modules))
    }

    pub fn run(args: &[OsString]) -> ExitCode {
        match workspace(args) {
            Ok(v) => {
                println!("{v}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("utility workspace: {e}");
                ExitCode::FAILURE
            }
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        const ROOT: &str = "D5/S0/Foo/Root.lean";

        fn utility(basis: &str) -> String {
            format!(
                "/- GID: D5/S0/Foo/Root\n   generality: G\n   mirror-B: b\n   mirror-E: e\n   anchors: []\n   utility: kind=checker; basis={basis}\n   digest: bound -/\n"
            )
        }

        fn select(files: Sources, inspector: bool) -> Result<(Sources, Vec<String>)> {
            select_sources(files, &BTreeSet::from(["D5.S0.Foo.Root"]), inspector)
        }

        #[test]
        fn literal_gid_and_target_paths_are_distinct_from_import_names() {
            let mut files = Sources::from([
                (ROOT.into(), utility("consumer=D5/S0/Foo/Absent.x")),
                ("D5/S0/Foo.Absent.lean".into(), String::new()),
            ]);
            let missing =
                "scoped Lean report utility input source is missing: D5/S0/Foo/Absent.lean";
            assert_eq!(
                select(files.clone(), true).unwrap_err().to_string(),
                missing
            );
            assert_eq!(select(files.clone(), false).unwrap().1.len(), 2);
            let roots = BTreeSet::from(["D5.S0.Foo.Absent"]);
            assert_eq!(
                select_sources(files.clone(), &roots, true)
                    .unwrap_err()
                    .to_string(),
                "scoped Lean report target does not exist or is not a report module: D5/S0/Foo/Absent.lean"
            );
            files.insert(ROOT.into(), "import D5.S0.Foo.Absent\n".into());
            assert_eq!(
                select(files.clone(), true).unwrap().1,
                ["D5.S0.Foo.Absent", "D5.S0.Foo.Root"]
            );
            files.insert(ROOT.into(), "import D5.S0.Foo.Child\n".into());
            files.insert(
                "D5/S0/Foo/Child.lean".into(),
                utility(
                    "refutes=task:D5-T0001; result=D5/S0/Foo/Child.r; claim=D5/S0/Foo/Absent.x",
                ),
            );
            assert_eq!(select(files, true).unwrap_err().to_string(), missing);
        }

        #[test]
        fn reference_checks_follow_declaration_order_before_imports() {
            for basis in [
                "consumer=D5/S0/Foo/Zulu.z; instance=D5/S0/Foo/Alpha.a",
                "refutes=task:D5-T0001; premises=D5/S0/Foo/Zulu.z,D5/S0/Foo/Alpha.a",
            ] {
                let files = Sources::from([(ROOT.into(), utility(basis) + "import D5.A\n")]);
                assert_eq!(
                    select(files, true).unwrap_err().to_string(),
                    "scoped Lean report utility input source is missing: D5/S0/Foo/Zulu.lean"
                );
            }
        }

        #[test]
        fn imports_report_the_first_missing_name_and_push_each_name_once() {
            let mut files = Sources::from([(
                ROOT.into(),
                "import D5.Z\nimport D5.A\nimport D5.Z\n".into(),
            )]);
            assert_eq!(
                select(files.clone(), true).unwrap_err().to_string(),
                "scoped Lean report import closure is missing module D5.Z imported by D5/S0/Foo/Root.lean"
            );
            assert_eq!(
                select(files.clone(), false).unwrap_err().to_string(),
                "missing dependency D5.A of D5.S0.Foo.Root"
            );
            files.insert("D5/Z.lean".into(), "import D5.MissingZ\n".into());
            files.insert("D5/A.lean".into(), "import D5.MissingA\n".into());
            assert_eq!(
                select(files, true).unwrap_err().to_string(),
                "scoped Lean report import closure is missing module D5.MissingA imported by D5/A.lean"
            );
        }
    }
}
