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

    fn inventory(scoped: bool, inspector: bool) -> Result<impl Iterator<Item = String>> {
        let mut patterns = vec!["D5", "Trureturing.lean", ":(glob)Meta/*"];
        if scoped {
            patterns.push("Reg");
        }
        let entries = if inspector {
            crate::git_inventory::inspector_inventory(&patterns)?
        } else {
            crate::git_inventory::inventory(&patterns, false)?
        };
        Ok(entries.into_keys())
    }

    pub(crate) fn capture(scoped: bool, inspector: bool) -> Result<Sources> {
        let root = File::open(".")?;
        let mut files = Sources::new();
        let mut seen = BTreeSet::new();
        let mut snapshot = crate::inspector_links::Snapshot::default();
        let mut last = None;
        for path in inventory(scoped, inspector)? {
            let (prefix, base) = path.rsplit_once('/').unwrap_or(("", &path));
            if last
                .as_ref()
                .is_none_or(|(p, _): &(String, Option<File>)| p != prefix)
            {
                last = Some((prefix.to_owned(), directory(&root, prefix)?));
            }
            let Some((_, Some(dir))) = &last else {
                continue;
            };
            let stat = match fs::statat(dir, base, AtFlags::SYMLINK_NOFOLLOW) {
                Err(Errno::NOENT) => continue,
                other => other?,
            };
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
        snapshot.validate()?;
        Ok(files)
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
        let mut files = match snapshot {
            Some(files) => files,
            None => capture(true, false)?,
        };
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
        let mut pending = Vec::new();
        for &name in &roots {
            let path = paths
                .get(name)
                .ok_or_else(|| if inspector {
                    format!("scoped Lean report target does not exist or is not a report module: {}.lean", name.replace('.', "/"))
                } else {
                    format!("missing target {name}")
                })?;
            if **path != format!("{}.lean", name.replace('.', "/")) {
                return Err("invalid target".into());
            }
            pending.push(name.to_owned());
        }
        let mut seen = BTreeSet::new();
        while let Some(name) = pending.pop() {
            if !seen.insert(name.clone()) {
                continue;
            }
            let path = paths[&name];
            let text = &files[path];
            let refs = references(text, roots.contains(name.as_str()));
            if inspector {
                for dep in &refs {
                    if !paths.contains_key(dep) {
                        return Err(format!(
                            "scoped Lean report utility input source is missing: {}.lean",
                            dep.replace('.', "/")
                        )
                        .into());
                    }
                    pending.push(dep.clone());
                }
            }
            for (dep, reference) in imports(text)?
                .into_iter()
                .collect::<BTreeSet<_>>()
                .into_iter()
                .map(|s| (s, false))
                .chain(refs.into_iter().filter(|_| !inspector).map(|s| (s, true)))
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
}
