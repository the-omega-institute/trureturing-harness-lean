//! Derive Golden report scope from the host inventory before reading report rows.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (present && report)
))]
fn target(present: bool, report: bool) -> bool {
    present && report
}

#[cfg_attr(verus_keep_ghost, verus_spec(included => ensures
    included == (report || dependency)
))]
fn source(report: bool, dependency: bool) -> bool {
    report || dependency
}

#[cfg(not(verus_keep_ghost))]
pub use runtime::select;

#[cfg(not(verus_keep_ghost))]
mod runtime {
    use super::*;
    use crate::lean_imports::{imports, resolved};
    use crate::utility::scope_references;
    use rustix::fs::{openat, Mode, OFlags};
    use serde::{Deserialize, Serialize};
    use std::collections::{BTreeMap, BTreeSet};
    use std::fs::File;
    use std::io::{Read, Write};
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Inventory {
        targets: Vec<String>,
        paths: Vec<String>,
        dependencies: BTreeSet<String>,
        supplied: BTreeMap<String, String>,
    }

    #[derive(Serialize)]
    struct Scope {
        targets: Vec<String>,
        paths: BTreeSet<String>,
        loaded: BTreeMap<String, String>,
    }

    fn report(path: &str) -> bool {
        path == "Trureturing.lean"
            || (path.starts_with("D5/") || path.starts_with("Reg/")) && path.ends_with(".lean")
    }

    fn module(path: &str) -> Result<String> {
        if path.contains(['\\', '\0']) || path.split('/').any(|s| matches!(s, "" | "." | "..")) {
            return Err(format!("invalid Lean source path: {path}").into());
        }
        let relative = path
            .strip_prefix("tools/lean-inspector/")
            .or_else(|| path.strip_prefix("tools/lean-inspector-interface/"))
            .unwrap_or(path);
        Ok(relative
            .strip_suffix(".lean")
            .ok_or("expected Lean source")?
            .replace('/', "."))
    }

    // Only open a source after the walk reaches it. Reject replaced ancestors and special files.
    fn read(root: &File, path: &str) -> Result<String> {
        let mut directory = root.try_clone()?;
        let flags = OFlags::RDONLY | OFlags::CLOEXEC | OFlags::NOFOLLOW | OFlags::NONBLOCK;
        let mut parts = path.rsplitn(2, '/');
        let file = parts.next().unwrap();
        if let Some(prefix) = parts.next() {
            for part in prefix.split('/') {
                directory = File::from(openat(
                    &directory,
                    part,
                    flags | OFlags::DIRECTORY,
                    Mode::empty(),
                )?);
            }
        }
        let mut input = File::from(openat(&directory, file, flags, Mode::empty())?);
        if !input.metadata()?.is_file() {
            return Err("expected a regular Lean source".into());
        }
        let mut text = String::new();
        input.read_to_string(&mut text)?;
        Ok(text)
    }

    fn collect(root: &File, request: Inventory) -> Result<Scope> {
        let Inventory {
            mut targets,
            paths,
            dependencies,
            supplied,
        } = request;
        targets.sort_by(|a, b| a.encode_utf16().cmp(b.encode_utf16()));
        targets.dedup();
        if targets.is_empty() {
            return Err("scoped Lean report targets must be nonempty".into());
        }
        let mut modules = BTreeMap::new();
        let mut allowed = BTreeSet::new();
        for path in &paths {
            if !source(report(path), dependencies.contains(path)) {
                continue;
            }
            if modules.insert(module(path)?, path.as_str()).is_some() {
                return Err(format!("duplicate Lean module: {path}").into());
            }
            allowed.insert(path.as_str());
        }
        if dependencies
            .iter()
            .chain(supplied.keys())
            .any(|path| !allowed.contains(path.as_str()))
        {
            return Err("source outside the selected Lean inventory".into());
        }
        for path in &targets {
            if !target(allowed.contains(path.as_str()), report(path)) {
                return Err(format!(
                    "scoped Lean report target does not exist or is not a report module: {path}"
                )
                .into());
            }
        }
        let mut pending = targets.clone();
        let mut visited = BTreeSet::new();
        let mut selected = BTreeSet::new();
        let mut loaded = BTreeMap::new();
        while let Some(path) = pending.pop() {
            if !visited.insert(path.clone()) {
                continue;
            }
            if report(&path) {
                selected.insert(path.clone());
            }
            let text = if let Some(value) = supplied.get(&path) {
                value
            } else {
                let bytes = read(root, &path).map_err(|err| {
                    format!("scoped Lean report source bytes are unavailable: {path}: {err}")
                })?;
                loaded.entry(path.clone()).or_insert(bytes)
            };
            for input in scope_references(text, targets.contains(&path)) {
                if !allowed.contains(input.as_str()) {
                    return Err(format!(
                        "scoped Lean report utility input source is missing: {input}"
                    )
                    .into());
                }
                pending.push(input);
            }
            for name in imports(text)? {
                let owned =
                    name == "Trureturing" || name.starts_with("Reg.") || name.starts_with("D5.");
                let dependency = modules.get(&name);
                if !resolved(dependency.is_some(), owned, false) {
                    return Err(format!("scoped Lean report import closure is missing module {name} imported by {path}").into());
                }
                if let Some(&dep) = dependency {
                    pending.push(dep.to_owned());
                }
            }
        }
        Ok(Scope {
            targets,
            paths: selected,
            loaded,
        })
    }

    pub fn select(input: impl Read, output: impl Write) -> Result<()> {
        let snapshot = collect(&File::open(".")?, serde_json::from_reader(input)?)?;
        serde_json::to_writer(output, &snapshot)?;
        Ok(())
    }
}
