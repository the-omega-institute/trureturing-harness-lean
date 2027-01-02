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

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (optional || matched)
))]
fn registered(optional: bool, matched: bool) -> bool {
    optional || matched
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use runtime::{collect, Inventory, Scope};

#[cfg(not(verus_keep_ghost))]
mod runtime {
    use super::*;
    use crate::lean_imports::{imports, resolved};
    use crate::report_glob::matches_glob;
    use crate::utility::scope_references;
    use rustix::fs::{openat, Mode, OFlags};
    use serde::Deserialize;
    use std::collections::{BTreeMap, BTreeSet};
    use std::fs::File;
    use std::io::Read;
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    #[derive(Default)]
    pub(crate) struct Inventory {
        pub targets: Vec<String>,
        pub paths: BTreeSet<String>,
        pub manifest: Option<String>,
        pub supplied: BTreeMap<String, String>,
    }

    pub(crate) struct Scope {
        pub targets: Vec<String>,
        pub paths: BTreeSet<String>,
        pub loaded: BTreeMap<String, String>,
    }

    // A derived struct also accepts positional arrays. Require JSON objects
    // and check duplicate keys before projecting the dependency registration.
    struct Object<'a>(BTreeMap<String, &'a serde_json::value::RawValue>);

    impl<'de> Deserialize<'de> for Object<'de> {
        fn deserialize<D: serde::Deserializer<'de>>(d: D) -> std::result::Result<Self, D::Error> {
            struct Fields;
            impl<'de> serde::de::Visitor<'de> for Fields {
                type Value = Object<'de>;

                fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
                    f.write_str("a JSON object")
                }

                fn visit_map<A: serde::de::MapAccess<'de>>(
                    self,
                    mut input: A,
                ) -> std::result::Result<Self::Value, A::Error> {
                    let mut fields = BTreeMap::new();
                    while let Some((key, value)) = input.next_entry()? {
                        if fields.insert(key, value).is_some() {
                            return Err(serde::de::Error::custom("duplicate field"));
                        }
                    }
                    Ok(Object(fields))
                }
            }
            d.deserialize_map(Fields)
        }
    }

    impl<'a> Object<'a> {
        fn field<T: Deserialize<'a>>(&mut self, name: &str) -> Result<T> {
            let raw = self
                .0
                .remove(name)
                .ok_or_else(|| format!("missing field {name}"))?;
            Ok(serde_json::from_str(raw.get())?)
        }

        fn finish(self) -> Result<()> {
            if let Some(name) = self.0.keys().next() {
                return Err(format!("unknown field {name}").into());
            }
            Ok(())
        }
    }

    fn dependencies(request: &Inventory) -> Result<BTreeSet<String>> {
        let mut found = BTreeSet::new();
        let Some(text) = &request.manifest else {
            return Ok(found);
        };
        let manifest: Object = serde_json::from_str(text)?;
        let Some(raw) = manifest.0.get("dependency_sources") else {
            return Ok(found);
        };
        let mut paths: Object = serde_json::from_str(raw.get())?;
        let include: Vec<Object> = paths.field("include")?;
        let exclude: Vec<String> = paths.field("exclude")?;
        paths.finish()?;
        for pattern in &exclude {
            matches_glob(pattern, "")?;
        }
        for mut item in include {
            let pattern: String = item.field("pattern")?;
            let optional: bool = item.field("optional")?;
            item.finish()?;
            matches_glob(&pattern, "")?;
            let mut matched = false;
            'paths: for path in &request.paths {
                if !matches_glob(&pattern, path)? {
                    continue;
                }
                for omitted in &exclude {
                    if matches_glob(omitted, path)? {
                        continue 'paths;
                    }
                }
                if !path.ends_with(".lean") {
                    return Err(format!(
                        "dependency_sources must contain readable Lean source: {path}"
                    )
                    .into());
                }
                matched = true;
                found.insert(path.clone());
            }
            if !registered(optional, matched) {
                return Err(format!(
                    "required dependency_sources registration has no files: {pattern}"
                )
                .into());
            }
        }
        Ok(found)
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

    pub(crate) fn collect(root: &File, request: Inventory) -> Result<Scope> {
        let dependencies = dependencies(&request)
            .map_err(|err| format!("invalid lean-report-inputs.json dependency_sources: {err}"))?;
        let Inventory {
            mut targets,
            paths,
            supplied,
            ..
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
        if supplied
            .keys()
            .any(|path| !path.ends_with(".lean") || !paths.contains(path))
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
        let mut loaded = supplied;
        while let Some(path) = pending.pop() {
            if !visited.insert(path.clone()) {
                continue;
            }
            if report(&path) {
                selected.insert(path.clone());
            }
            let text = match loaded.entry(path.clone()) {
                std::collections::btree_map::Entry::Occupied(e) => e.into_mut(),
                std::collections::btree_map::Entry::Vacant(e) => {
                    e.insert(read(root, &path).map_err(|err| {
                        format!("scoped Lean report source bytes are unavailable: {path}: {err}")
                    })?)
                }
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

    #[cfg(test)]
    mod tests {
        use super::*;
        use std::fs;
        use std::os::unix::fs::symlink;

        #[test]
        fn walk_reads_only_reachable_sources_and_rejects_replaced_paths() {
            let dir = tempfile::tempdir().unwrap();
            let root = File::open(dir.path()).unwrap();
            let (a, b, extra) = ("D5/A.lean", "Reg/B.lean", "D5/Other.lean");
            let interface = "tools/lean-inspector-interface/C.lean";
            for subdir in ["D5", "Reg"] {
                fs::create_dir(dir.path().join(subdir)).unwrap();
            }
            fs::write(
                dir.path().join(a),
                "module\n/- import D5.Other -/\npublic meta import all Reg.B\nimport Mathlib\n",
            )
            .unwrap();
            fs::write(dir.path().join(b), "import C\n").unwrap();
            fs::write(dir.path().join(extra), [255]).unwrap();
            let request = || {
                Inventory {
                targets: vec![a.into(),a.into()],
                paths: [a,b,extra,interface,"tools/lean-inspector-interface/.lake/Bad.lean"].map(String::from).into(),
                supplied: [(interface.into(), "import D5.A\n".into())].into(),
                manifest: Some(r#"{"dependency_sources":{"include":[{"pattern":"tools/lean-inspector-interface/**/*.lean","optional":false},{"pattern":"tools/lean-inspector-interface/C.lean","optional":false},{"pattern":"tools/lean-inspector/**/*.lean","optional":true}],"exclude":["**/.lake/**"]}}"#.into()),
            }
            };
            let good = collect(&root, request()).unwrap();
            assert_eq!(good.targets, [a]);
            assert_eq!(good.paths, [a.into(), b.into()].into());
            assert_eq!(good.loaded.len(), 3);
            assert_eq!(good.loaded[interface], "import D5.A\n");
            for name in [a, b] {
                assert_eq!(
                    good.loaded[name],
                    fs::read_to_string(dir.path().join(name)).unwrap()
                );
            }
            let fails = |input, why: &str| {
                let err = collect(&root, input).err().unwrap().to_string();
                assert!(err.contains(why), "{err}");
            };
            for (targets, error) in [
                (vec![], "targets must be nonempty"),
                (vec![interface.into()], "not a report module"),
                (vec![extra.into()], "source bytes are unavailable"),
            ] {
                fails(
                    Inventory {
                        targets,
                        ..request()
                    },
                    error,
                );
            }
            let mut missing = request();
            missing.paths.remove(b);
            fails(missing, "missing module Reg.B");
            let mut escape = request();
            escape.paths.insert("D5/../escape.lean".into());
            fails(escape, "invalid Lean source path");
            let mut unknown = request();
            unknown
                .supplied
                .insert("D5/Unknown.lean".into(), String::new());
            fails(unknown, "outside the selected");
            fs::remove_file(dir.path().join(b)).unwrap();
            symlink("../D5/A.lean", dir.path().join(b)).unwrap();
            fails(request(), "source bytes are unavailable");
            fs::rename(dir.path().join("Reg"), dir.path().join("old")).unwrap();
            symlink("D5", dir.path().join("Reg")).unwrap();
            fs::write(dir.path().join("D5/B.lean"), "").unwrap();
            fails(request(), "source bytes are unavailable");
        }

        #[test]
        fn registrations_match_the_inventory_before_imports_are_resolved() {
            let dir = tempfile::tempdir().unwrap();
            let root = File::open(dir.path()).unwrap();
            let select = |manifest| {
                collect(
                    &root,
                    Inventory {
                        paths: ["D5/A.lean", "Pkg/B.lean", "Pkg/readme.md"]
                            .map(String::from)
                            .into(),
                        targets: vec!["D5/A.lean".into()],
                        supplied: [
                            ("D5/A.lean".into(), "import Pkg.B\n".into()),
                            ("Pkg/B.lean".into(), "import Reg.Missing\n".into()),
                        ]
                        .into(),
                        manifest,
                    },
                )
            };
            let register = |pattern: &str, exclude: &[&str], optional: bool| {
                Some(serde_json::json!({
                "dependency_sources":{"include":[{"pattern":pattern,"optional":optional}],"exclude":exclude}
            }).to_string())
            };
            for manifest in [
                None,
                Some(r#"{"other":42}"#.into()),
                register("pkg/*.lean", &[], true),
            ] {
                assert!(select(manifest).is_ok());
            }
            for (manifest, expected) in [
                (
                    register("Pkg/*.lean", &[], false),
                    "missing module Reg.Missing",
                ),
                (
                    register("Pkg/*", &[], true),
                    "readable Lean source: Pkg/readme.md",
                ),
                (
                    register("Pkg/B.lean", &["**/B.lean"], false),
                    "registration has no files",
                ),
                (register("Pkg/../*.lean", &[], true), "unsafe"),
                (register("Missing", &["?"], true), "unsafe"),
            ] {
                let error = select(manifest).err().unwrap().to_string();
                assert!(error.contains(expected), "{error}");
            }
            for bad in [
                "null",
                "[]",
                r#"{"dependency_sources":null}"#,
                r#"{"dependency_sources":[[],[]]}"#,
                r#"{"dependency_sources":{"include":[["Pkg/*",true]],"exclude":[]}}"#,
                r#"{"dependency_sources":{"include":[],"exclude":[],"other":true}}"#,
                r#"{"dependency_sources":{"include":[],"include":[],"exclude":[]}}"#,
                r#"{"dependency_sources":{"include":[],"exclude":[]},"dependency_sources":{}}"#,
                r#"{"dependency_sources":{"include":[{"pattern":"Pkg/*"}],"exclude":[]}}"#,
            ] {
                assert!(
                    select(Some(bad.into()))
                        .err()
                        .unwrap()
                        .to_string()
                        .contains("invalid lean-report-inputs.json"),
                    "{bad}"
                );
            }
        }
    }
}
