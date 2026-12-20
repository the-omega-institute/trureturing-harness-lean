//! Build the v1 continuation inventory. Only the final index advertises payloads.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(include => ensures
    include == (registered && !setup && !retired)
))]
fn selected(registered: bool, setup: bool, retired: bool) -> bool {
    registered && !setup && !retired
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (same_source && same_owner)
))]
fn current(same_source: bool, same_owner: bool) -> bool {
    same_source && same_owner
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use crate::{
        checkpoint_archive::runtime::{self as archive, Registration},
        checkpoint_index::runtime::validate,
        checkpoint_layout::runtime::layout,
        module_promotion::runtime::Scratch,
        source_graph::runtime::{checkpoint_graph, digest},
        staged_compiler::runtime::{fingerprint, wire_json},
    };
    use serde_json::{Value, json};
    use std::{
        collections::{BTreeMap, BTreeSet},
        env,
        fs::{self, File},
        os::unix::fs::{DirBuilderExt, PermissionsExt},
        path::{Path, PathBuf},
        process::Command,
    };
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    fn inventory(build: &Path, rules: &Registration) -> Result<Vec<String>> {
        let mut out = Vec::new();
        let mut pending = vec![PathBuf::new()];
        while let Some(parent) = pending.pop() {
            for item in fs::read_dir(build.join(&parent))? {
                let item = item?;
                let kind = item.file_type()?;
                let path = parent.join(item.file_name());
                if kind.is_dir() {
                    pending.push(path);
                    continue;
                }
                if !kind.is_file() {
                    return Err(format!("unsupported Lake artifact: {}", path.display()).into());
                }
                let name = item.file_name();
                let name = name.to_str().ok_or("invalid Lake artifact name")?;
                let retired = match parent.to_str() {
                    Some("stratalint") => name.starts_with("raw-lean-report.json"),
                    Some("lean-inspector") => {
                        name.starts_with("report.zip") || name == "inputs.json"
                    }
                    _ => false,
                };
                if super::selected(
                    rules.tracked(&path)?,
                    name.ends_with(".setup.json"),
                    retired,
                ) {
                    out.push(
                        path.to_str()
                            .ok_or("invalid Lake artifact path")?
                            .to_owned(),
                    );
                }
            }
        }
        out.sort();
        Ok(out)
    }

    struct Owners<'a> {
        stems: BTreeMap<PathBuf, &'a str>,
        names: BTreeMap<&'a str, &'a str>,
    }
    impl<'a> Owners<'a> {
        fn group(&self, path: &Path) -> Option<&'a str> {
            let parent = path.parent()?;
            let file = path.file_name()?.to_str()?;
            if matches!(
                parent.to_str(),
                Some(
                    "lean-inspector/modules"
                        | "lean-inspector/inputs"
                        | "lean-inspector/judge-inputs"
                )
            ) {
                let module = file.split(".zip").next()?;
                return self
                    .names
                    .get(module)
                    .or_else(|| self.names.get(file.strip_suffix(".json")?))
                    .copied();
            }
            let (stem, suffix) = file.split_once('.')?;
            let suffix = suffix.strip_suffix(".hash").unwrap_or(suffix);
            let lib = matches!(
                suffix,
                "olean" | "olean.server" | "olean.private" | "ilean" | "ir" | "ir.sig" | "trace"
            );
            let ir = matches!(suffix, "c" | "bc")
                || suffix.starts_with("c.o")
                || suffix.starts_with("bc.o")
                || suffix.starts_with('o');
            if !lib && !ir {
                return None;
            }
            let key = parent.join(stem);
            let module = self.stems.get(&key)?;
            if (lib && parent_owns(parent, "lib/lean", module))
                || (ir && parent_owns(parent, "ir", module))
            {
                self.names.get(module).copied()
            } else {
                None
            }
        }
    }
    fn parent_owns(parent: &Path, dir: &str, module: &str) -> bool {
        let mut components = module.split('.');
        components.next_back();
        parent.ends_with(components.fold(PathBuf::from(dir), |p, c| p.join(c)))
    }

    // tracked_sources follows workspace_modules, ordered by POSIX source path.
    fn source_order(modules: &BTreeMap<String, Value>) -> Result<Vec<&str>> {
        let mut paths = Vec::with_capacity(modules.len());
        for (name, row) in modules {
            let path = row["source"].as_str().ok_or("missing checkpoint source")?;
            paths.push((path, name.as_str()));
        }
        paths.sort_unstable();
        Ok(paths.into_iter().map(|(_, name)| name).collect())
    }

    // The small record preserves insertion order. Only entries and fingerprints
    // follow the sorted group keys rather than the order of the layout.
    fn encode(value: &Value, order: &[&str], layout: &[&str], sources: &[&str]) -> Result<String> {
        if let Some(rows) = value.as_object() {
            let keys: Vec<_> = if order.is_empty() {
                rows.keys().map(String::as_str).collect()
            } else {
                order.to_vec()
            };
            if keys.len() != rows.len() {
                return Err("unexpected checkpoint fields".into());
            }
            let mut parts = Vec::new();
            for key in keys {
                let row = rows.get(key).ok_or("missing checkpoint field")?;
                let nested: &[&str] = match key {
                    "binding" => &[
                        "schema",
                        "mathlib",
                        "os",
                        "arch",
                        "config",
                        "execution",
                        "producer_resume",
                        "source_commit",
                        "verification",
                    ],
                    "owner" => &["commit", "ref", "run", "attempt"],
                    "verification" => &["scenario", "run"],
                    "layout" => layout,
                    "sources" => sources,
                    _ => &[],
                };
                parts.push(format!(
                    "{}: {}",
                    wire_json(&json!(key))?,
                    encode(row, nested, &[], &[])?
                ));
            }
            Ok(format!("{{{}}}", parts.join(", ")))
        } else if let Some(array) = value.as_array() {
            Ok(format!(
                "[{}]",
                array
                    .iter()
                    .map(|v| encode(v, &[], &[], &[]))
                    .collect::<Result<Vec<_>>>()?
                    .join(", ")
            ))
        } else {
            wire_json(value)
        }
    }

    fn matches_owner(record: &Value, observed: &Value) -> bool {
        super::current(
            record["binding"]["source_commit"] == observed["commit"],
            record["owner"] == *observed,
        )
    }

    fn current_owner(root: &Path) -> Result<Value> {
        let head = Command::new("git")
            .current_dir(root)
            .args(["rev-parse", "--verify", "HEAD"])
            .output()?;
        if !head.status.success() {
            return Err("cannot read checkpoint HEAD".into());
        }
        Ok(json!({
            "commit": std::str::from_utf8(&head.stdout)?.trim(),
            "ref": env::var("GITHUB_REF")?,
            "run": env::var("GITHUB_RUN_ID")?,
            "attempt": env::var("GITHUB_RUN_ATTEMPT")?,
        }))
    }

    pub(crate) fn pack(
        root: &Path,
        artifact: &Path,
        anchor: &str,
        binding: &Value,
        owner: &Value,
        prior: &Value,
        authorized: bool,
    ) -> Result<usize> {
        let build = root.join(".lake/build");
        if !build.symlink_metadata()?.is_dir() {
            return Err("private Lake build directory is unavailable".into());
        }
        let (modules, graph) = checkpoint_graph()?;
        let layout = layout(anchor, &modules, &graph, prior)?;
        let mut owners = Owners {
            stems: BTreeMap::new(),
            names: BTreeMap::new(),
        };
        let mut sources = json!({});
        for (key, group) in &layout {
            for name in group.iter().flatten() {
                let row = &modules[name];
                let source = row["source"].as_str().ok_or("missing checkpoint source")?;
                sources[name] = json!(digest(File::open(root.join(source))?)?);
                owners.names.insert(name, key);
                let dir = Path::new(row["build"].as_str().ok_or("missing checkpoint build")?);
                let dir = dir.strip_prefix(".").unwrap_or(dir);
                for sub in ["lib/lean", "ir"] {
                    owners
                        .stems
                        .insert(dir.join(sub).join(name.replace('.', "/")), name);
                }
            }
        }
        let rules = Registration::load(root)?;
        let mut groups = BTreeMap::<String, Vec<String>>::new();
        for path in inventory(&build, &rules)? {
            let key = owners.group(Path::new(&path)).unwrap_or("extras");
            groups.entry(key.to_owned()).or_default().push(path);
        }
        fs::create_dir_all(artifact)?;
        if !artifact.symlink_metadata()?.is_dir() {
            return Err("checkpoint directory must be private".into());
        }
        let stage = Scratch::named(artifact, &format!(".pack-{}", uuid::Uuid::new_v4()))?;
        let payload = stage.0.join("payload");
        let mut entries = json!({});
        let mut fingerprints = json!({});
        let mut verified = BTreeSet::new();
        let mut written = 0;
        for (key, paths) in &groups {
            let mut materials = Vec::new();
            for path in paths {
                let file = File::open(build.join(path))?;
                let mode = file.metadata()?.permissions().mode() & 0o777;
                materials.push(json!([path, mode, digest(file)?]));
            }
            fingerprints[key] = json!(fingerprint(&Value::Array(materials))?);
            let sha = archive::pack(root, &payload, paths, &rules)?;
            let file = File::open(payload.join(format!("{sha}.tar.gz")))?;
            let size = file.metadata()?.len();
            if digest(file)? != sha {
                return Err("invalid checkpoint payload digest".into());
            }
            if verified.insert(sha.clone()) {
                written += size;
            }
            entries[key] = json!(sha);
        }
        let record = json!({
            "binding": binding, "owner": owner, "state": "resume",
            "layout": layout.iter().map(|(key, group)| (key, group)).collect::<BTreeMap<_,_>>(),
            "sources": sources, "entries": entries, "fingerprints": fingerprints, "required": {}
        });
        validate(&record, binding)?;
        let wire = encode(
            &record,
            &[
                "binding",
                "owner",
                "state",
                "layout",
                "sources",
                "entries",
                "fingerprints",
                "required",
            ],
            &layout
                .iter()
                .map(|(key, _)| key.as_str())
                .collect::<Vec<_>>(),
            &source_order(&modules)?,
        )? + "\n";
        if wire.len() > 32 * 1024 * 1024 {
            return Err("Actions shard index too large".into());
        }
        let index = stage.0.join("index.json");
        fs::write(&index, wire)?;
        // The caller already admitted the protected event. Re-observe the
        // checkout and invocation after packing, then again at index publication.
        let owner_matches = matches_owner(&record, &current_owner(root)?);
        if !crate::checkpoint::commit(
            authorized,
            owner_matches,
            groups.len(),
            entries.as_object().unwrap().len(),
            false,
        ) {
            return Err(if owner_matches {
                "cold Release checkpoint contains no verified shard material"
            } else {
                "checkpoint owner or HEAD changed while packing"
            }
            .into());
        }
        let dest = artifact.join("payload");
        if !dest.try_exists()? {
            fs::DirBuilder::new().mode(0o700).create(&dest)?;
        }
        if !dest.symlink_metadata()?.is_dir() {
            return Err("invalid checkpoint payload directory".into());
        }
        for sha in &verified {
            let name = format!("{sha}.tar.gz");
            fs::rename(payload.join(&name), dest.join(&name))?;
        }
        if !matches_owner(&record, &current_owner(root)?) {
            return Err("checkpoint owner or HEAD changed while packing".into());
        }
        fs::rename(index, artifact.join("index.json"))?;
        println!(
            r#"LEAN_ACTIONS_CACHE {{"bytes": {written}, "complete": false, "entries": {}, "layer": "shards", "packed": {}, "status": "snapshot"}}"#,
            groups.len(),
            verified.len()
        );
        Ok(verified.len())
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn refuses_head_or_run_drift_before_publication() {
            let owner =
                json!({"commit":"a".repeat(40),"ref":"refs/heads/dev","run":"17","attempt":"1"});
            let mut record = json!({"owner":owner,"binding":{"source_commit":owner["commit"]}});
            assert!(matches_owner(&record, &owner));
            for field in ["commit", "ref", "run", "attempt"] {
                let mut observed = owner.clone();
                observed[field] = json!("changed");
                assert!(!matches_owner(&record, &observed));
            }
            record["binding"]["source_commit"] = json!("b".repeat(40));
            assert!(!matches_owner(&record, &owner));
        }

        #[test]
        fn index_orders_layout_sources_and_entries_independently() -> Result<()> {
            let modules = BTreeMap::from([
                ("A".to_owned(), json!({"source":"src/A.lean"})),
                ("D5.B".to_owned(), json!({"source":"D5/B.lean"})),
            ]);
            let record = json!({
                "layout":{"z":[["A"]],"a":[["D5.B"]]},
                "sources":{"A":"1","D5.B":"2"},
                "entries":{"z":"3","a":"4"},
                "fingerprints":{"z":"5","a":"6"},
            });
            let order = source_order(&modules)?;
            let wire = encode(
                &record,
                &["layout", "sources", "entries", "fingerprints"],
                &["z", "a"],
                &order,
            )?;
            assert_eq!(
                wire,
                concat!(
                    r#"{"layout": {"z": [["A"]], "a": [["D5.B"]]}, "#,
                    r#""sources": {"D5.B": "2", "A": "1"}, "#,
                    r#""entries": {"a": "4", "z": "3"}, "#,
                    r#""fingerprints": {"a": "6", "z": "5"}}"#
                )
            );
            Ok(())
        }
    }
}
