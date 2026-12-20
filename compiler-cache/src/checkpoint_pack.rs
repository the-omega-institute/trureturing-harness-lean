//! Build the v1 continuation inventory. Only the final index advertises payloads.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(include => ensures
    include == (registered && !setup && !retired)
))]
fn selected(registered: bool, setup: bool, retired: bool) -> bool {
    registered && !setup && !retired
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
        fs::{self, File},
        os::unix::fs::{DirBuilderExt, PermissionsExt},
        path::{Path, PathBuf},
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

    // Python's original small record uses insertion order and a space after
    // separators. Preserve it for cross-version replay and byte comparisons.
    fn encode(value: &Value, order: &[&str]) -> Result<String> {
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
                    _ => &[],
                };
                parts.push(format!(
                    "{}: {}",
                    wire_json(&json!(key))?,
                    encode(row, nested)?
                ));
            }
            Ok(format!("{{{}}}", parts.join(", ")))
        } else if let Some(array) = value.as_array() {
            Ok(format!(
                "[{}]",
                array
                    .iter()
                    .map(|v| encode(v, &[]))
                    .collect::<Result<Vec<_>>>()?
                    .join(", ")
            ))
        } else {
            wire_json(value)
        }
    }

    pub(crate) fn pack(
        root: &Path,
        artifact: &Path,
        anchor: &str,
        binding: &Value,
        owner: &Value,
        prior: &Value,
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
            let sha = archive::pack(root, &payload, paths)?;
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
        let record = json!({"binding":binding,"owner":owner,"state":"resume","layout":layout.iter().cloned().collect::<BTreeMap<_,_>>(),
            "sources":sources,"entries":entries,"fingerprints":fingerprints,"required":{}});
        validate(&record, binding)?;
        if !crate::checkpoint::commit(
            true,
            record["owner"] == *owner,
            groups.len(),
            entries.as_object().unwrap().len(),
            false,
        ) {
            return Err("cold Release checkpoint contains no verified shard material".into());
        }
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
        )? + "\n";
        if wire.len() > 32 * 1024 * 1024 {
            return Err("Actions shard index too large".into());
        }
        let index = stage.0.join("index.json");
        fs::write(&index, wire)?;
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
        fs::rename(index, artifact.join("index.json"))?;
        println!(
            r#"LEAN_ACTIONS_CACHE {{"bytes": {written}, "complete": false, "entries": {}, "layer": "shards", "packed": {}, "status": "snapshot"}}"#,
            groups.len(),
            verified.len()
        );
        Ok(verified.len())
    }
}
