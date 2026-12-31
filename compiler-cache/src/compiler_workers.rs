//! Freeze worker module metadata and check its inputs before materializing it.
use crate::publication_policy::{equal_bytes, lowercase_hex};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost,verus_spec(bind => ensures
    bind == (pinned && (producer || interface))
))]
fn bind_source(pinned: bool, producer: bool, interface: bool) -> bool {
    pinned && (producer || interface)
}

#[cfg_attr(verus_keep_ghost,verus_spec(accept => ensures
    accept ==> expected@==actual@ && expected@.len()==64
))]
fn file_matches(expected: &[u8], actual: &[u8]) -> bool {
    lowercase_hex(expected, 64) && equal_bytes(expected, actual)
}

#[cfg_attr(verus_keep_ghost,verus_spec(accept => ensures
    accept == (toolchain@ == local@ && elan@==active@ && same_partitions)
))]
fn environment_matches(
    toolchain: &[u8],
    local: &[u8],
    elan: &[u8],
    active: &[u8],
    same_partitions: bool,
) -> bool {
    same_partitions && equal_bytes(toolchain, local) && equal_bytes(elan, active)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::compiler_install::runtime::Module;
    use crate::compiler_keys::runtime::current_environment;
    use crate::source_graph::runtime::{INSPECTOR, REG, digest, installed, interface_config};
    use serde::Deserialize;
    use serde_json::{Value, json};
    use std::{
        collections::{BTreeMap, BTreeSet},
        env, fs,
        path::{Path, PathBuf},
    };
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    impl Module {
        fn tuple(&self) -> Value {
            json!([
                self.package,
                self.source,
                self.build,
                self.extra_builds,
                self.conditional_backends,
                self.shared_builds,
                self.plugin_input
            ])
        }
    }

    fn file(root: &Path, path: &Path) -> Result<String> {
        installed(root, path)?;
        digest(fs::File::open(root.join(path))?)
    }

    pub(crate) fn capture(mut request: Value) -> Result<Value> {
        let environment = current_environment()?;
        let root = env::current_dir()?.canonicalize()?;
        let plan = &request["plan"];
        if plan["kind"] != "compiler" || !request["schedule"]["units"].is_object() {
            return Err("invalid compiler worker schedule".into());
        }
        let (inputs, modules) = snapshot(&plan["targets"], &request["modules"], environment, root)?;
        let mut schedule = request["schedule"].take();
        let rows = modules
            .into_iter()
            .map(|(name, module)| (name, module.tuple()))
            .collect();
        schedule["modules"] = Value::Object(rows);
        schedule["environment"] = json!(inputs.environment);
        schedule["files"] = json!(inputs.files);
        Ok(schedule)
    }

    fn snapshot(
        targets: &Value,
        available: &Value,
        environment: crate::Environment,
        root: PathBuf,
    ) -> Result<(Inputs, BTreeMap<String, Module>)> {
        let pin = Path::new("Meta/tools-release.json");
        let pinned = pin.is_file();
        let mut modules = BTreeMap::new();
        let mut paths = BTreeSet::new();
        for name in targets
            .as_object()
            .ok_or("missing compiler targets")?
            .keys()
        {
            let module = Module::deserialize(&available[name])?;
            module.check()?;
            if bind_source(
                pinned,
                module.source.starts_with(INSPECTOR),
                module.package == "leanInspectorInterface",
            ) {
                paths.insert(module.source.clone());
            }
            modules.insert(name.clone(), module);
        }
        let mut files = BTreeMap::new();
        if pinned {
            installed(&root, pin)?;
            let data = fs::read(pin)?;
            let release: Value = serde_json::from_slice(&data)?;
            let sha = release["sha256"]
                .as_str()
                .ok_or("missing tools release digest")?;
            if !lowercase_hex(sha.as_bytes(), 64) {
                return Err("invalid tools release digest".into());
            }
            let archive = Path::new("build/tools-releases").join(format!("{sha}.tar.gz"));
            let actual = file(&root, &archive)?;
            if !file_matches(sha.as_bytes(), actual.as_bytes()) {
                return Err("tools release differs from pin".into());
            }
            files.insert(archive, actual);
            files.insert(pin.to_owned(), digest(data.as_slice())?);
            for dir in [
                PathBuf::from(INSPECTOR),
                interface_config(&root)?,
                PathBuf::from(REG),
            ] {
                for name in ["lakefile.toml", "lakefile.lean", "lake-manifest.json"] {
                    let path = dir.join(name);
                    if path.is_file() {
                        paths.insert(path);
                    }
                }
            }
            for path in paths {
                let sha = file(&root, &path)?;
                files.insert(path, sha);
            }
        }
        Ok((Inputs { environment, files }, modules))
    }

    struct Inputs {
        environment: crate::Environment,
        files: BTreeMap<PathBuf, String>,
    }

    impl Inputs {
        fn check(&self) -> Result<()> {
            let expected = &self.environment;
            let local = current_environment()?;
            if !environment_matches(
                expected.0.as_bytes(),
                local.0.as_bytes(),
                expected.2.as_bytes(),
                local.2.as_bytes(),
                expected.1 == local.1,
            ) {
                return Err("compiler environment differs from plan".into());
            }
            let root = env::current_dir()?.canonicalize()?;
            for (path, expected) in &self.files {
                if !file_matches(expected.as_bytes(), file(&root, path)?.as_bytes()) {
                    return Err(
                        format!("compiler input differs from plan: {}", path.display()).into(),
                    );
                }
            }
            Ok(())
        }
    }

    // Only the immutable module tuples are reusable. Keep the inputs that
    // authorize them together with the layout, even as archive owners change.
    pub(crate) struct Layout {
        inputs: Inputs,
        modules: Value,
        pub(crate) coherent: bool,
    }

    impl Layout {
        pub(crate) fn planned(dag: &Value) -> Result<Self> {
            let inputs = Inputs {
                environment: crate::Environment::deserialize(&dag["environment"])?,
                files: BTreeMap::deserialize(&dag["files"])?,
            };
            let rows: BTreeMap<String, Value> = serde_json::from_value(dag["modules"].clone())?;
            inputs.check()?;
            let mut modules = serde_json::Map::new();
            for (name, row) in rows {
                if !row.is_array() {
                    return Err("expected compiler module tuple".into());
                }
                let module: Module = serde_json::from_value(row)?;
                module.check()?;
                modules.insert(name, json!(module));
            }
            Ok(Self {
                inputs,
                modules: Value::Object(modules),
                coherent: dag["coherent"] == true,
            })
        }

        pub(crate) fn published(targets: &Value, available: &Value) -> Result<Self> {
            let (inputs, modules) = snapshot(
                targets,
                available,
                current_environment()?,
                env::current_dir()?.canonicalize()?,
            )?;
            Ok(Self {
                inputs,
                modules: json!(modules),
                coherent: true,
            })
        }

        pub(crate) fn modules(&self) -> &Value {
            &self.modules
        }

        pub(crate) fn recheck(&self) -> Result<()> {
            self.inputs.check()
        }
    }
}
