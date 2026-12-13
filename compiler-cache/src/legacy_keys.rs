//! Historical generation keys use the entire lock set and retain Lake requirements.
use crate::publication_policy::equal_bytes;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (owner@ == registered@ && !duplicate)
))]
fn package(owner: &[u8], registered: &[u8], duplicate: bool) -> bool {
    !duplicate && equal_bytes(owner, registered)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (expected == derived && distinct)
))]
fn complete(expected: usize, derived: usize, distinct: bool) -> bool {
    expected == derived && distinct
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::compiler_keys::runtime::{current_environment, dependency_order, file_sha};
    use crate::source_graph::runtime::{INSPECTOR, REG, graph};
    use crate::staged_compiler::runtime::fingerprint;
    use serde_json::{Value, json};
    use std::{collections::BTreeMap, ffi::OsString, fs, path::Path, process::ExitCode};
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    type Configs = BTreeMap<String, Value>;

    fn packages(interface: &Path) -> Result<(String, Configs)> {
        crate::report_selection::runtime::require_execution()?;
        let (toolchain, partitions, elan) = current_environment()?;
        let platforms = partitions
            .iter()
            .map(|part| {
                part.split_once('/')
                    .map(|(_, host)| host)
                    .ok_or("missing host")
            })
            .collect::<std::result::Result<Vec<_>, _>>()?;
        let execution = fingerprint(&json!({
            "toolchain":toolchain,"tools":["lake","lean"],"platform":platforms.join("+"),
            "environment":{"LEAN_PATH":"","LEAN_SRC_PATH":"","LEAN_SYSROOT":"","LEAN_OPTS":"","ELAN_TOOLCHAIN":elan}
        }))?;
        let mut pins = Configs::new();
        let mut configs = Configs::new();
        for (path, owner) in [
            (Path::new("."), "trureturing"),
            (Path::new("Reg"), "reg"),
            (Path::new(INSPECTOR), "leanInspector"),
            (Path::new(REG), "regInspector"),
            (interface, "leanInspectorInterface"),
        ] {
            let lock = path.join("lake-manifest.json");
            if lock.is_file() {
                pins.insert(
                    path.to_str().ok_or("invalid manifest path")?.to_owned(),
                    serde_json::from_slice(&fs::read(lock)?)?,
                );
            }
            let dsl = path.join("lakefile.lean");
            let config = if dsl.try_exists()? {
                json!({"lakefile.lean":file_sha(&dsl)?})
            } else {
                let data: toml::Value =
                    toml::from_str(&fs::read_to_string(path.join("lakefile.toml"))?)?;
                let value = serde_json::to_value(data)?;
                let name = value["name"].as_str().ok_or("missing package name")?;
                if !package(
                    owner.as_bytes(),
                    name.as_bytes(),
                    configs.contains_key(name),
                ) {
                    return Err(format!("unexpected package registration {name}").into());
                }
                value
            };
            configs.insert(owner.to_owned(), config);
        }
        Ok((
            fingerprint(&json!(["lean-olean-v1", execution, pins]))?,
            configs,
        ))
    }

    pub(crate) fn derive(data: &Value, interface: &Path) -> Result<Value> {
        let graph: BTreeMap<String, Vec<String>> = serde_json::from_value(data["graph"].clone())?;
        let (domain, configs) = packages(interface)?;
        let mut targets: BTreeMap<&str, Value> = BTreeMap::new();
        for name in dependency_order(&graph)? {
            let row = &data["modules"][name];
            let owner = row["package"].as_str().ok_or("missing module owner")?;
            let source = row["source"].as_str().ok_or("missing source")?;
            let config = configs.get(owner).ok_or("unknown module owner")?;
            let (mut settings, _) = crate::module_settings::project(config, name)?;
            if let Some(require) = config.get("require") {
                settings["require"] = require.clone();
            }
            let deps = &graph[name];
            let keys: Vec<_> = deps
                .iter()
                .filter_map(|d| targets.get(d.as_str()).map(|t| (d, &t["key"])))
                .collect();
            if !complete(deps.len(), keys.len(), deps.windows(2).all(|p| p[0] < p[1])) {
                return Err("incomplete or unordered legacy prerequisites".into());
            }
            let key = fingerprint(&json!([
                domain,
                owner,
                source,
                row["build"],
                fingerprint(&settings)?,
                file_sha(Path::new(source))?,
                keys
            ]))?;
            targets.insert(name, json!({"key":key,"deps":deps}));
        }
        Ok(json!({"domain":domain,"targets":targets}))
    }

    pub fn run(args: &[OsString]) -> ExitCode {
        match graph(args).and_then(|(data, interface)| derive(&data, &interface)) {
            Ok(result) => {
                println!("{result}");
                ExitCode::SUCCESS
            }
            Err(error) => {
                eprintln!("legacy checkpoint keys: {error}");
                ExitCode::FAILURE
            }
        }
    }
}
