//! Module keys for compiler and report publication.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(full => ensures
    full == (custom || unknown_family)
))]
fn requires_complete(custom: bool, unknown_family: bool) -> bool {
    custom || unknown_family
}

#[cfg_attr(verus_keep_ghost, verus_spec(next => ensures
    previous == 0 ==> next.is_none(),
    previous > 0 ==> next.is_some() && next.unwrap() + 1 == previous
))]
fn satisfy(previous: usize) -> Option<usize> {
    if previous == 0 {
        None
    } else {
        Some(previous - 1)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(done => ensures
    done == (expected == derived)
))]
fn closed(expected: usize, derived: usize) -> bool {
    expected == derived
}

#[cfg_attr(verus_keep_ghost, verus_spec(required => ensures
    required == (catalog || registration || inherited)
))]
fn may_register(catalog: bool, registration: bool, inherited: bool) -> bool {
    catalog || registration || inherited
}

#[cfg_attr(verus_keep_ghost, verus_spec(required => ensures
    required == (registers && !already_bound)
))]
fn needs_registry(registers: bool, already_bound: bool) -> bool {
    registers && !already_bound
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use crate::module_settings::{project, rows};
    use crate::staged_compiler::runtime::fingerprint;
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::{
        collections::{BTreeMap, BTreeSet},
        env,
        error::Error,
        ffi::OsString,
        fs,
        path::Path,
        process::ExitCode,
    };
    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    const OMEGA: &str = "the-omega-institute/omegamath";

    struct Package {
        config: Value,
        plain: String,
        mathlib: String,
        complete: String,
    }

    fn upstream(url: &str) -> bool {
        url.strip_suffix(".git").unwrap_or(url)
            == "https://github.com/the-omega-institute/omegamath"
    }

    fn certified(packages: &[Value], requirements: &[Value]) -> Result<bool> {
        let Some(omega) = packages.iter().find(|p| p["name"] == "omegamath") else {
            return Ok(false);
        };
        let file = Path::new("Meta/omegamath-release.json");
        if omega["type"] != "git"
            || !omega["url"].as_str().is_some_and(upstream)
            || !matches!(&omega["subDir"], Value::Null) && omega["subDir"] != ""
            || !omega["rev"].as_str().is_some_and(|s| !s.is_empty())
            || !file.is_file()
            || !Path::new("src/D5Checks/host_lake.py").is_file()
        {
            return Ok(false);
        }
        let receipt: Value = serde_json::from_slice(&fs::read(file)?)?;
        Ok(receipt["repository"] == OMEGA
            && receipt["source"] == omega["rev"]
            && requirements
                .iter()
                .filter(|r| r["name"] == "omegamath")
                .all(|r| {
                    r.as_object().is_some_and(|obj| {
                        obj.keys()
                            .all(|k| matches!(k.as_str(), "name" | "git" | "rev" | "scope"))
                    }) && r
                        .get("git")
                        .is_none_or(|g| g.as_str().is_some_and(upstream))
                }))
    }

    fn file_sha(path: &Path) -> Result<String> {
        Ok(format!("{:x}", Sha256::digest(fs::read(path)?)))
    }

    impl Package {
        fn load(package: &str, interface: &Path) -> Result<Self> {
            let dir = Path::new(match package {
                "trureturing" => ".",
                "reg" => "Reg",
                "leanInspectorInterface" => {
                    interface.to_str().ok_or("invalid interface directory")?
                }
                "leanInspector" => "tools/lean-inspector",
                "regInspector" => "tools/lean-inspector-reg",
                _ => return Err(format!("unknown compiler package: {package}").into()),
            });
            let dsl = dir.join("lakefile.lean");
            let config = if dsl.is_file() {
                json!({"lakefile.lean":file_sha(&dsl)?})
            } else {
                let input: toml::Value =
                    toml::from_str(&fs::read_to_string(dir.join("lakefile.toml"))?)?;
                serde_json::to_value(input)?
            };
            let file = dir.join("lake-manifest.json");
            let mut lock: Value = if file.is_file() {
                serde_json::from_slice(&fs::read(file)?)?
            } else {
                json!({})
            };
            let mut packages = rows(&lock, "packages")?.to_vec();
            lock.as_object_mut()
                .ok_or("invalid manifest")?
                .remove("packages");
            let requirements = rows(&config, "require")?;
            if packages
                .iter()
                .chain(requirements)
                .any(|p| !p["name"].is_string())
            {
                return Err("missing package name".into());
            }
            packages.sort_by(|a, b| a["name"].as_str().cmp(&b["name"].as_str()));
            if packages.windows(2).any(|p| p[0]["name"] == p[1]["name"]) {
                return Err("duplicate package in manifest".into());
            }
            let plain = fingerprint(&json!([
                lock,
                packages
                    .iter()
                    .filter(|p| p["type"] == "path")
                    .collect::<Vec<_>>(),
                requirements
                    .iter()
                    .filter(|p| p["path"].as_str().is_some_and(|s| !s.is_empty()))
                    .collect::<Vec<_>>()
            ]))?;
            let complete = fingerprint(&json!([lock, packages, requirements]))?;
            let mathlib = if certified(&packages, requirements)? {
                fingerprint(&json!([
                    lock,
                    packages
                        .iter()
                        .filter(|p| p["name"] != "omegamath")
                        .collect::<Vec<_>>(),
                    requirements
                        .iter()
                        .filter(|p| p["name"] != "omegamath")
                        .collect::<Vec<_>>()
                ]))?
            } else {
                complete.clone()
            };
            Ok(Self {
                config,
                plain,
                complete,
                mathlib,
            })
        }

        fn pin(&self, custom: bool, external: &[String]) -> &str {
            let mut mathlib = false;
            let mut unknown = false;
            for name in external {
                match name.split('.').next().unwrap_or_default() {
                    "Init" | "Lean" | "Std" | "Lake" => {}
                    "Mathlib" | "Archive" | "Counterexamples" | "Batteries" | "Qq" | "Aesop"
                    | "ProofWidgets" | "ImportGraph" | "LeanSearchClient" | "Plausible" | "Cli" => {
                        mathlib = true
                    }
                    _ => unknown = true,
                }
            }
            if requires_complete(custom, unknown) {
                &self.complete
            } else if mathlib {
                &self.mathlib
            } else {
                &self.plain
            }
        }
    }

    fn dependency_order(graph: &BTreeMap<String, Vec<String>>) -> Result<Vec<&str>> {
        let mut pending = BTreeMap::new();
        let mut reverse: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
        let mut ready = BTreeSet::new();
        for (name, deps) in graph {
            pending.insert(name.as_str(), deps.len());
            if deps.is_empty() {
                ready.insert(name.as_str());
            }
            for dep in deps {
                if !graph.contains_key(dep) {
                    return Err(format!("missing dependency: {dep}").into());
                }
                reverse.entry(dep).or_default().push(name);
            }
        }
        let mut order = Vec::with_capacity(graph.len());
        while let Some(name) = ready.pop_first() {
            order.push(name);
            for dependent in reverse.get(name).into_iter().flatten() {
                let count = pending.get_mut(dependent).ok_or("missing node")?;
                *count = satisfy(*count).ok_or("duplicate dependency")?;
                if *count == 0 {
                    ready.insert(*dependent);
                }
            }
        }
        if !closed(graph.len(), order.len()) {
            return Err("cycle in compiler dependencies".into());
        }
        Ok(order)
    }

    fn project_reports(input: Value) -> Result<Value> {
        const REGISTRY: &str = "LeanInformationAudit.TemplateEnrollment";
        const FORMAT: &str = "stratalint-raw-lean-report-v4";
        let targets = input["targets"]
            .as_object()
            .ok_or("missing compiler targets")?;
        let utilities = input["utilities"].as_object().ok_or("missing utilities")?;
        let selected = input["selected"].as_object().ok_or("missing selection")?;
        let mut graph = BTreeMap::new();
        for (name, row) in targets {
            graph.insert(name.clone(), serde_json::from_value(row["deps"].clone())?);
        }
        let mut registered = BTreeSet::new();
        for name in dependency_order(&graph)? {
            if may_register(
                name == "LeanInformationAuditInterface.Contract.Catalog",
                name == "LeanInformationAuditInterface.Contract.Registration",
                graph[name].iter().any(|n| registered.contains(n.as_str())),
            ) {
                registered.insert(name);
            }
        }
        let mut reports = BTreeMap::new();
        let mut empty = BTreeMap::new();
        for (name, path) in selected {
            let mut row = targets.get(name).ok_or("unknown report target")?.clone();
            let utility = utilities
                .get(path.as_str().ok_or("invalid report path")?)
                .unwrap_or(&Value::Null);
            let mut deps = BTreeSet::from([name.as_str()]);
            if !utility.is_null() {
                deps.insert(
                    utility["claimModule"]
                        .as_str()
                        .ok_or("missing claim module")?,
                );
            }
            let key = |deps: &BTreeSet<&str>| -> Result<String> {
                let mut keys = Vec::new();
                for n in deps {
                    let compiler = targets
                        .get(*n)
                        .ok_or_else(|| format!("unknown report dependency {n}"))?;
                    keys.push((*n, compiler["key"].as_str().ok_or("missing compiler key")?));
                }
                fingerprint(&json!(["report-v1", name, FORMAT, utility, keys]))
            };
            if needs_registry(registered.contains(name.as_str()), deps.contains(REGISTRY)) {
                // Only producer-checked empty input projections can use this alternative.
                empty.insert(name, json!({"key":key(&deps)?,"deps":deps}));
                deps.insert(REGISTRY);
            }
            row["compiler_input"] = row["key"].take();
            row["key"] = json!(key(&deps)?);
            row["report_inputs"] = json!(deps);
            reports.insert(name, row);
        }
        Ok(json!({"targets":reports,"empty_projections":empty}))
    }

    pub fn report(file: &std::ffi::OsStr) -> ExitCode {
        match fs::read(file)
            .map_err(Into::into)
            .and_then(|data| project_reports(serde_json::from_slice(&data)?))
        {
            Ok(value) => {
                println!("{value}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("report targets: {e}");
                ExitCode::FAILURE
            }
        }
    }

    fn targets(args: &[OsString]) -> Result<Value> {
        let platform = crate::Platform {
            system: match env::consts::OS {
                "macos" => "darwin",
                os => os,
            }
            .into(),
            machine: env::consts::ARCH.into(),
        };
        let environment = crate::environment(Path::new("."), platform).map_err(|e| match e {
            crate::Failure::Refused(err) => err,
            crate::Failure::Unsupported(msg) => Box::<dyn Error>::from(msg),
        })?;
        let (mut data, interface) = crate::source_graph::runtime::graph(args)?;
        let graph: BTreeMap<String, Vec<String>> = serde_json::from_value(data["graph"].clone())?;
        let external: BTreeMap<String, Vec<String>> =
            serde_json::from_value(data["external"].clone())?;
        let mut packages = BTreeMap::new();
        let mut targets: BTreeMap<&str, Value> = BTreeMap::new();
        for name in dependency_order(&graph)? {
            let module = &data["modules"][name];
            if module["plugin_input"] != false || module["conditional_backends"] != false {
                return Err("module needs native compiler inputs".into());
            }
            let owner = module["package"].as_str().ok_or("missing package")?;
            if !packages.contains_key(owner) {
                packages.insert(owner, Package::load(owner, &interface)?);
            }
            let pkg = &packages[owner];
            let (settings, custom) = project(&pkg.config, name)?;
            let pin = pkg.pin(custom, external.get(name).ok_or("incomplete header graph")?);
            let path = module["source"].as_str().ok_or("missing source")?;
            let deps = &graph[name];
            let keys = deps
                .iter()
                .map(|d| (d, &targets[d.as_str()]["key"]))
                .collect::<Vec<_>>();
            let key = fingerprint(&json!([
                environment,
                owner,
                pin,
                path,
                module["build"],
                fingerprint(&settings)?,
                file_sha(Path::new(path))?,
                keys
            ]))?;
            targets.insert(name, json!({"key":key,"deps":deps}));
        }
        data["environment"] = json!(environment);
        data["targets"] = json!(targets);
        Ok(data)
    }

    pub fn run(args: &[OsString]) -> ExitCode {
        match targets(args) {
            Ok(v) => {
                println!("{v}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("{e}");
                ExitCode::FAILURE
            }
        }
    }
}
