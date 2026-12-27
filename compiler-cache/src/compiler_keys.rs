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

#[cfg_attr(verus_keep_ghost, verus_spec(explicit => ensures
    explicit == (requested && chars > 0 && chars < 64000)
))]
fn explicit_subset(requested: bool, chars: usize) -> bool {
    requested && chars > 0 && chars < 64000
}

#[cfg_attr(verus_keep_ghost, verus_spec(fail => ensures
    fail == (!restore && (reader_failed || missing_claim))
))]
fn report_failure(restore: bool, reader_failed: bool, missing_claim: bool) -> bool {
    !restore && (reader_failed || missing_claim)
}

#[cfg_attr(verus_keep_ghost, verus_spec(read => ensures
    read == (checkout && selected > 0)
))]
fn needs_workspace(checkout: bool, selected: usize) -> bool {
    checkout && selected > 0
}

#[cfg_attr(verus_keep_ghost, verus_spec(keep => ensures
    keep == (wanted || supporting)
))]
fn restore_target(wanted: bool, supporting: bool) -> bool {
    wanted || supporting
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

    pub(crate) fn file_sha(path: &Path) -> Result<String> {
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

    pub(crate) fn dependency_order(graph: &BTreeMap<String, Vec<String>>) -> Result<Vec<&str>> {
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

    fn import_closure(
        graph: &BTreeMap<String, Vec<String>>,
        roots: &BTreeSet<String>,
    ) -> BTreeSet<String> {
        let mut pending: Vec<_> = roots
            .iter()
            .filter(|name| graph.contains_key(*name))
            .collect();
        let mut result = BTreeSet::new();
        while let Some(name) = pending.pop() {
            if result.insert(name.clone()) {
                pending.extend(graph[name].iter());
            }
        }
        result
    }

    #[derive(serde::Deserialize)]
    struct Scope {
        targets: BTreeMap<String, Value>,
        reported: Option<BTreeMap<String, String>>,
        requested: Option<BTreeSet<String>>,
        scope_roots: Option<BTreeSet<String>>,
        #[serde(default)]
        scope_inputs: BTreeMap<String, BTreeSet<String>>,
        utilities: Option<BTreeMap<String, Value>>,
        #[serde(default)]
        utility_error: bool,
        #[serde(default)]
        restore_only: bool,
    }

    fn resolve_scope(mut req: Scope, checkout: bool) -> Result<Value> {
        let reported = req.reported.unwrap_or_default();
        let mut graph = BTreeMap::new();
        for (name, row) in &req.targets {
            graph.insert(name.clone(), serde_json::from_value(row["deps"].clone())?);
        }
        dependency_order(&graph)?;
        if !reported.keys().all(|name| graph.contains_key(name)) {
            return Err("reported module is outside the compiler release".into());
        }
        let mut wanted = match &req.requested {
            Some(names) => import_closure(&graph, names),
            None => graph.keys().cloned().collect(),
        };
        let select = |names: &BTreeSet<String>| -> BTreeMap<String, String> {
            reported
                .iter()
                .filter(|(name, _)| names.contains(*name))
                .map(|(n, p)| (n.clone(), p.clone()))
                .collect()
        };
        let mut selected = select(&wanted);
        let roots: BTreeSet<_> = req
            .requested
            .iter()
            .flatten()
            .filter(|n| selected.contains_key(*n))
            .cloned()
            .collect();
        let count = selected.keys().map(|n| n.chars().count() + 1).sum();
        let subset = explicit_subset(req.requested.is_some(), count)
            .then(|| selected.keys().collect::<Vec<_>>());
        let mut output = json!({"subset":subset,"roots":roots,"wanted":wanted,"selected":selected});
        if needs_workspace(checkout, selected.len()) {
            let args = match subset {
                Some(names) => vec![
                    OsString::from("--targets"),
                    OsString::from(
                        names
                            .into_iter()
                            .map(String::as_str)
                            .collect::<Vec<_>>()
                            .join(" "),
                    ),
                ],
                None => Vec::new(),
            };
            match crate::utility_workspace::runtime::workspace(&args) {
                Ok(mut inputs) => {
                    req.scope_inputs = serde_json::from_value(inputs["scope_inputs"].take())?;
                    req.utilities = Some(serde_json::from_value(inputs["utilities"].take())?);
                }
                Err(e) if !report_failure(req.restore_only, true, false) => {
                    eprintln!(
                        "Report inputs unavailable; restoring matching compiler artifacts: {e}"
                    );
                    req.utility_error = true;
                }
                Err(e) => return Err(e),
            }
        }
        // Resolve the parser scope before any claim or utility references expand it.
        if !selected.is_empty() && req.utilities.is_none() && !req.utility_error {
            return Ok(output);
        }
        let utilities = req.utilities.unwrap_or_default();
        if checkout {
            output["reported"] = json!(reported);
            output["utilities"] = json!(utilities);
        }
        let mut scope_roots = req.scope_roots;
        if !selected.is_empty() && req.utility_error {
            if report_failure(req.restore_only, true, false) {
                return Err("report utility inputs unavailable".into());
            }
            selected.clear();
        } else if !selected.is_empty() {
            if let Some(scope) = scope_roots.as_mut().filter(|_| !roots.is_empty()) {
                for name in &roots {
                    if let Some(extra) = req.scope_inputs.get(&reported[name]) {
                        scope.extend(extra.iter().cloned());
                    }
                }
                wanted.extend(import_closure(&graph, scope));
                selected = select(&wanted);
            }
            let mut missing = Vec::new();
            for (name, path) in &selected {
                if let Some(row) = utilities.get(path) {
                    let claim = row["claimModule"].as_str().ok_or("missing claim module")?;
                    if !graph.contains_key(claim) {
                        missing.push(name.clone());
                    }
                }
            }
            if report_failure(req.restore_only, false, !missing.is_empty()) {
                return Err("report dependency is outside the compiler publication".into());
            }
            for name in missing {
                selected.remove(&name);
            }
        }
        let mut rows = req.targets;
        let mut projected =
            project_reports(json!({"targets":rows,"selected":selected,"utilities":utilities}))?;
        let mut support = BTreeSet::new();
        for name in reported.keys() {
            if selected.contains_key(name) {
                let report = projected["targets"][name].take();
                support.extend(serde_json::from_value::<Vec<String>>(
                    report["report_inputs"].clone(),
                )?);
                rows.insert(name.clone(), report);
            } else {
                let row = rows.get_mut(name).ok_or("missing report row")?;
                row["compiler_input"] = row["key"].take();
                row["report_inputs"] = json!([]);
            }
        }
        let supporting = import_closure(&graph, &support);
        output["supporting"] = json!(supporting.difference(&wanted).collect::<Vec<_>>());
        output["targets"] = json!(rows);
        output["scope_roots"] = json!(scope_roots);
        output["wanted"] = json!(wanted);
        output["selected"] = json!(selected);
        output["empty_projections"] = projected["empty_projections"].take();
        Ok(output)
    }

    #[derive(serde::Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Checkout {
        targets: BTreeMap<String, Value>,
        requested: Option<BTreeSet<String>>,
        scope_roots: Option<BTreeSet<String>>,
        #[serde(default)]
        restore_only: bool,
    }

    pub(crate) fn checkout_reports(data: &[u8]) -> Result<Value> {
        let Checkout {
            targets,
            requested,
            scope_roots,
            restore_only,
        } = serde_json::from_slice(data)?;
        let reported = crate::report_selection::runtime::modules()?;
        resolve_scope(
            Scope {
                targets,
                reported,
                requested,
                scope_roots,
                restore_only,
                scope_inputs: BTreeMap::new(),
                utilities: None,
                utility_error: false,
            },
            true,
        )
    }

    pub fn checkout(file: &std::ffi::OsStr) -> ExitCode {
        report_result(
            fs::read(file)
                .map_err(Into::into)
                .and_then(|data| checkout_reports(&data)),
        )
    }

    pub fn report(file: &std::ffi::OsStr, scope: bool) -> ExitCode {
        report_result(fs::read(file).map_err(Into::into).and_then(|data| {
            if scope {
                resolve_scope(serde_json::from_slice(&data)?, false)
            } else {
                project_reports(serde_json::from_slice(&data)?)
            }
        }))
    }
    fn report_result(result: Result<Value>) -> ExitCode {
        match result {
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

    pub(crate) fn current_environment() -> Result<crate::Environment> {
        let platform = crate::Platform {
            system: match env::consts::OS {
                "macos" => "darwin",
                os => os,
            }
            .into(),
            machine: env::consts::ARCH.into(),
        };
        crate::environment(Path::new("."), platform).map_err(|e| match e {
            crate::Failure::Refused(err) => err,
            crate::Failure::Unsupported(msg) => Box::<dyn Error>::from(msg),
        })
    }

    pub(crate) fn targets(args: &[OsString]) -> Result<Value> {
        keyed_targets(args, false).map(|(data, _)| data)
    }

    pub(crate) fn restore_targets(args: &[OsString], local: bool) -> Result<Value> {
        // Registration supplies ignored Inspector inputs that the report manifest requires.
        let prepared = if local {
            Some(checkout_targets()?.0)
        } else {
            None
        };
        let with_reports = || -> Result<Option<Value>> {
            let Some(reported) = crate::report_selection::runtime::modules()? else {
                return Ok(None);
            };
            if reported.is_empty() {
                return Ok(None);
            }
            let roots: BTreeSet<String> = args
                .iter()
                .map(|s| s.to_str().map(str::to_owned).ok_or("invalid root"))
                .collect::<std::result::Result<_, _>>()?;
            // Utility claims can point outside the compiler imports of the requested roots.
            // Direct restores need the same ignored Inspector sources as checkout planning.
            // A hosted restore already owns its workspace lock and supplies the manifest.
            let root = env::current_dir()?.canonicalize()?;
            let direct = !crate::source_graph::runtime::runtime_bound(&root);
            let mut data = match prepared {
                Some(data) => data,
                None => keyed_targets(&[], direct)?.0,
            };
            if !roots.iter().all(|root| data["targets"].get(root).is_some()) {
                return Ok(None);
            }
            let projection = resolve_scope(
                Scope {
                    targets: serde_json::from_value(data["targets"].clone())?,
                    reported: Some(reported),
                    requested: (!roots.is_empty()).then(|| roots.clone()),
                    scope_roots: Some(roots),
                    restore_only: true,
                    scope_inputs: BTreeMap::new(),
                    utilities: None,
                    utility_error: false,
                },
                true,
            )?;
            let wanted: BTreeSet<String> = serde_json::from_value(projection["wanted"].clone())?;
            let supporting: BTreeSet<String> =
                serde_json::from_value(projection["supporting"].clone())?;
            for (name, path) in projection["selected"]
                .as_object()
                .ok_or("invalid report scope")?
            {
                data["reports"][name] = projection["targets"][name].clone();
                data["modules"][name]["report_utility"] =
                    projection["utilities"][path.as_str().ok_or("invalid report path")?].clone();
            }
            // Keep the original compiler keys. Projected keys also bind the report inputs.
            data["targets"]
                .as_object_mut()
                .ok_or("missing compiler targets")?
                .retain(|name, _| restore_target(wanted.contains(name), supporting.contains(name)));
            Ok(Some(data))
        };
        match with_reports() {
            Ok(Some(targets)) => Ok(targets),
            Ok(None) => targets(args),
            Err(error) => {
                eprintln!("Report scope unavailable; restoring compiler imports: {error}");
                targets(args)
            }
        }
    }

    pub(crate) fn checkout_targets() -> Result<(Value, std::path::PathBuf)> {
        keyed_targets(&[], true)
    }

    fn keyed_targets(args: &[OsString], planning: bool) -> Result<(Value, std::path::PathBuf)> {
        let environment = current_environment()?;
        let (mut data, interface) = crate::source_graph::runtime::graph_for(args, planning)?;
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
        Ok((data, interface))
    }

    pub fn run() -> ExitCode {
        match targets(&[]) {
            Ok(mut data) => {
                let output =
                    Value::from_iter(["modules", "targets"].map(|name| (name, data[name].take())));
                println!("{output}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("{e}");
                ExitCode::FAILURE
            }
        }
    }
}
