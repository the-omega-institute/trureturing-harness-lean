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
    read == (selected > 0)
))]
fn needs_workspace(selected: usize) -> bool {
    selected > 0
}

#[cfg_attr(verus_keep_ghost, verus_spec(keep => ensures
    keep == (wanted || supporting)
))]
fn restore_target(wanted: bool, supporting: bool) -> bool {
    wanted || supporting
}

// Assigned Report lanes prepare Archive imports from this exact key graph.
#[cfg_attr(verus_keep_ghost, verus_spec(fields => ensures
    fields@[0] == ("modules", modules),
    fields@[1] == ("targets", targets),
    fields@[2] == ("external", external),
))]
fn checkout_fields<T>(modules: T, targets: T, external: T) -> [(&'static str, T); 3] {
    [
        ("modules", modules),
        ("targets", targets),
        ("external", external),
    ]
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use crate::module_settings::{project, rows};
    use crate::source_host::runtime as host;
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

    struct Package {
        config: Value,
        plain: String,
        mathlib: String,
        complete: String,
    }

    fn certified(
        owner: &str,
        packages: &[Value],
        requirements: &[Value],
        isolation: &std::cell::OnceCell<Option<String>>,
    ) -> Result<bool> {
        let Some(omega) = packages.iter().find(|p| p["name"] == "omegamath") else {
            return Ok(false);
        };
        if !host::omega_lock(omega) {
            return Ok(false);
        }
        let receipt = if host::legacy() {
            let file = Path::new("Meta/omegamath-release.json");
            if !file.is_file() {
                return Ok(false);
            }
            let receipt: Value = serde_json::from_slice(&fs::read(file)?)?;
            receipt["repository"] == host::OMEGA && receipt["source"] == omega["rev"]
        } else {
            matches!(owner, "trureturing" | "reg")
                && isolation
                    .get_or_init(host::isolation)
                    .as_ref()
                    .is_some_and(|rev| omega["rev"] == *rev)
        };
        Ok(receipt
            && requirements
                .iter()
                .filter(|r| r["name"] == "omegamath")
                .all(host::declaration))
    }

    pub(crate) fn file_sha(path: &Path) -> Result<String> {
        Ok(format!("{:x}", Sha256::digest(fs::read(path)?)))
    }

    impl Package {
        fn load(
            package: &str,
            interface: &Path,
            isolation: &std::cell::OnceCell<Option<String>>,
        ) -> Result<Self> {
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
            let mathlib = if certified(package, &packages, requirements, isolation)? {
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

    type Rows = BTreeMap<String, Value>;
    type Selection = BTreeMap<String, String>;
    type Graph = BTreeMap<String, Vec<String>>;

    fn project_reports(
        targets: &Rows,
        selected: &Selection,
        utilities: &Rows,
        graph: &Graph,
        order: Vec<&str>,
    ) -> Result<Rows> {
        const REGISTRY: &str = "LeanInformationAudit.TemplateEnrollment";
        const FORMAT: &str = "stratalint-raw-lean-report-v4";
        let mut registered = BTreeSet::new();
        for name in order {
            if may_register(
                name == "LeanInformationAuditInterface.Contract.Catalog",
                name == "LeanInformationAuditInterface.Contract.Registration",
                graph[name].iter().any(|n| registered.contains(n.as_str())),
            ) {
                registered.insert(name);
            }
        }
        let mut reports = BTreeMap::new();
        for (name, path) in selected {
            let mut row = targets.get(name).ok_or("unknown report target")?.clone();
            let utility = utilities.get(path).unwrap_or(&Value::Null);
            let mut deps = BTreeSet::from([name.as_str()]);
            if !utility.is_null() {
                deps.insert(
                    utility["claimModule"]
                        .as_str()
                        .ok_or("missing claim module")?,
                );
            }
            if needs_registry(registered.contains(name.as_str()), deps.contains(REGISTRY)) {
                deps.insert(REGISTRY);
            }
            let mut keys = Vec::new();
            for n in &deps {
                let compiler = targets
                    .get(*n)
                    .ok_or_else(|| format!("unknown report dependency {n}"))?;
                keys.push((*n, compiler["key"].as_str().ok_or("missing compiler key")?));
            }
            let key = fingerprint(&json!(["report-v1", name, FORMAT, utility, keys]))?;
            row["compiler_input"] = row["key"].take();
            row["key"] = json!(key);
            row["report_inputs"] = json!(deps);
            reports.insert(name.clone(), row);
        }
        Ok(reports)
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
    #[serde(deny_unknown_fields)]
    struct Checkout {
        targets: Rows,
        requested: Option<BTreeSet<String>>,
        scope_roots: Option<BTreeSet<String>>,
        #[serde(default)]
        restore_only: bool,
    }

    struct Scope {
        reports: Rows,
        utilities: Rows,
        wanted: BTreeSet<String>,
        graph: Graph,
    }

    fn resolve_scope(req: &mut Checkout, reported: &Selection) -> Result<Scope> {
        let mut graph = BTreeMap::new();
        for (name, row) in &req.targets {
            graph.insert(name.clone(), serde_json::from_value(row["deps"].clone())?);
        }
        let order = dependency_order(&graph)?;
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
        let mut utilities = Rows::new();
        if needs_workspace(selected.len()) {
            let count = selected.keys().map(|n| n.chars().count() + 1).sum();
            let args = if explicit_subset(req.requested.is_some(), count) {
                let names = selected.keys().map(String::as_str).collect::<Vec<_>>();
                vec![OsString::from("--targets"), OsString::from(names.join(" "))]
            } else {
                Vec::new()
            };
            match crate::utility_workspace::runtime::workspace(&args) {
                Ok(mut inputs) => {
                    utilities = serde_json::from_value(inputs["utilities"].take())?;
                    if let (Some(scope), Some(requested)) = (&mut req.scope_roots, &req.requested) {
                        let roots: Vec<_> =
                            requested.iter().filter_map(|n| selected.get(n)).collect();
                        if !roots.is_empty() {
                            let extra: BTreeMap<String, BTreeSet<String>> =
                                serde_json::from_value(inputs["scope_inputs"].take())?;
                            for path in roots {
                                if let Some(names) = extra.get(path) {
                                    scope.extend(names.iter().cloned());
                                }
                            }
                            wanted.extend(import_closure(&graph, scope));
                            selected = select(&wanted);
                        }
                    }
                }
                Err(e) if !report_failure(req.restore_only, true, false) => {
                    eprintln!(
                        "Report inputs unavailable; restoring matching compiler artifacts: {e}"
                    );
                    selected.clear();
                }
                Err(e) => return Err(e),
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
        let reports = project_reports(&req.targets, &selected, &utilities, &graph, order)?;
        Ok(Scope {
            reports,
            utilities,
            wanted,
            graph,
        })
    }

    fn report_modules() -> Result<Option<Selection>> {
        use crate::report_selection::runtime::{Request, registered};
        Ok(registered(Path::new("."), Request::default())?.map(|inputs| inputs.modules))
    }

    pub(crate) fn require_execution() -> Result<()> {
        use crate::report_selection::runtime::{Request, registered};
        registered(
            Path::new("."),
            Request::Compiler {
                require_execution: true,
            },
        )?
        .ok_or("missing report registration")?;
        Ok(())
    }

    pub(crate) fn checkout_reports(targets: Value) -> Result<Rows> {
        let reported = report_modules()?.unwrap_or_default();
        let mut req = Checkout {
            targets: serde_json::from_value(targets)?,
            requested: None,
            scope_roots: None,
            restore_only: false,
        };
        Ok(resolve_scope(&mut req, &reported)?.reports)
    }

    pub fn checkout(file: &std::ffi::OsStr) -> ExitCode {
        let result = (|| -> Result<Value> {
            let mut req: Checkout = serde_json::from_slice(&fs::read(file)?)?;
            let reported = report_modules()?.unwrap_or_default();
            let mut scope = resolve_scope(&mut req, &reported)?;
            for name in reported.keys() {
                let row = req.targets.get_mut(name).ok_or("missing report row")?;
                if let Some(report) = scope.reports.remove(name) {
                    *row = report;
                } else {
                    row["compiler_input"] = row["key"].take();
                    row["report_inputs"] = json!([]);
                }
            }
            Ok(
                json!({"targets":req.targets, "reported":reported, "utilities":scope.utilities,
                      "scope_roots":req.scope_roots}),
            )
        })();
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

    pub(crate) fn restore_targets(args: &[OsString]) -> Result<Value> {
        let with_reports = || -> Result<Option<Value>> {
            let Some(reported) = report_modules()? else {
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
            let mut data = keyed_targets(&[], direct)?.0;
            if !roots.iter().all(|root| data["targets"].get(root).is_some()) {
                return Ok(None);
            }
            let mut req = Checkout {
                targets: serde_json::from_value(data["targets"].clone())?,
                requested: (!roots.is_empty()).then(|| roots.clone()),
                scope_roots: Some(roots),
                restore_only: true,
            };
            let Scope {
                reports,
                utilities,
                wanted,
                graph,
            } = resolve_scope(&mut req, &reported)?;
            let mut support = BTreeSet::new();
            for (name, report) in reports {
                support.extend(serde_json::from_value::<Vec<String>>(
                    report["report_inputs"].clone(),
                )?);
                data["reports"][&name] = report;
                data["modules"][&name]["report_utility"] =
                    utilities.get(&reported[&name]).cloned().unwrap_or_default();
            }
            let supporting = import_closure(&graph, &support);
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
        let isolation = std::cell::OnceCell::new();
        let mut packages = BTreeMap::new();
        let mut targets: BTreeMap<&str, Value> = BTreeMap::new();
        for name in dependency_order(&graph)? {
            let module = &data["modules"][name];
            if module["plugin_input"] != false || module["conditional_backends"] != false {
                return Err("module needs native compiler inputs".into());
            }
            let owner = module["package"].as_str().ok_or("missing package")?;
            if !packages.contains_key(owner) {
                packages.insert(owner, Package::load(owner, &interface, &isolation)?);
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
                let output = Value::from_iter(checkout_fields(
                    data["modules"].take(),
                    data["targets"].take(),
                    data["external"].take(),
                ));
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
