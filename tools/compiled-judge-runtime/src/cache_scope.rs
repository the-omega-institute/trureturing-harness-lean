//! Select the hosted compiler and report inputs from the saved plan.
use crate::policy;
use regex::Regex;
use serde::Deserialize;
use serde_json::Value;
use std::collections::{BTreeMap, BTreeSet};
use std::env;
use std::error::Error;
use std::ffi::{OsStr, OsString};
use std::fs;
use std::io::{Seek, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

type Result<T> = std::result::Result<T, Box<dyn Error>>;
type Names = BTreeSet<String>;
const READERS: &str = include_str!("selection_readers.py");
const INSPECTOR: &str = "tools/lean-inspector";
const INTERFACE: &str = "tools/lean-inspector-interface";
const REG: &str = "tools/lean-inspector-reg";

#[derive(Deserialize)]
struct Plan {
    targets: Names,
    programs: Names,
    cache_suites: Option<Names>,
}
#[derive(Deserialize)]
struct Catalog {
    compiled_tests: Names,
    report_programs: Names,
    source_inputs: BTreeMap<String, String>,
}
#[derive(Deserialize)]
struct Interface {
    source_dir: PathBuf,
    sources: Vec<PathBuf>,
}
#[derive(Deserialize)]
struct RegConfig {
    name: String,
    #[serde(default)]
    lean_lib: Vec<Library>,
    #[serde(default)]
    lean_exe: Vec<Executable>,
}
#[derive(Deserialize)]
struct Library {
    name: String,
    roots: Option<Vec<String>>,
    globs: Option<Vec<String>>,
}
#[derive(Deserialize)]
struct Executable {
    name: String,
    root: Option<String>,
}
#[derive(Deserialize)]
struct HeaderBatch {
    imports: Vec<Header>,
}
#[derive(Deserialize)]
struct Header {
    errors: Vec<Value>,
    result: Option<Parsed>,
}
#[derive(Deserialize)]
struct Parsed {
    imports: Vec<Import>,
}
#[derive(Deserialize)]
struct Import {
    module: String,
}

#[derive(Debug)]
struct ChildFailure(i32);
impl std::fmt::Display for ChildFailure {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "child exited {}", self.0)
    }
}
impl Error for ChildFailure {}

fn output(command: &mut Command) -> Result<Vec<u8>> {
    use std::os::unix::process::ExitStatusExt;
    let result = command.stderr(Stdio::inherit()).output()?;
    if !result.status.success() {
        return Err(Box::new(ChildFailure(
            result
                .status
                .code()
                .unwrap_or_else(|| 128 + result.status.signal().unwrap_or(1)),
        )));
    }
    Ok(result.stdout)
}

fn registered_modules(root: &Path, package: &Path) -> Result<Names> {
    let bytes = output(
        Command::new("python3")
            .current_dir(root)
            .args(["-I", "-B", "-c", READERS])
            .arg(package)
            .arg(root),
    )?;
    Ok(serde_json::from_slice(&bytes)?)
}

fn module_name(relative: &Path) -> Result<String> {
    Ok(relative
        .with_extension("")
        .to_str()
        .ok_or("invalid Lean module path")?
        .replace('/', "."))
}
fn insert_source(
    sources: &mut BTreeMap<String, PathBuf>,
    name: String,
    path: PathBuf,
) -> Result<()> {
    if sources.insert(name.clone(), path).is_some() {
        return Err(format!("ambiguous module ownership: {name}").into());
    }
    Ok(())
}

struct Inventory {
    sources: BTreeMap<String, PathBuf>,
    inspector: Names,
    reg: RegConfig,
}

impl Inventory {
    fn read(root: &Path, package: &Path) -> Result<Self> {
        let mut sources = BTreeMap::new();
        let mut inspector = Names::new();
        let interface: Option<Interface> = match crate::runtime::interface_reader(root)? {
            Some(reader) => Some(serde_json::from_slice(&output(
                Command::new(reader).current_dir(root).arg(root),
            )?)?),
            None => None,
        };
        let listed = output(Command::new("git").current_dir(root).args([
            "ls-files",
            "-z",
            "--cached",
            "--others",
            "--exclude-standard",
            "--",
            "D5",
            "Reg",
            "src",
            "Trureturing.lean",
        ]))?;
        let listed: BTreeSet<_> = std::str::from_utf8(&listed)?
            .split('\0')
            .filter(|s| !s.is_empty())
            .collect();
        for item in listed {
            let path = Path::new(item);
            if path.extension() != Some(OsStr::new("lean"))
                || path.file_name() == Some(OsStr::new("lakefile.lean"))
                || !root.join(path).is_file()
            {
                continue;
            }
            insert_source(
                &mut sources,
                module_name(path.strip_prefix("src").unwrap_or(path))?,
                root.join(path),
            )?;
        }
        for line in fs::read_to_string(package.join("inspector-planning-files.txt"))?.lines() {
            let path = Path::new(line);
            if path.file_name() == Some(OsStr::new("lakefile.lean")) {
                continue;
            }
            let name = if let Ok(relative) = path.strip_prefix(INSPECTOR) {
                let name = module_name(relative)?;
                inspector.insert(name.clone());
                name
            } else if let Ok(relative) = path.strip_prefix(INTERFACE) {
                if interface.is_some() {
                    continue;
                }
                module_name(relative)?
            } else {
                return Err(format!("invalid released planning path: {line}").into());
            };
            let original = package.join(path);
            if !original.is_file() {
                return Err(format!("missing planning input: {line}").into());
            }
            insert_source(&mut sources, name, original)?;
        }
        if let Some(interface) = interface {
            for path in interface.sources {
                let relative = path.strip_prefix(&interface.source_dir)?;
                insert_source(&mut sources, module_name(relative)?, root.join(path))?;
            }
        }
        let reg = toml::from_str(&fs::read_to_string(
            package.join(REG).join("lakefile.toml"),
        )?)?;
        Ok(Self {
            sources,
            inspector,
            reg,
        })
    }

    fn dependencies(&self, root: &Path, initial: &Names) -> Result<Names> {
        let mut input = tempfile::tempfile()?;
        for path in self.sources.values() {
            let path = path.to_str().ok_or("invalid Lean source path")?;
            if path.contains(['\n', '\r']) {
                return Err("invalid newline in Lean source path".into());
            }
            writeln!(input, "{path}")?;
        }
        input.rewind()?;
        let bytes = output(
            Command::new("lean")
                .current_dir(root)
                .args(["--deps-json", "--stdin"])
                .stdin(input),
        )?;
        let parsed: HeaderBatch = serde_json::from_slice(&bytes)?;
        if parsed.imports.len() != self.sources.len() {
            return Err("incomplete Lean header batch".into());
        }
        let mut graph = BTreeMap::new();
        for (name, header) in self.sources.keys().zip(parsed.imports) {
            if !header.errors.is_empty() {
                return Err(
                    format!("invalid Lean module header for {name}: {:?}", header.errors).into(),
                );
            }
            graph.insert(
                name.as_str(),
                header.result.ok_or("missing Lean header")?.imports,
            );
        }
        let mut pending: Vec<&str> = initial
            .iter()
            .map(String::as_str)
            .filter(|n| graph.contains_key(n))
            .collect();
        let mut seen = Names::new();
        while let Some(name) = pending.pop() {
            if seen.insert(name.to_owned()) {
                pending.extend(
                    graph[name]
                        .iter()
                        .map(|i| i.module.as_str())
                        .filter(|n| graph.contains_key(n)),
                );
            }
        }
        Ok(seen)
    }
}

fn glob_matches(name: &str, pattern: &str) -> bool {
    if let Some((prefix, ending)) = pattern.rsplit_once('.') {
        if ending == "*" || ending == "+" {
            return (ending == "*" && name == prefix)
                || name
                    .strip_prefix(prefix)
                    .is_some_and(|s| s.starts_with('.'));
        }
    }
    name == pattern
}

fn inspector_executable(config: &str, name: &str) -> Result<String> {
    let declaration = Regex::new(&format!(
        r"(?m)^lean_exe[ \t]+{}(?:[ \t]+where)?[ \t]*\n((?:[ \t]+[^\n]*\n)*)",
        regex::escape(name)
    ))?;
    let matched = declaration
        .captures(config)
        .ok_or_else(|| format!("unknown inspector executable: {name}"))?;
    let root = Regex::new(r"(?m)^[ \t]+root[ \t]*:=[ \t]*([^\n]+)$")?;
    match root.captures(&matched[1]) {
        None => Ok(name.to_owned()),
        Some(value) => value[1]
            .split(" --")
            .next()
            .unwrap_or("")
            .trim()
            .strip_prefix('`')
            .map(str::to_owned)
            .ok_or_else(|| {
                format!("expected a literal Lean root for inspector executable {name}").into()
            }),
    }
}

fn expand_target(inventory: &Inventory, config: &str, target: &str, out: &mut Names) -> Result<()> {
    if let Some(name) = target.strip_prefix('+') {
        out.insert(name.to_owned());
        return Ok(());
    }
    let (package, name) = target.split_once('/').ok_or("invalid Lake target")?;
    if package == inventory.reg.name {
        if let Some(lib) = inventory.reg.lean_lib.iter().find(|l| l.name == name) {
            let default = [lib.name.clone()];
            let globs = lib
                .globs
                .as_deref()
                .or(lib.roots.as_deref())
                .unwrap_or(&default);
            out.extend(
                inventory
                    .inspector
                    .iter()
                    .filter(|m| globs.iter().any(|g| glob_matches(m, g)))
                    .cloned(),
            );
            return Ok(());
        }
        if let Some(exe) = inventory.reg.lean_exe.iter().find(|e| e.name == name) {
            out.insert(exe.root.as_ref().unwrap_or(&exe.name).clone());
            return Ok(());
        }
    } else if package == "leanInspector" {
        out.insert(inspector_executable(config, name)?);
        return Ok(());
    }
    Err(format!("unknown CI Lean build target: {target}").into())
}

fn utility_modules(root: &Path, package: &Path, roots: &Names) -> Result<Names> {
    let mut modules = Names::new();
    let mut batch = String::new();
    let producer = package.join("managed/StrataLint.Lean.dll");
    let mut read = |batch: &str| -> Result<()> {
        let bytes = output(
            Command::new("dotnet")
                .current_dir(root)
                .arg(&producer)
                .args(["lean-utility-input", "--modules", "--targets", batch]),
        )?;
        modules.extend(serde_json::from_slice::<Names>(&bytes)?);
        Ok(())
    };
    for name in roots {
        if !batch.is_empty() && batch.len() + name.len() + 2 > 60_000 {
            read(&batch)?;
            batch.clear();
        }
        if !batch.is_empty() {
            batch.push(' ');
        }
        batch.push_str(name);
    }
    if !batch.is_empty() {
        read(&batch)?;
    }
    Ok(modules)
}

#[derive(Default)]
struct Selected {
    modules: Names,
    roots: Names,
    members: Names,
}

fn selected(root: &Path, package: &Path, plan: Plan, report: bool) -> Result<Selected> {
    let mut modules = plan
        .programs
        .union(&plan.targets)
        .cloned()
        .collect::<Names>();
    let module = Regex::new(r"^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$")?;
    if modules.iter().any(|m| !module.is_match(m)) {
        return Err("invalid Lean module in scope".into());
    }
    let has_suites_field = plan.cache_suites.is_some();
    let suites = plan.cache_suites.unwrap_or_default();
    let expand =
        policy::expand_compilers(has_suites_field, !modules.is_empty(), !suites.is_empty());
    if !policy::read_inventory(expand, report, !plan.targets.is_empty()) {
        return Ok(Selected {
            modules,
            ..Default::default()
        });
    }
    let unknown = suites
        .iter()
        .filter(|s| !matches!(s.as_str(), "compiled-audit" | "source-evidence"))
        .cloned()
        .collect::<Vec<_>>();
    if !unknown.is_empty() {
        return Err(format!("unknown Lean cache suites: {}", unknown.join(", ")).into());
    }
    let inventory = Inventory::read(root, package)?;
    let catalog: Catalog =
        serde_json::from_slice(&fs::read(package.join("hosted-cache-scope.json"))?)?;
    let mut roots = plan.targets;
    let mut targets = Names::new();
    if !roots.is_empty() || suites.contains("source-evidence") {
        targets.extend(catalog.report_programs);
    }
    if suites.contains("compiled-audit") {
        targets.extend(catalog.compiled_tests);
    }
    if suites.contains("source-evidence") {
        for path in catalog.source_inputs.values() {
            let name = module_name(Path::new(path))?;
            roots.insert(format!("Reg.{name}"));
            roots.insert(name);
        }
    }
    let utilities = utility_modules(root, package, &roots)?;
    let mut compiled = modules.clone();
    compiled.extend(utilities.iter().cloned());
    let mut members = Names::new();
    if !utilities.is_empty() {
        let deps = inventory.dependencies(root, &utilities)?;
        if policy::needs_runtime_enrollment(
            deps.contains("LeanInformationAuditInterface.Contract.Catalog"),
            deps.contains("LeanInformationAuditInterface.Contract.Registration"),
        ) {
            targets.insert("+LeanInformationAudit.TemplateEnrollment".into());
        }
        if report {
            let registry = registered_modules(root, package)?;
            for name in &deps {
                if registry.contains(name) {
                    members.insert(name.clone());
                }
            }
        }
    }
    if !targets.is_empty() {
        let config = fs::read_to_string(package.join(INSPECTOR).join("lakefile.lean"))?;
        for name in targets {
            expand_target(&inventory, &config, &name, &mut compiled)?;
        }
    }
    let missing = compiled
        .iter()
        .filter(|m| !inventory.sources.contains_key(*m))
        .cloned()
        .collect::<Vec<_>>();
    if !missing.is_empty() {
        return Err(format!(
            "Lean cache roots missing from the workspace: {}",
            missing.join(", ")
        )
        .into());
    }
    if expand {
        modules = compiled;
    }
    Ok(Selected {
        modules,
        roots,
        members,
    })
}

/// Match the established JSON file layout, including ASCII escapes for Unicode module identifiers.
fn json_list(names: &Names) -> Result<String> {
    let mut entries = Vec::new();
    for name in names {
        let encoded = serde_json::to_string(name)?;
        let mut ascii = String::new();
        for ch in encoded.chars() {
            if ch.is_ascii() && ch != '\u{007f}' {
                ascii.push(ch);
            } else {
                let mut units = [0; 2];
                for unit in ch.encode_utf16(&mut units) {
                    use std::fmt::Write as _;
                    write!(ascii, "\\u{unit:04x}")?;
                }
            }
        }
        entries.push(ascii);
    }
    Ok(format!("[{}]", entries.join(", ")))
}
fn run(args: &[OsString]) -> Result<()> {
    let (root, plan, report) = match args {
        [root, plan] => (root, plan, None),
        [root, plan, flag, path] if flag == "--report-selection" => {
            (root, plan, Some(Path::new(path)))
        }
        _ => return Err("usage: cache-scope HOST PLAN [--report-selection FILE]".into()),
    };
    let root = fs::canonicalize(root)?;
    let package = env::current_exe()?.canonicalize()?;
    let package = package.parent().ok_or("missing package")?;
    let plan: Plan = serde_json::from_slice(&fs::read(plan)?)?;
    let result = selected(&root, package, plan, report.is_some())?;
    if let Some(path) = report {
        let parent = path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        let mut temp = tempfile::NamedTempFile::new_in(parent)?;
        writeln!(
            temp,
            "{{\"roots\": {}, \"members\": {}}}",
            json_list(&result.roots)?,
            json_list(&result.members)?
        )?;
        temp.persist(path)?;
    }
    if !result.modules.is_empty() {
        println!(
            "{}",
            result.modules.into_iter().collect::<Vec<_>>().join(" ")
        );
    }
    Ok(())
}

pub fn main() -> u8 {
    let args: Vec<OsString> = env::args_os().skip(2).collect();
    match run(&args) {
        Ok(()) => 0,
        Err(error) => {
            eprintln!("CI_PR_LEAN_ERROR {error}");
            error
                .downcast_ref::<ChildFailure>()
                .map_or(2, |e| e.0 as u8)
        }
    }
}
