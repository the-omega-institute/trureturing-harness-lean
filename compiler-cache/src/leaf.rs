#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(any(test, verus_keep_ghost))]
#[cfg_attr(verus_keep_ghost, verifier::external)]
fn header_fixtures() -> &'static str {
    include_str!("../tests/leaf.py")
}

#[cfg(test)]
#[test]
fn accepts_only_the_ordinary_header_from_the_command_suite() {
    let mut imports: Vec<Import> = crate::fixture_json(header_fixtures(), "IMPLICIT_IMPORTS = ");
    assert!(ordinary_header(0, false, &imports));
    assert!(!ordinary_header(0, true, &imports));
    assert!(!ordinary_header(1, false, &imports));
    imports.reverse();
    assert!(!ordinary_header(0, false, &imports));
    imports.pop();
    assert!(!ordinary_header(0, false, &imports));
}

#[cfg(not(verus_keep_ghost))]
use {
    serde::Deserialize,
    serde_json::{Map, Value, json},
    sha2::{Digest, Sha256},
    std::{
        error::Error,
        fs,
        io::Write,
        path::Path,
        process::{Command, Stdio},
    },
};

#[cfg(not(verus_keep_ghost))]
type Result<T> = std::result::Result<T, Box<dyn Error>>;

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct HeaderReadings {
    imports: [HeaderReading; 1],
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct HeaderReading {
    errors: Vec<String>,
    result: Option<Header>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct Header {
    is_module: bool,
    imports: Vec<Import>,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
enum ImportName {
    Init,
    #[cfg_attr(not(verus_keep_ghost), serde(other))]
    Other,
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
#[cfg_attr(not(verus_keep_ghost), derive(Deserialize))]
#[cfg_attr(not(verus_keep_ghost), serde(rename_all = "camelCase"))]
struct Import {
    module: ImportName,
    is_meta: bool,
    is_exported: bool,
    import_all: bool,
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn implicit_init_spec(import: &Import, is_meta: bool) -> bool {
        import.module == ImportName::Init && import.is_meta == is_meta
            && import.is_exported && !import.import_all
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == implicit_init_spec(import, is_meta)))]
fn implicit_init(import: &Import, is_meta: bool) -> bool {
    matches!(import.module, ImportName::Init)
        && import.is_meta == is_meta
        && import.is_exported
        && !import.import_all
}

// Lean's ordinary header inserts a runtime and a meta Init before any explicit
// imports. A plain prelude removes both and cannot use a meta import.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (
    error_count == 0 && !is_module && imports@.len() == 2
        && implicit_init_spec(&imports@[0], false) && implicit_init_spec(&imports@[1], true)
)))]
fn ordinary_header(error_count: usize, is_module: bool, imports: &[Import]) -> bool {
    error_count == 0
        && !is_module
        && imports.len() == 2
        && implicit_init(&imports[0], false)
        && implicit_init(&imports[1], true)
}

#[cfg(not(verus_keep_ghost))]
#[derive(Debug)]
pub(crate) struct HeaderObservationError(Box<dyn Error>);

#[cfg(not(verus_keep_ghost))]
impl std::fmt::Display for HeaderObservationError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "could not observe the source header: {}", self.0)
    }
}

#[cfg(not(verus_keep_ghost))]
impl Error for HeaderObservationError {}

#[cfg(not(verus_keep_ghost))]
fn read_header(root: &Path, body: &[u8]) -> Result<HeaderReading> {
    // As in the producer, use Lean's header parser with the checkout's
    // toolchain. Feed the exact bytes used in the compiler key.
    let mut child = Command::new("lean")
        .args(["--deps-json", "/dev/stdin"])
        .current_dir(root)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    let written = child.stdin.take().unwrap().write_all(body);
    let output = child.wait_with_output()?;
    if !output.status.success() {
        return Err(format!(
            "Lean header reader exited {}: {}",
            output.status,
            String::from_utf8_lossy(&output.stderr).trim()
        )
        .into());
    }
    written?;
    let HeaderReadings { imports: [reading] } = serde_json::from_slice(&output.stdout)?;
    Ok(reading)
}

#[cfg(not(verus_keep_ghost))]
fn key(record: &Value) -> Result<String> {
    let bytes = serde_json::to_vec(record)?;
    if !bytes.is_ascii() {
        return Err("non-ASCII package input requires the general compiler reader".into());
    }
    Ok(format!("{:x}", Sha256::digest(bytes)))
}

#[cfg(not(verus_keep_ghost))]
fn rows<'a>(value: &'a Value, field: &str) -> Result<&'a [Value]> {
    match value.get(field) {
        None => Ok(&[]),
        Some(value) => Ok(value
            .as_array()
            .ok_or("expected Lake configuration array")?),
    }
}

#[cfg(not(verus_keep_ghost))]
fn library_owns(lib: &Value, name: &str) -> Result<bool> {
    let fallback = [lib["name"].clone()];
    let roots = lib
        .get("roots")
        .map(|r| r.as_array().ok_or("invalid Lake roots"))
        .transpose()?
        .map_or(fallback.as_slice(), |v| v.as_slice());
    for root in roots {
        let prefix = root.as_str().ok_or("invalid Lake library root")?;
        if name == prefix || name.starts_with(&format!("{prefix}.")) {
            return Ok(true);
        }
    }
    for entry in rows(lib, "globs")? {
        let glob = entry.as_str().ok_or("invalid Lake library selector")?;
        let (prefix, select_root) = if let Some(p) = glob.strip_suffix(".*") {
            (p, true)
        } else if let Some(p) = glob.strip_suffix(".+") {
            (p, false)
        } else {
            if glob == name {
                return Ok(true);
            }
            continue;
        };
        if (select_root && name == prefix) || name.starts_with(&format!("{prefix}.")) {
            return Ok(true);
        }
    }
    Ok(false)
}

#[cfg(not(verus_keep_ghost))]
fn select(config: &Value, name: &str) -> Result<Value> {
    let config = config
        .as_object()
        .ok_or("invalid Lake project configuration")?;
    let fields = [
        "require",
        "lean_lib",
        "lean_exe",
        "defaultTargets",
        "testDriver",
        "lintDriver",
        "keywords",
    ];
    let mut settings: Map<_, _> = config
        .iter()
        .filter(|(k, _)| !fields.contains(&k.as_str()))
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();
    let mut libraries = Vec::new();
    let project = Value::Object(config.clone());
    for library in rows(&project, "lean_lib")? {
        if library_owns(library, name)? {
            let mut projected = library.as_object().ok_or("invalid lean_lib")?.clone();
            projected.remove("roots");
            projected.remove("globs");
            libraries.push(Value::Object(projected));
        }
    }
    let executables: Vec<_> = rows(&project, "lean_exe")?
        .iter()
        .filter(|e| e.get("root").unwrap_or(&e["name"]).as_str() == Some(name))
        .cloned()
        .collect();
    let ordinary = [
        "name",
        "version",
        "srcDir",
        "buildDir",
        "packagesDir",
        "leanOptions",
        "weakLeanArgs",
        "lean_lib",
        "lean_exe",
        "root",
    ];
    let base = Value::Object(settings.clone());
    for scope in std::iter::once(&base).chain(&libraries).chain(&executables) {
        let fields = scope.as_object().ok_or("invalid Lake scope")?;
        let args = rows(scope, "weakLeanArgs")?;
        if fields.keys().any(|k| !ordinary.contains(&k.as_str()))
            || !(args.is_empty() || (args.len() == 1 && args[0] == "-j1"))
        {
            return Err("custom Lake options require the general compiler reader".into());
        }
    }
    settings.insert("lean_lib".into(), Value::Array(libraries));
    settings.insert("lean_exe".into(), Value::Array(executables));
    Ok(Value::Object(settings))
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn input(root: &Path, name: &str, environment: &Value) -> Result<Value> {
    if name.split('.').any(|segment| {
        segment.is_empty()
            || segment.as_bytes()[0].is_ascii_digit()
            || !segment
                .bytes()
                .all(|c| c.is_ascii_alphanumeric() || c == b'_')
    }) {
        return Err("invalid Lean module name".into());
    }
    let source = format!("{}.lean", name.replace('.', "/"));
    let body = fs::read(root.join(&source))?;
    if root.join("lakefile.lean").exists() {
        return Err("module needs general input resolution".into());
    }
    let HeaderReading { errors, result } =
        read_header(root, &body).map_err(HeaderObservationError)?;
    if !result
        .is_some_and(|header| ordinary_header(errors.len(), header.is_module, &header.imports))
    {
        return Err("Lean header needs general input resolution".into());
    }
    let cfg: toml::Value = toml::from_str(&fs::read_to_string(root.join("lakefile.toml"))?)?;
    let cfg = serde_json::to_value(cfg)?;
    if cfg["name"] != "trureturing" {
        return Err("module needs another package owner".into());
    }
    let mut lock: Value = crate::read(&root.join("lake-manifest.json"))?;
    let packages = lock
        .as_object_mut()
        .and_then(|v| v.remove("packages"))
        .ok_or("missing Lake packages")?;
    let mut packages = packages.as_array().ok_or("invalid Lake packages")?.clone();
    if packages.iter().any(|p| p["name"].as_str().is_none()) {
        return Err("invalid package name".into());
    }
    packages.sort_by(|a, b| a["name"].as_str().cmp(&b["name"].as_str()));
    if packages.windows(2).any(|p| p[0]["name"] == p[1]["name"]) {
        return Err("duplicate resolved package".into());
    }
    let packages: Vec<_> = packages.iter().filter(|p| p["type"] == "path").collect();
    let requirements: Vec<_> = rows(&cfg, "require")?
        .iter()
        .filter(|r| r["path"].as_str().is_some_and(|p| !p.is_empty()))
        .collect();
    let pin = key(&json!([lock, packages, requirements]))?;
    let settings = key(&select(&cfg, name)?)?;
    let input = key(&json!([
        environment,
        "trureturing",
        pin,
        source,
        ".",
        settings,
        format!("{:x}", Sha256::digest(body)),
        []
    ]))?;
    Ok(json!({"source":source,"compiler_input":input}))
}
