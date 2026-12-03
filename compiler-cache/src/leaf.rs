use serde_json::{Map, Value, json};
use sha2::{Digest, Sha256};
use std::error::Error;
use std::fs;
use std::path::Path;

type Result<T> = std::result::Result<T, Box<dyn Error>>;

fn key(record: &Value) -> Result<String> {
    let bytes = serde_json::to_vec(record)?;
    if !bytes.is_ascii() {
        return Err("non-ASCII package input requires the general compiler reader".into());
    }
    Ok(format!("{:x}", Sha256::digest(bytes)))
}

fn rows<'a>(value: &'a Value, field: &str) -> Result<&'a [Value]> {
    match value.get(field) {
        None => Ok(&[]),
        Some(value) => Ok(value
            .as_array()
            .ok_or("expected Lake configuration array")?),
    }
}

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
    if body.windows(6).any(|bytes| bytes == b"import") || root.join("lakefile.lean").exists() {
        return Err("module needs general input resolution".into());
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
