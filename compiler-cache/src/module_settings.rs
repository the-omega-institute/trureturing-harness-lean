//! Lake configuration projection shared by the leaf reader and publication planner.
#[cfg(not(verus_keep_ghost))]
use serde_json::{Map, Value};
#[cfg(not(verus_keep_ghost))]
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

#[cfg(not(verus_keep_ghost))]
pub(crate) fn rows<'a>(value: &'a Value, field: &str) -> Result<&'a [Value]> {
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
pub(crate) fn project(config: &Value, name: &str) -> Result<(Value, bool)> {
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
    let mut custom = false;
    let base = Value::Object(settings.clone());
    for scope in std::iter::once(&base).chain(&libraries).chain(&executables) {
        let fields = scope.as_object().ok_or("invalid Lake scope")?;
        let args = rows(scope, "weakLeanArgs")?;
        if fields.keys().any(|k| !ordinary.contains(&k.as_str()))
            || !(args.is_empty() || (args.len() == 1 && args[0] == "-j1"))
        {
            custom = true;
        }
    }
    settings.insert("lean_lib".into(), Value::Array(libraries));
    settings.insert("lean_exe".into(), Value::Array(executables));
    Ok((Value::Object(settings), custom))
}
