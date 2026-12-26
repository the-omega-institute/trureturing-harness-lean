//! Reconstruct Lake's native object and executable inputs from the prepared workspace.
#![cfg(not(verus_keep_ghost))]

use crate::receipt::{input_hash, valid_hash, Result, Session};
use serde::Deserialize;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::path::{Component, Path, PathBuf};

type Captions = BTreeMap<String, String>;
const NIL: &str = "00000000000006bb";
const FILE_SUFFIXES: [&str; 6] = [
    ".lean",
    "olean",
    "olean.server",
    "olean.private",
    "ir.sig",
    "ir",
];

#[derive(Deserialize)]
struct NativeConfig {
    root: String,
    file: PathBuf,
    objects: Vec<NativeObject>,
    tail: Vec<(String, String)>,
    link: (String, String),
    exe: (String, String),
}

#[derive(Deserialize)]
struct NativeObject(String, PathBuf, PathBuf, String, String);

// Lake can retain a package's literal buildDir in a caption. Neither the C
// file nor the object itself needs to be materialized to read its descriptor.
fn native_caption(root: &Path, path: &Path, captions: &mut Captions) -> Result<String> {
    let path = root.join(path);
    let mut normalized = PathBuf::new();
    for part in path.components() {
        if part == Component::ParentDir {
            normalized.pop();
        } else {
            normalized.push(part);
        }
    }
    let relative = normalized
        .strip_prefix(root)
        .ok()
        .and_then(Path::to_str)
        .filter(|name| !name.is_empty())
        .ok_or_else(|| {
            format!(
                "native program input outside prepared workspace: {}",
                path.display()
            )
        })?;
    if path != normalized {
        if let Ok(literal) = path.strip_prefix(root) {
            let literal: PathBuf = literal.components().collect();
            captions.insert(
                relative.to_owned(),
                literal.to_str().ok_or("invalid native path")?.to_owned(),
            );
        }
    }
    Ok(relative.to_owned())
}

fn matching_label(actual: &str, wanted: &str, captions: &Captions) -> bool {
    if actual == wanted {
        return true;
    }
    if !wanted.contains('/') && !FILE_SUFFIXES.iter().any(|suffix| wanted.ends_with(*suffix)) {
        return false;
    }
    // Only file captions may carry a publishing worktree prefix.
    let path = actual.replace('\\', "/");
    let matches = |suffix: &str| {
        path.strip_suffix(suffix)
            .is_some_and(|prefix| prefix.is_empty() || prefix.ends_with('/'))
    };
    matches(wanted) || captions.get(wanted).is_some_and(|literal| matches(literal))
}

fn matching_tree(actual: &Value, expected: &Value, captions: &Captions) -> bool {
    let (Some(rows), Some(wanted)) = (actual.as_array(), expected.as_array()) else {
        return false;
    };
    rows.len() == wanted.len()
        && rows.iter().zip(wanted).all(|(a, b)| {
            let (Some([Value::String(label), value]), Some([Value::String(name), child])) = (
                a.as_array().map(Vec::as_slice),
                b.as_array().map(Vec::as_slice),
            ) else {
                return false;
            };
            matching_label(label, name, captions)
                && if child.is_array() {
                    matching_tree(value, child, captions)
                } else {
                    value == child
                }
        })
}

fn matches_trace(trace: &Value, expected: &Value, captions: &Captions) -> Result<bool> {
    // The dependency hash omits labels. Only a synthetic trace omits the tree.
    let Some(synthetic) = trace["synthetic"].as_bool() else {
        return Ok(false);
    };
    Ok(crate::policy::native_matches(
        trace["depHash"] == input_hash(expected)?,
        synthetic,
        trace["inputs"].as_array().is_some_and(Vec::is_empty),
        !synthetic && matching_tree(&trace["inputs"], expected, captions),
    ))
}

fn descriptor<'a>(value: &'a Value, suffix: &str) -> Option<&'a str> {
    value
        .as_str()?
        .strip_suffix(suffix)
        .filter(|s| valid_hash(s))
}

fn native_trace(s: &mut Session, path: &Path, compiler: bool) -> Result<Value> {
    let resolved = path
        .canonicalize()
        .map_err(|e| format!("{}: {e}", path.display()))?;
    if !resolved.starts_with(&s.root) {
        return Err(format!(
            "native program input outside prepared workspace: {}",
            path.display()
        )
        .into());
    }
    s.metadata(path, compiler)
}

pub(crate) fn verify(
    s: &mut Session,
    program: &str,
    module: &str,
    executable: &Path,
    imports: &[String],
    metadata: &Value,
) -> Result<()> {
    let response = s.query(json!(["native-config", program, imports]))?;
    if !response.is_object() {
        return Err("invalid native configuration".into());
    }
    let config: NativeConfig = serde_json::from_value(response)?;
    let target = executable.canonicalize()?;
    if config.root != module
        || !target.starts_with(&s.root)
        || !s
            .root
            .join(&config.file)
            .canonicalize()
            .is_ok_and(|file| file == target)
    {
        return Err(format!("unexpected executable target for {program}").into());
    }
    let [lean, platform, ..] = config.tail.as_slice() else {
        return Err(format!("incomplete native configuration for {program}").into());
    };
    // ReportWorkspace emits the executable root followed by the supplied
    // imports in order. A synthetic trace cannot attest to their names.
    let names = std::iter::once(module).chain(imports.iter().map(String::as_str));
    if !config.objects.iter().map(|obj| obj.0.as_str()).eq(names) {
        return Err(format!("unexpected native objects for {program}").into());
    }

    let mut captions = Captions::new();
    let mut objects = Vec::with_capacity(config.objects.len());
    for NativeObject(name, c_file, obj_file, args, args_hash) in &config.objects {
        let c = native_caption(&s.root, c_file, &mut captions)?;
        let obj = native_caption(&s.root, obj_file, &mut captions)?;
        let compiler_trace = s.olean(name)?.with_extension("trace");
        let compiler = native_trace(s, &compiler_trace, true)?;
        let c_hash = descriptor(&compiler["outputs"]["c"], ".c")
            .ok_or_else(|| format!("missing Lean C output descriptor for {name}"))?;
        let trace = s.root.join(format!("{obj}.trace"));
        let object = native_trace(s, &trace, false)?;
        let expected = json!([
            [format!("{name}:c"), [[c, c_hash], lean]],
            lean,
            [args, args_hash],
            platform
        ]);
        let matches = matches_trace(&object, &expected, &captions)?;
        let digest = descriptor(&object["outputs"], ".o")
            .filter(|_| matches)
            .ok_or_else(|| format!("stale native object trace for {name}"))?;
        objects.push(json!([obj, digest]));
    }
    let mut expected = vec![
        json!([
            format!("{module}:linkInfo"),
            [
                ["Module.moreLinkObjs", objects],
                ["Module.moreLinkLibs", NIL],
                config.link
            ]
        ]),
        json!(config.exe),
    ];
    expected.extend(config.tail.iter().map(|pair| json!(pair)));
    if !matches_trace(metadata, &Value::Array(expected), &captions)? {
        return Err(format!("stale native link trace for {module}").into());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn native_captions_keep_only_the_declared_literal_and_normalized_suffixes() -> Result<()> {
        let root = Path::new("/checkout");
        let mut captions = Captions::new();
        let literal = "tools/lean-inspector/../../.lake/build/Inspector.c.o.export";
        let name = native_caption(root, &root.join(literal), &mut captions)?;
        assert_eq!(name, ".lake/build/Inspector.c.o.export");
        for prefix in ["", "/publisher/tree/"] {
            for suffix in [name.as_str(), literal] {
                assert!(matching_label(
                    &format!("{prefix}{suffix}"),
                    &name,
                    &captions
                ));
            }
        }
        assert!(matching_label(
            r"C:\tree\.lake\build\Inspector.c.o.export",
            &name,
            &captions
        ));
        assert!(!matching_label(
            "other.lake/build/Inspector.c.o.export",
            &name,
            &captions
        ));
        assert!(!matching_label(
            "/tree/Inspector:linkInfo",
            "Inspector:linkInfo",
            &captions
        ));
        for path in ["tools/../../object.o", "/checkout2/object.o"] {
            assert!(native_caption(root, Path::new(path), &mut captions).is_err());
        }
        assert_eq!(
            native_caption(root, Path::new("build/A.c"), &mut captions)?,
            "build/A.c"
        );
        Ok(())
    }

    #[test]
    fn ordinary_inputs_require_labels_even_when_the_dependency_hash_matches() -> Result<()> {
        let captions = Captions::new();
        let expected = json!([[
            "Inspector:c",
            [["ir/Inspector.c", "0123456789abcdef"], ["Lean", NIL]]
        ]]);
        let mut trace =
            json!({"synthetic": false, "inputs": expected, "depHash": input_hash(&expected)?});
        assert!(matches_trace(&trace, &expected, &captions)?);
        trace["inputs"][0][1][0][0] = json!("ir/Other.c");
        assert_eq!(trace["depHash"], input_hash(&trace["inputs"])?);
        assert!(!matches_trace(&trace, &expected, &captions)?);
        trace["inputs"][0][1][0][0] = json!("/publisher/ir/Inspector.c");
        assert!(matches_trace(&trace, &expected, &captions)?);
        Ok(())
    }

    #[test]
    fn native_descriptors_bind_the_hash_to_the_artifact_kind() {
        for suffix in [".c", ".o"] {
            let valid = json!(format!("0123456789abcdef{suffix}"));
            assert_eq!(descriptor(&valid, suffix), Some("0123456789abcdef"));
            for invalid in [
                "0123456789abcdef.olean",
                "0123456789abcde",
                "0123456789abcdeF",
            ] {
                assert_eq!(
                    descriptor(&json!(format!("{invalid}{suffix}")), suffix),
                    None
                );
            }
            assert_eq!(descriptor(&valid, suffix), Some("0123456789abcdef"));
        }
        assert_eq!(descriptor(&json!("0123456789abcdef.c"), ".o"), None);
    }

    #[test]
    fn synthetic_link_requires_the_reconstructed_hash_and_empty_inputs() -> Result<()> {
        let captions = Captions::new();
        let expected = json!([["Inspector:linkInfo", [["Module.moreLinkLibs", NIL]]]]);
        let mut trace = json!({"synthetic": true, "inputs": [], "depHash": input_hash(&expected)?});
        assert!(matches_trace(&trace, &expected, &captions)?);
        let changed = json!([[
            "Inspector:linkInfo",
            [["Module.moreLinkLibs", "0000000000000000"]]
        ]]);
        assert!(!matches_trace(&trace, &changed, &captions)?);
        trace["inputs"] = expected.clone();
        assert!(!matches_trace(&trace, &expected, &captions)?);
        trace["inputs"] = json!([]);
        assert!(matches_trace(&trace, &expected, &captions)?);
        Ok(())
    }
}
