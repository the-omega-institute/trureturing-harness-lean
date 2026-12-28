//! Validate the three installed Lake overrides against the root Omega entry.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
use super::*;

#[cfg_attr(verus_keep_ghost, verus_spec(field => ensures
    has_version ==> field == "version",
    !has_version ==> field == "schemaVersion"
))]
fn schema_field(has_version: bool) -> &'static str {
    if has_version {
        "version"
    } else {
        "schemaVersion"
    }
}

#[cfg(not(verus_keep_ghost))]
const OVERRIDE: &str = ".lake/package-overrides.json";
#[cfg(not(verus_keep_ghost))]
const SCHEMA: &str = "unsupported Lake package override schema";
#[cfg(not(verus_keep_ghost))]
const MISMATCH: &str =
    "expected a single Git entry matching the root omegamath pin with inherited: true";

#[cfg(not(verus_keep_ghost))]
pub(super) fn check(root: &Path, pin: &Value) -> Result<()> {
    for workspace in [HOST, INSPECTOR, INTERFACE] {
        let relative = Path::new(workspace).join(OVERRIDE);
        let Some(text) = optional_text(&root.join(&relative))? else {
            return Err(format!("Missing {}. Run make install-tools", relative.display()).into());
        };
        if let Err(error) = validate(pin, &text) {
            // ValidateOmegaOverride reports the field error without the manifest prefix.
            let message = error.to_string();
            let reason = message
                .strip_prefix("REG-MANIFEST-INVALID: ")
                .unwrap_or(&message);
            return Err(format!(
                "Invalid {}: {reason}. Run make install-tools",
                relative.display()
            )
            .into());
        }
    }
    Ok(())
}

// System.Version.ToString(3) must round-trip the original spelling.
#[cfg(not(verus_keep_ghost))]
fn schema(value: &str) -> bool {
    let component = |s: &str| s.parse::<i32>().is_ok_and(|n| n >= 0 && n.to_string() == s);
    let Some((minor, build)) = value.strip_prefix("1.").and_then(|s| s.split_once('.')) else {
        return false;
    };
    component(minor) && component(build)
}

#[cfg(not(verus_keep_ghost))]
fn wrong_kind(expected: &str, value: &Value) -> Box<dyn std::error::Error> {
    let kind = match value {
        Value::Array(_) => "Array",
        Value::Bool(true) => "True",
        Value::Bool(false) => "False",
        Value::Null => "Null",
        Value::Number(_) => "Number",
        Value::String(_) => "String",
        Value::Object(_) => "Object",
    };
    format!("The requested operation requires an element of type '{expected}', but the target element has type '{kind}'.").into()
}

#[cfg(not(verus_keep_ghost))]
fn scope(row: &Value) -> Result<&str> {
    match row.get("scope") {
        None => Ok(""),
        Some(Value::String(value)) => Ok(value),
        Some(Value::Null) => Err("scope must be a string".into()),
        Some(value) => Err(wrong_kind("String", value)),
    }
}

#[cfg(not(verus_keep_ghost))]
fn validate(pin: &Value, text: &str) -> Result<()> {
    let manifest: Value = serde_json::from_str(text)?;
    if !manifest.is_object() {
        return Err(wrong_kind("Object", &manifest));
    }
    let field = schema_field(manifest.get("version").is_some());
    if !schema(string(&manifest, field)?) {
        return Err(SCHEMA.into());
    }
    let rows = manifest["packages"]
        .as_array()
        .ok_or("packages must be an array")?;
    for row in rows {
        if !row.is_object() {
            return Err(wrong_kind("Object", row));
        }
        if !matches!(string(row, "type")?, "git" | "path") {
            return Err("unknown package type".into());
        }
    }
    let [row] = rows.as_slice() else {
        return Err(MISMATCH.into());
    };
    if row["type"] != "git"
        || git_entry(row)? != git_entry(pin)?
        || scope(row)? != scope(pin)?
        || row["inherited"] != true
    {
        return Err(MISMATCH.into());
    }
    Ok(())
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;

    fn pin() -> Value {
        json!({
            "name":OMEGA, "type":"git", "url":"https://example.invalid/omega",
            "rev":"a".repeat(40), "inputRev":"v1", "subDir":null,
            "configFile":"lakefile.toml", "manifestFile":null, "inherited":true
        })
    }

    fn manifest(row: &Value) -> Value {
        json!({"version":"1.1.0", "packages":[row]})
    }

    fn error(root: &Value, wire: &Value) -> String {
        validate(root, &wire.to_string()).unwrap_err().to_string()
    }

    #[test]
    fn first_missing_or_invalid_workspace_stops_the_check() -> Result<()> {
        let temp = tempfile::tempdir()?;
        let root = temp.path();
        let pin = pin();
        for workspace in [HOST, INSPECTOR, INTERFACE] {
            let relative = format!("{workspace}/{OVERRIDE}");
            let file = root.join(&relative);
            assert_eq!(
                check(root, &pin).unwrap_err().to_string(),
                format!("Missing {relative}. Run make install-tools")
            );
            fs::create_dir_all(file.parent().unwrap())?;
            fs::write(&file, r#"{"version":"1.0.0","packages":[{}]}"#)?;
            assert_eq!(
                check(root, &pin).unwrap_err().to_string(),
                format!(
                    "Invalid {relative}: type must be a nonempty string. Run make install-tools"
                )
            );
            fs::write(file, format!("\u{feff}{}", manifest(&pin)))?;
        }
        check(root, &pin)
    }

    #[test]
    fn version_precedes_schema_version_and_requires_three_canonical_components() -> Result<()> {
        let pin = pin();
        let mut wire = json!({"schemaVersion":"1.0.2147483647", "packages":[pin]});
        validate(&pin, &wire.to_string())?;
        for version in [
            "0.1.0",
            "2.0.0",
            "1.1",
            "1.0.0.0",
            "1.01.0",
            "1.0.2147483648",
            "1.-1.0",
        ] {
            wire["version"] = json!(version);
            assert_eq!(error(&pin, &wire), SCHEMA);
        }
        wire["version"] = Value::Null;
        assert_eq!(
            error(&pin, &wire),
            "REG-MANIFEST-INVALID: version must be a nonempty string"
        );
        wire["version"] = json!("1.2.3");
        wire["schemaVersion"] = Value::Null;
        validate(&pin, &wire.to_string())
    }

    #[test]
    fn compares_all_git_fields_before_scope_and_inheritance() -> Result<()> {
        let mut root = pin();
        root["inherited"] = json!(false);
        let mut row = pin();
        row["scope"] = json!("");
        validate(&root, &manifest(&row).to_string())?;
        row["scope"] = json!("org");
        assert_eq!(error(&root, &manifest(&row)), MISMATCH);
        root["scope"] = json!("org");
        validate(&root, &manifest(&row).to_string())?;
        for inherited in [json!(false), json!("true"), json!(1), Value::Null] {
            row["inherited"] = inherited;
            assert_eq!(error(&root, &manifest(&row)), MISMATCH);
        }
        row["scope"] = Value::Null;
        assert_eq!(error(&root, &manifest(&row)), "scope must be a string");
        for key in [
            "name",
            "url",
            "rev",
            "inputRev",
            "subDir",
            "configFile",
            "manifestFile",
        ] {
            let mut changed = row.clone();
            changed[key] = json!("different");
            assert_eq!(error(&root, &manifest(&changed)), MISMATCH, "{key}");
        }
        Ok(())
    }

    #[test]
    fn validates_package_types_before_count_and_requires_nullable_fields() {
        let root = pin();
        let mut wire = manifest(&root);
        wire["packages"] = json!([root, {"type":"unknown"}]);
        assert_eq!(error(&root, &wire), "unknown package type");
        wire["packages"] = json!([null]);
        assert_eq!(
            error(&root, &wire),
            "The requested operation requires an element of type 'Object', but the target element has type 'Null'."
        );
        for rows in [json!([]), json!([root, root]), json!([{"type":"path"}])] {
            wire["packages"] = rows;
            assert_eq!(error(&root, &wire), MISMATCH);
        }
        for field in ["inputRev", "subDir", "manifestFile"] {
            let mut row = root.clone();
            row.as_object_mut().unwrap().remove(field);
            assert_eq!(
                error(&root, &manifest(&row)),
                format!("REG-MANIFEST-INVALID: missing {field}")
            );
        }
    }
}
