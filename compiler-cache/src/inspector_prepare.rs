//! Inspector input files consumed by the Lake report facets.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(load => ensures
    load == (scoped && supplied)
))]
fn supplied_input(scoped: bool, supplied: bool) -> bool {
    scoped && supplied
}

#[cfg_attr(verus_keep_ghost, verus_spec(take => ensures
    take == (!scoped || selected)
))]
fn include_obligation(scoped: bool, selected: bool) -> bool {
    !scoped || selected
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::{
        collections::{BTreeMap, BTreeSet},
        env, fs, io,
        path::{Path, PathBuf},
        process::ExitCode,
    };
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    type Modules = BTreeMap<String, String>;
    const FORMAT: &[u8] = b"stratalint-raw-lean-report-v4\n";
    const KEYS: [&str; 9] = [
        "modulePath",
        "claimGid",
        "claimModule",
        "claimSelector",
        "claimSourcePath",
        "claimSourceSha256",
        "resultGid",
        "resultModule",
        "resultSelector",
    ];

    fn optional(name: &str) -> Option<PathBuf> {
        env::var_os(name)
            .filter(|v| !v.is_empty())
            .map(PathBuf::from)
    }

    fn scoped(modules: &Modules, scope: &Value) -> Result<Modules> {
        let mut selected = Modules::new();
        for row in scope["modules"]
            .as_array()
            .ok_or("invalid scoped report membership")?
        {
            let name = row["module"]
                .as_str()
                .ok_or("invalid scoped report membership")?;
            let path = row["source_path"]
                .as_str()
                .ok_or("invalid scoped report membership")?;
            selected.insert(name.to_owned(), path.to_owned());
        }
        if selected.is_empty()
            || selected
                .iter()
                .any(|(name, path)| modules.get(name) != Some(path))
        {
            return Err("invalid scoped report membership".into());
        }
        Ok(selected)
    }

    fn digest(root: &Path, relative: &str) -> Result<String> {
        let mut path = root.to_path_buf();
        for part in relative.split('/') {
            if matches!(part, "" | "." | "..") || part.contains('\\') {
                return Err(format!("invalid path {relative}").into());
            }
            path.push(part);
            if path.is_symlink() {
                return Err(
                    format!("lean-report-inputs.json: {relative}: registered input must not traverse a symlink").into(),
                );
            }
        }
        if !path.is_file() {
            return Err(format!(
                "lean-report-inputs.json: {relative}: required registered file is absent or not a regular file"
            )
            .into());
        }
        let mut hash = Sha256::new();
        io::copy(&mut fs::File::open(path)?, &mut hash)?;
        Ok(format!("sha256:{:x}", hash.finalize()))
    }

    fn validate<'a>(
        root: &Path,
        modules: &Modules,
        scoped: bool,
        input: &'a Value,
    ) -> Result<BTreeMap<&'a str, &'a Value>> {
        let paths: BTreeSet<_> = modules.values().map(String::as_str).collect();
        let mut by_path = BTreeMap::new();
        for row in input.as_array().ok_or("utility input must be an array")? {
            let module = row["modulePath"].as_str();
            if !include_obligation(scoped, module.is_some_and(|p| paths.contains(p))) {
                continue;
            }
            let fields = row
                .as_object()
                .ok_or("authoritative utility input has unexpected fields")?;
            if fields.len() != KEYS.len() || KEYS.iter().any(|k| !fields.contains_key(*k)) {
                return Err("authoritative utility input has unexpected fields".into());
            }
            if fields
                .values()
                .any(|v| !v.as_str().is_some_and(|s| !s.is_empty()))
            {
                return Err("incomplete utility input".into());
            }
            let path = module.expect("checked utility strings");
            if by_path.contains_key(path) {
                return Err("duplicate utility obligation".into());
            }
            if row["claimSourceSha256"] != digest(root, row["claimSourcePath"].as_str().unwrap())? {
                return Err("stale authoritative claim source".into());
            }
            by_path.insert(path, row);
        }
        Ok(by_path)
    }

    fn canonical(value: &Value) -> String {
        fn write(value: &Value, out: &mut String) {
            match value {
                Value::Array(values) => {
                    out.push('[');
                    for (n, value) in values.iter().enumerate() {
                        if n > 0 {
                            out.push_str(", ");
                        }
                        write(value, out);
                    }
                    out.push(']');
                }
                Value::Object(values) => {
                    out.push('{');
                    let mut rows: Vec<_> = values.iter().collect();
                    rows.sort_by_key(|(k, _)| *k);
                    for (n, (k, v)) in rows.into_iter().enumerate() {
                        if n > 0 {
                            out.push_str(", ");
                        }
                        write(&json!(k), out);
                        out.push_str(": ");
                        write(v, out);
                    }
                    out.push('}');
                }
                _ => {
                    for c in value.to_string().chars() {
                        if c.len_utf16() == 1 {
                            out.push(c);
                        } else {
                            for w in c.encode_utf16(&mut [0; 2]) {
                                out.push_str(&format!("\\u{w:04X}"));
                            }
                        }
                    }
                }
            }
        }
        let mut out = String::new();
        write(value, &mut out);
        out.push('\n');
        out
    }

    fn records(
        modules: &Modules,
        configs: &[String],
        rows: &BTreeMap<&str, &Value>,
    ) -> Result<String> {
        let mut encoded = BTreeMap::new();
        for (name, path) in modules {
            let utilities: Vec<_> = rows.get(path.as_str()).into_iter().copied().collect();
            let claims: Vec<_> = utilities.iter().map(|v| &v["claimModule"]).collect();
            let item = json!({"utilities":utilities,"claims":claims,"source_path":path});
            let record = canonical(&item);
            if let Some((index, byte)) = record.bytes().enumerate().find(|(_, b)| !b.is_ascii()) {
                return Err(format!("'ascii' codec can't decode byte 0x{byte:02x} in position {index}: ordinal not in range(128)").into());
            }
            encoded.insert(name, record);
        }
        Ok(canonical(
            &json!({"modules":modules.keys().collect::<Vec<_>>(),"configs":configs,"records":encoded}),
        ))
    }

    fn publish(path: &Path, bytes: &[u8]) -> Result<()> {
        fs::create_dir_all(path.parent().ok_or("missing parent")?)?;
        if path.try_exists()? && fs::read(path)? == bytes {
            return Ok(());
        }
        let mut name = path.as_os_str().to_owned();
        name.push(".tmp");
        fs::write(&name, bytes)?;
        fs::rename(name, path)?;
        Ok(())
    }

    fn prepare() -> Result<()> {
        let root = env::current_dir()?;
        let (mut modules, configs) = crate::report_selection::runtime::inspector_inputs()?;
        let scope = optional("STRATALINT_INSPECTOR_SCOPE_FILE");
        if let Some(path) = &scope {
            modules = scoped(&modules, &serde_json::from_slice(&fs::read(path)?)?)?;
        }
        if let Some(producer) = optional("STRATALINT_LEAN_PRODUCER_DLL") {
            if !producer.is_absolute() || !producer.is_file() {
                return Err("candidate Lean producer must be an existing absolute path".into());
            }
        }
        let supplied = optional("STRATALINT_INSPECTOR_UTILITY_INPUT");
        let input = if supplied_input(scope.is_some(), supplied.is_some()) {
            serde_json::from_slice(&fs::read(supplied.unwrap())?)?
        } else {
            serde_json::from_str(&crate::inspector_utility::runtime::obligations()?)?
        };
        let valid = validate(&root, &modules, scope.is_some(), &input)?;
        let state = root.join(".lake/build/lean-inspector");
        publish(&state.join("report-format"), FORMAT)?;
        let bytes = records(&modules, &configs, &valid)?;
        publish(&state.join("module-inputs.json"), bytes.as_bytes())
    }

    pub(crate) fn run() -> ExitCode {
        match prepare() {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("lean-inspector-native: {error}");
                ExitCode::FAILURE
            }
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use std::os::unix::fs::MetadataExt;

        #[test]
        fn publication_does_not_modify_a_restored_hard_link() -> Result<()> {
            let dir = env::temp_dir().join(format!("inspector-{}", uuid::Uuid::new_v4()));
            fs::create_dir(&dir)?;
            let path = dir.join("module-inputs.json");
            let original = dir.join("original");
            fs::write(&original, b"original")?;
            fs::hard_link(&original, &path)?;
            let inode = fs::metadata(&original)?.ino();
            publish(&path, b"original")?;
            assert_eq!(fs::metadata(&path)?.ino(), inode);
            publish(&path, b"updated")?;
            assert_ne!(fs::metadata(&path)?.ino(), inode);
            assert_eq!(fs::read(&original)?, b"original");
            assert_eq!(fs::read(&path)?, b"updated");
            assert!(!dir.join("module-inputs.json.tmp").exists());
            fs::remove_dir_all(dir)?;
            Ok(())
        }

        #[test]
        fn scope_is_checked_before_selecting_authoritative_rows() -> Result<()> {
            let modules = Modules::from([("A".to_owned(), "A.lean".to_owned())]);
            assert!(scoped(&modules, &json!({"modules":[]})).is_err());
            assert!(
                scoped(
                    &modules,
                    &json!({"modules":[{"module":"A","source_path":"B.lean"}]})
                )
                .is_err()
            );
            let stale = json!([{"modulePath":"ignored.lean"}]);
            assert!(validate(Path::new("."), &modules, true, &stale)?.is_empty());
            assert!(validate(Path::new("."), &modules, false, &stale).is_err());
            assert!(!supplied_input(false, true));
            assert!(supplied_input(true, true));
            assert!(!supplied_input(true, false));
            Ok(())
        }

        #[test]
        fn config_paths_preserve_manifest_order_and_nested_record_newline() -> Result<()> {
            let modules = Modules::from([("A".to_owned(), "A.lean".to_owned())]);
            let bytes = records(&modules, &["z".into(), "a".into()], &BTreeMap::new())?;
            let value: Value = serde_json::from_str(&bytes)?;
            assert_eq!(value["configs"], json!(["z", "a"]));
            assert_eq!(
                value["records"]["A"],
                "{\"claims\": [], \"source_path\": \"A.lean\", \"utilities\": []}\n"
            );
            assert!(bytes.ends_with('\n'));
            Ok(())
        }
    }
}
