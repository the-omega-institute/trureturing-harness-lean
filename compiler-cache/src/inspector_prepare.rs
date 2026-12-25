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

#[cfg_attr(verus_keep_ghost, verus_spec(available => ensures
    available == (runtime_config || self_contained)
))]
fn managed_layout(runtime_config: bool, self_contained: bool) -> bool {
    runtime_config || self_contained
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
    type Modules = BTreeMap<String, Value>;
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

    pub(crate) fn optional(name: &str) -> Option<PathBuf> {
        env::var_os(name)
            .filter(|v| !v.is_empty())
            .map(PathBuf::from)
    }

    fn emit(path: &Path, name: &str, context: &str, success: Option<bool>) -> io::Result<()> {
        use io::Write;
        let mut file = fs::OpenOptions::new()
            .append(true)
            .create(true)
            .open(path)?;
        // Match Python's time.monotonic_ns on each report worker platform.
        #[cfg(target_os = "macos")]
        let clock = libc::CLOCK_UPTIME_RAW;
        #[cfg(not(target_os = "macos"))]
        let clock = libc::CLOCK_MONOTONIC;
        let mut now = libc::timespec {
            tv_sec: 0,
            tv_nsec: 0,
        };
        // SAFETY: now is writable for the duration of the call.
        if unsafe { libc::clock_gettime(clock, &mut now) } != 0 {
            return Err(io::Error::last_os_error());
        }
        let ms = now.tv_sec * 1000 + now.tv_nsec / 1_000_000;
        let boundary = if success.is_some() { "finish" } else { "start" };
        let result = success
            .map(|ok| format!(", \"success\": {ok}"))
            .unwrap_or_default();
        let event = format!(
            "{{\"phase\": \"{name}\", \"boundary\": \"{boundary}\", \"monotonic_ms\": {ms}{context}{result}}}\n"
        );
        file.write_all(event.as_bytes())
    }

    fn phase<T>(path: Option<&Path>, name: &str, work: impl FnOnce() -> Result<T>) -> Result<T> {
        phase_with(path, name, "", work)
    }

    pub(crate) fn phase_with<T>(
        path: Option<&Path>,
        name: &str,
        context: &str,
        work: impl FnOnce() -> Result<T>,
    ) -> Result<T> {
        use io::Write;
        let record = |success| {
            let Some(path) = path else { return };
            if let Err(error) = emit(path, name, context, success) {
                let _ = writeln!(
                    io::stderr(),
                    "LEAN_INSPECTOR_DIAGNOSTIC_UNAVAILABLE native phases: {}",
                    io_message(&error, path)
                );
            }
        };
        record(None);
        let result = work();
        record(Some(result.is_ok()));
        result
    }

    // Keep the original CLI diagnostic while the worker can still recover OS details.
    #[derive(Debug)]
    pub(crate) struct FileError {
        pub error: io::Error,
        pub path: Option<PathBuf>,
        pub target: Option<PathBuf>,
        diagnostic: Option<String>,
    }

    impl FileError {
        pub(crate) fn at(error: io::Error, path: &Path) -> Self {
            Self {
                error,
                path: Some(path.to_owned()),
                target: None,
                diagnostic: None,
            }
        }

        pub(crate) fn stream(error: io::Error, diagnostic: String) -> Self {
            Self {
                error,
                path: None,
                target: None,
                diagnostic: Some(diagnostic),
            }
        }

        pub(crate) fn reading(error: io::Error, path: &Path) -> Self {
            let diagnostic = Some(io_message(&error, path));
            Self {
                diagnostic,
                ..Self::at(error, path)
            }
        }
    }

    impl std::fmt::Display for FileError {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            match &self.diagnostic {
                Some(message) => f.write_str(message),
                None => std::fmt::Display::fmt(&self.error, f),
            }
        }
    }

    impl std::error::Error for FileError {
        fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
            Some(&self.error)
        }
    }

    pub(crate) fn io_message(error: &io::Error, path: &Path) -> String {
        match error.raw_os_error() {
            Some(n) => {
                let s = error.to_string();
                let reason = s.split(" (os error ").next().unwrap_or(&s);
                format!("[Errno {n}] {reason}: '{}'", path.display())
            }
            None => error.to_string(),
        }
    }

    pub(crate) fn read_json(bytes: &[u8]) -> Result<Value> {
        crate::sparse_manifest::runtime::decode(bytes).map_err(|error| {
            let message = error.to_string();
            if let Some((field, _)) = message.rsplit_once(": duplicate JSON field at line ") {
                return format!("duplicate JSON field: {field}").into();
            }
            if let Some((_, position)) = message.split_once("EOF while parsing an object at line ") {
                if let Some((line, column)) = position.split_once(" column ") {
                    if let Ok(column) = column.parse::<usize>() {
                        return format!("Expecting property name enclosed in double quotes: line {line} column {} (char {})",column+1,bytes.len()).into();
                    }
                }
            }
            error
        })
    }

    fn scoped(modules: &Modules, scope: &Value) -> Result<Modules> {
        let mut selected = Modules::new();
        for row in scope
            .get("modules")
            .ok_or("'modules'")?
            .as_array()
            .ok_or("invalid scoped report membership")?
        {
            let name = row
                .get("module")
                .ok_or("'module'")?
                .as_str()
                .ok_or("invalid scoped report membership")?;
            let path = row.get("source_path").ok_or("'source_path'")?;
            selected.insert(name.to_owned(), path.clone());
        }
        if selected.is_empty()
            || selected
                .iter()
                .any(|(name, path)| modules.get(name).unwrap_or(&Value::Null) != path)
        {
            return Err("invalid scoped report membership".into());
        }
        Ok(selected)
    }

    fn digest(root: &Path, relative: &str) -> Result<String> {
        if relative.trim() != relative
            || relative.contains(['?', '\\'])
            || !relative.bytes().all(|b| matches!(b, 32..=126))
            || relative
                .split('/')
                .any(|part| matches!(part, "" | "." | ".."))
        {
            return Err(
                format!("lean-report-inputs.json: path: unsafe path pattern '{relative}'").into(),
            );
        }
        let mut path = root.to_path_buf();
        for part in relative.split('/') {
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
        let paths: BTreeSet<_> = modules.values().filter_map(Value::as_str).collect();
        let has_null = modules.values().any(Value::is_null);
        let mut by_path = BTreeMap::new();
        for row in input.as_array().ok_or("utility input must be an array")? {
            if scoped && !row.is_object() {
                let kind = match row {
                    Value::Null => "NoneType",
                    Value::Array(_) => "list",
                    Value::String(_) => "str",
                    Value::Bool(_) => "bool",
                    Value::Number(n) if n.is_f64() => "float",
                    _ => "int",
                };
                return Err(format!("'{kind}' object has no attribute 'get'").into());
            }
            let module = row["modulePath"].as_str();
            if !include_obligation(
                scoped,
                module.is_some_and(|p| paths.contains(p))
                    || has_null && row["modulePath"].is_null(),
            ) {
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

    pub(crate) fn canonical(value: &Value) -> String {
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
            let utilities: Vec<_> = path
                .as_str()
                .and_then(|p| rows.get(p))
                .into_iter()
                .copied()
                .collect();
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
        let parent = path.parent().ok_or("missing parent")?;
        fs::create_dir_all(parent).map_err(|e| io_message(&e, parent))?;
        if path.try_exists()? && read(path)? == bytes {
            return Ok(());
        }
        let mut name = path.as_os_str().to_owned();
        name.push(".tmp");
        fs::write(&name, bytes).map_err(|e| io_message(&e, Path::new(&name)))?;
        fs::rename(name, path)?;
        Ok(())
    }

    fn read(path: &Path) -> Result<Vec<u8>> {
        Ok(fs::read(path).map_err(|e| io_message(&e, path))?)
    }

    // This checks the image header only. It does not verify managed code.
    fn assembly(path: &Path) -> Result<()> {
        use io::{Read, Seek};
        let mut file = fs::File::open(path).map_err(|e| io_message(&e, path))?;
        let mut header = [0u8; 64];
        let mut signature = [0u8; 4];
        if file.read_exact(&mut header).is_err()
            || !header.starts_with(b"MZ")
            || file
                .seek(io::SeekFrom::Start(
                    u32::from_le_bytes(header[60..].try_into()?) as u64,
                ))
                .is_err()
            || file.read_exact(&mut signature).is_err()
            || signature != *b"PE\0\0"
        {
            return Err(format!(
                "Bad IL format. The format of the file '{}' is invalid.",
                path.display()
            )
            .into());
        }
        Ok(())
    }

    fn legacy_source(root: &Path, producer: Option<&Path>) -> Result<()> {
        let dll = match producer {
            Some(path) => path.canonicalize().map_err(|e| io_message(&e, path))?,
            None => {
                let project = root.join("tools/StrataLint.Lean/StrataLint.Lean.csproj");
                if !project.is_file() {
                    return Err(format!(
                        "The provided file path does not exist: {}.",
                        project.display()
                    )
                    .into());
                }
                root.join("tools/StrataLint.Lean/bin/Release/net10.0/StrataLint.Lean.dll")
            }
        };
        let config = dll.with_extension("runtimeconfig.json");
        let policy = dll.with_file_name(format!(
            "{}hostpolicy.{}",
            env::consts::DLL_PREFIX,
            env::consts::DLL_EXTENSION
        ));
        let configured = if config.is_file() {
            let runtime: Value = serde_json::from_slice(&read(&config)?)?;
            runtime["runtimeOptions"]["framework"].is_object()
                || runtime["runtimeOptions"]["frameworks"].is_array()
        } else {
            false
        };
        if !managed_layout(configured, policy.is_file()) {
            return Err(format!(
                "{} was not found and {} is unavailable",
                config.display(),
                policy.display()
            )
            .into());
        }
        assembly(&dll)?;
        // #226 can run without deps.json and unrelated report libraries.
        for dependency in [
            "StrataLint.Engine.dll",
            "StrataLint.Engineering.dll",
            "StrataLint.Runtime.dll",
            "Trureturing.Truth.dll",
        ] {
            assembly(&dll.with_file_name(dependency))?;
        }
        Ok(())
    }

    fn utility_source(root: &Path, producer: Option<&Path>) -> Result<Vec<u8>> {
        legacy_source(root, producer)?;
        match crate::inspector_utility::runtime::obligations() {
            Ok(text) => Ok(text.into_bytes()),
            Err(error) => {
                crate::inspector_utility::runtime::diagnostic(error.as_ref());
                Err("lean-utility-input returned non-zero exit status 2.".into())
            }
        }
    }

    fn prepare(args: &[std::ffi::OsString], log: Option<&Path>) -> Result<()> {
        let root = match args {
            [root] => Path::new(root),
            [] => return Err("prepare() missing 1 required positional argument: 'root'".into()),
            _ => {
                return Err(format!(
                    "prepare() takes 1 positional argument but {} were given",
                    args.len()
                )
                .into());
            }
        };
        // Git and the selection reader use the repository root. Paths supplied
        // through the environment refer to the launch directory.
        let caller = env::current_dir()?;
        env::set_current_dir(root).map_err(|e| io_message(&e, root))?;
        let root = env::current_dir()?;
        let (modules, configs, scoped) = phase(log, "native-input-selection", || {
            let (registered, configs) = crate::report_selection::runtime::inspector_inputs()?;
            let mut modules: Modules = registered
                .into_iter()
                .map(|(name, path)| (name, Value::String(path)))
                .collect();
            let scope = optional("STRATALINT_INSPECTOR_SCOPE_FILE");
            if let Some(path) = &scope {
                modules = scoped(&modules, &read_json(&read(&caller.join(path))?)?)?;
            }
            Ok((modules, configs, scope.is_some()))
        })?;
        let producer = optional("STRATALINT_LEAN_PRODUCER_DLL");
        if let Some(producer) = &producer {
            if !producer.is_absolute() || !producer.is_file() {
                return Err("candidate Lean producer must be an existing absolute path".into());
            }
        }
        let bytes = phase(log, "native-utility-input", || {
            let supplied = optional("STRATALINT_INSPECTOR_UTILITY_INPUT");
            if supplied_input(scoped, supplied.is_some()) {
                read(&caller.join(supplied.unwrap()))
            } else {
                utility_source(&root, producer.as_deref())
            }
        })?;
        phase(log, "native-input-files", || {
            let input = read_json(&bytes)?;
            let valid = validate(&root, &modules, scoped, &input)?;
            let state = root.join(".lake/build/lean-inspector");
            publish(&state.join("report-format"), FORMAT)?;
            let bytes = records(&modules, &configs, &valid)?;
            publish(&state.join("module-inputs.json"), bytes.as_bytes())
        })
    }

    pub(crate) fn run(args: &[std::ffi::OsString]) -> ExitCode {
        let path =
            optional("STRATALINT_INSPECTOR_PHASES").map(|p| std::path::absolute(&p).unwrap_or(p));
        let log = path.as_deref();
        match phase(log, "native-prepare", || {
            phase(log, "native-inputs", || prepare(args, log))
        }) {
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
        fn legacy_layout_follows_links_and_needs_the_reader_dependencies() -> Result<()> {
            let root = env::temp_dir().join(format!("inspector-{}", uuid::Uuid::new_v4()));
            let package = root.join("managed");
            fs::create_dir_all(&package)?;
            let dll = package.join("StrataLint.Lean.dll");
            let link = root.join("alias.dll");
            std::os::unix::fs::symlink(&dll, &link)?;
            let mut header = [0u8; 68];
            header[..2].copy_from_slice(b"MZ");
            header[60] = 64;
            header[64..].copy_from_slice(b"PE\0\0");
            let config = dll.with_extension("runtimeconfig.json");
            fs::write(
                &config,
                br#"{"runtimeOptions":{"framework":{"name":"Microsoft.NETCore.App"}}}"#,
            )?;
            for file in [
                "StrataLint.Lean.dll",
                "StrataLint.Runtime.dll",
                "StrataLint.Engineering.dll",
                "Trureturing.Truth.dll",
            ] {
                fs::write(package.join(file), header)?;
            }
            let check = || legacy_source(&root, Some(&link));
            assert!(
                check()
                    .unwrap_err()
                    .to_string()
                    .contains("StrataLint.Engine.dll")
            );
            fs::write(package.join("StrataLint.Engine.dll"), header)?;
            check()?;
            fs::write(&config, b"{")?;
            assert!(check().is_err());
            fs::write(&dll, b"bad")?;
            assert!(assembly(&dll).is_err());
            let project = root.join("tools/StrataLint.Lean");
            fs::create_dir_all(&project)?;
            fs::write(project.join("StrataLint.Lean.csproj"), b"<Project />")?;
            assert!(legacy_source(&root, None).is_err());
            fs::remove_dir_all(root)?;
            Ok(())
        }

        #[test]
        fn utility_source_does_not_replace_a_missing_legacy_producer() -> Result<()> {
            let root = env::temp_dir().join(format!("inspector-{}", uuid::Uuid::new_v4()));
            assert!(
                utility_source(&root, None)
                    .unwrap_err()
                    .to_string()
                    .contains("StrataLint.Lean.csproj")
            );
            assert!(
                utility_source(&root, Some(&root.join("Engine.dll")))
                    .unwrap_err()
                    .to_string()
                    .contains("Engine.dll")
            );
            assert!(managed_layout(false, true));
            assert!(managed_layout(true, false));
            Ok(())
        }

        #[test]
        fn scope_uses_the_last_declaration_before_membership_checks() -> Result<()> {
            let modules = Modules::from([("A".to_owned(), json!("A.lean"))]);
            let selected = scoped(
                &modules,
                &json!({"modules":[
                    {"module":"A","source_path":null}, {"module":"A","source_path":"A.lean"},
                    {"module":"Unknown","source_path":null}
                ]}),
            )?;
            assert_eq!(selected["A"], "A.lean");
            assert_eq!(selected["Unknown"], Value::Null);
            assert!(validate(Path::new("."), &modules, true, &json!([null])).is_err());
            assert!(
                digest(Path::new("."), "Sample/?.lean")
                    .unwrap_err()
                    .to_string()
                    .contains("unsafe path pattern")
            );
            Ok(())
        }

        #[test]
        fn input_keys_are_unique_before_scope_filtering() -> Result<()> {
            let bytes = br#"[{"claimGid":"a","claim\u0047id":"b"}]"#;
            assert_eq!(
                read_json(bytes).unwrap_err().to_string(),
                "duplicate JSON field: claimGid"
            );
            let scope = br#"{"modules":[],"modules":[]}"#;
            assert_eq!(
                read_json(scope).unwrap_err().to_string(),
                "duplicate JSON field: modules"
            );
            assert_eq!(read_json(b"\xef\xbb\xbf[]")?, json!([]));
            Ok(())
        }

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
            let modules = Modules::from([("A".to_owned(), json!("A.lean"))]);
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
            let modules = Modules::from([("A".to_owned(), json!("A.lean"))]);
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
