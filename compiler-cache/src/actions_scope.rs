//! Local import closure for a nonempty Actions shard restore request.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(roots => ensures
    roots.0 == !packaged,
    roots.1 == (!packaged && !bound),
))]
fn git_inspectors(packaged: bool, bound: bool) -> (bool, bool) {
    (!packaged, !packaged && !bound)
}

// An unknown explicit target is an error. Imports outside the workspace are leaves.
#[cfg_attr(verus_keep_ghost, verus_spec(step => ensures
    step.0 == (explicit && !local),
    step.1 == (local && !seen),
    !(step.0 && step.1),
))]
fn visit(explicit: bool, local: bool, seen: bool) -> (bool, bool) {
    (explicit && !local, local && !seen)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::{git_inspectors, visit};
    pub(crate) use crate::actions_identity::runtime::quoted;
    use crate::actions_identity::runtime::{
        file_error, interface_binding, inventory_directory, inventory_path, run, run_with_paths,
    };
    use flate2::read::GzDecoder;
    use serde_json::Value;
    use sha2::{Digest, Sha256};
    use std::collections::{BTreeMap, BTreeSet};
    use std::ffi::{OsStr, OsString};
    use std::fs::{self, File};
    use std::io::{self, Seek, Write};
    use std::os::unix::ffi::OsStrExt;
    use std::path::{Component, Path, PathBuf};
    use std::process::Command;
    use toml::Value as Toml;

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    const INSPECTOR: &str = "tools/lean-inspector";
    const REG: &str = "tools/lean-inspector-reg";
    const INTERFACE: &str = "tools/lean-inspector-interface";

    fn config(root: &Path, dir: &str) -> Result<toml::Table> {
        let path = root.join(dir).join("lakefile.toml");
        let text = fs::read_to_string(&path).map_err(|e| file_error(path.as_os_str(), e))?;
        Ok(toml::from_str(&text)?)
    }

    fn reg_type(value: &Toml) -> &'static str {
        match value {
            Toml::String(_) => "str",
            Toml::Integer(_) => "int",
            Toml::Boolean(_) => "bool",
            Toml::Float(_) => "float",
            Toml::Array(_) => "list",
            Toml::Table(_) => "dict",
            Toml::Datetime(d) if d.date.is_none() => "datetime.time",
            Toml::Datetime(d) if d.time.is_none() => "datetime.date",
            Toml::Datetime(_) => "datetime.datetime",
        }
    }

    // String characters and table keys are already strings. Only arrays
    // can yield elements that fail concatenation or insertion into the set.
    fn reg_items(value: &Toml, unpack: bool) -> Result<&[Toml]> {
        match value {
            Toml::Array(items) => Ok(items),
            Toml::String(_) | Toml::Table(_) => Ok(&[]),
            _ if unpack => Err(format!(
                "TypeError: Value after * must be an iterable, not {}",
                reg_type(value)
            )
            .into()),
            _ => Err(format!("TypeError: '{}' object is not iterable", reg_type(value)).into()),
        }
    }

    fn reg_pattern(value: &Toml) -> Result<()> {
        if matches!(value, Toml::Array(_) | Toml::Table(_)) {
            return Err(format!("TypeError: unhashable type: '{}'", reg_type(value)).into());
        }
        Ok(())
    }

    // The original list expands globs first, then appends ".*" to every
    // root before inserting any patterns into the set.
    fn library_patterns(row: &toml::Table) -> Result<()> {
        let globs = row.get("globs").map(|v| reg_items(v, true)).transpose()?;
        let roots = match row.get("roots") {
            Some(value) => reg_items(value, globs.is_none())?,
            None => std::slice::from_ref(row.get("name").ok_or("KeyError: 'name'")?),
        };
        for name in roots {
            if matches!(name, Toml::Array(_)) {
                return Err(r#"TypeError: can only concatenate list (not "str") to list"#.into());
            }
            if !matches!(name, Toml::String(_)) {
                return Err(format!(
                    "TypeError: unsupported operand type(s) for +: '{}' and 'str'",
                    reg_type(name)
                )
                .into());
            }
        }
        globs.unwrap_or_default().iter().try_for_each(reg_pattern)
    }

    // Only the errors from the Reg glob pass affect the header query.
    fn reg_declarations(root: &Path) -> Result<()> {
        let table = config(root, REG)?;
        for key in ["lean_lib", "lean_exe"] {
            let Some(rows) = table.get(key) else {
                continue;
            };
            let rows = match rows {
                Toml::String(s) if !s.is_empty() => return Err(reg_row_error(key, "str").into()),
                Toml::Table(t) if !t.is_empty() => return Err(reg_row_error(key, "str").into()),
                _ => reg_items(rows, false)?,
            };
            for row in rows {
                let row = row
                    .as_table()
                    .ok_or_else(|| reg_row_error(key, reg_type(row)))?;
                if key == "lean_lib" {
                    library_patterns(row)?;
                } else {
                    // The default argument to get("root", exe["name"]) is eager.
                    let name = row.get("name").ok_or("KeyError: 'name'")?;
                    reg_pattern(row.get("root").unwrap_or(name))?;
                }
            }
        }
        Ok(())
    }

    fn reg_row_error(key: &str, kind: &str) -> String {
        match (key, kind) {
            ("lean_exe", _) => format!("AttributeError: '{kind}' object has no attribute 'get'"),
            (_, "str") => "TypeError: string indices must be integers, not 'str'".into(),
            (_, "list") => "TypeError: list indices must be integers or slices, not str".into(),
            _ => format!("TypeError: argument of type '{kind}' is not iterable"),
        }
    }

    fn package(root: &Path, dir: &str) -> Result<()> {
        let table = config(root, dir)?;
        let build = match table.get("buildDir") {
            Some(v) => v.as_str().ok_or("invalid Lake buildDir")?,
            None => ".lake/build",
        };
        let mut path = PathBuf::new();
        for part in Path::new(dir).join(build).components() {
            match part {
                Component::CurDir => {}
                Component::ParentDir if path.file_name().is_some() => {
                    path.pop();
                }
                _ => path.push(part),
            }
        }
        table.get("name").ok_or("KeyError: 'name'")?;
        if !path.starts_with(".lake/build") {
            return Err(format!(
                "ValueError: '{}' is not in the subpath of '.lake/build'",
                path.display()
            )
            .into());
        }
        Ok(())
    }

    fn lean_file(path: &Path) -> bool {
        path.extension().is_some_and(|s| s == "lean")
            && path.file_name().is_some_and(|s| s != "lakefile.lean")
    }

    fn digest(mut input: impl io::Read) -> Result<String> {
        let mut hash = Sha256::new();
        io::copy(&mut input, &mut hash)?;
        Ok(format!("{:x}", hash.finalize()))
    }

    fn release_sources(
        root: &Path,
        pin: &Path,
        bound: bool,
        paths: &mut BTreeSet<OsString>,
    ) -> Result<()> {
        let release: Value = serde_json::from_slice(&fs::read(pin)?)?;
        let sha = release
            .get("sha256")
            .ok_or("KeyError: 'sha256'")?
            .as_str()
            .filter(|s| {
                s.len() == 64
                    && s.bytes()
                        .all(|c| c.is_ascii_hexdigit() && !c.is_ascii_uppercase())
            })
            .ok_or("ValueError: invalid tools release digest")?;
        let archive_path = root.join(format!("build/tools-releases/{sha}.tar.gz"));
        let mut file =
            File::open(&archive_path).map_err(|e| file_error(archive_path.as_os_str(), e))?;
        if digest(&file)? != sha {
            return Err("ValueError: tools release archive differs from its pin".into());
        }
        file.rewind()?;
        let mut archive = tar::Archive::new(GzDecoder::new(file));
        for entry in archive.entries()? {
            let entry = entry?;
            let name = entry.path()?.into_owned();
            let source = normalized(&name);
            if !(source.starts_with(INSPECTOR) || (!bound && source.starts_with(INTERFACE)))
                || !lean_file(&source)
            {
                continue;
            }
            let installed = root.join(&source);
            if !entry.header().entry_type().is_file()
                || source.components().any(|part| part == Component::ParentDir)
                || installed.is_symlink()
                || !installed.is_file()
            {
                return Err(format!(
                    "ValueError: invalid installed Lean source: {}",
                    source.display()
                )
                .into());
            }
            let actual = File::open(installed)?;
            if digest(entry)? != digest(actual)? {
                return Err(format!(
                    "ValueError: installed Lean source differs from its pin: {}",
                    source.display()
                )
                .into());
            }
            paths.insert(name.into_os_string());
        }
        Ok(())
    }

    fn normalized(path: &Path) -> PathBuf {
        path.components()
            .filter(|p| *p != Component::CurDir)
            .collect()
    }

    fn source_query(
        root: &Path,
        packaged: bool,
        bound: bool,
    ) -> (Command, &'static [&'static str]) {
        let (inspector, bundled) = git_inspectors(packaged, bound);
        let mut git = Command::new("git");
        git.current_dir(root)
            .args([
                "ls-files",
                "-z",
                "--cached",
                "--others",
                "--exclude-standard",
                "--",
            ])
            .args(["D5", "Reg", "src", "Trureturing.lean"]);
        if inspector {
            git.arg(INSPECTOR);
        }
        if bundled {
            git.arg(INTERFACE);
        }
        (git, &[INSPECTOR, INTERFACE])
    }

    // names.update(binding["sources"]) consumes dictionary keys. Iterating
    // a string contributes only single characters, none with a .lean suffix.
    fn inventory_sources(
        data: &Value,
        escaped: bool,
        paths: &mut BTreeSet<OsString>,
    ) -> Result<()> {
        let mut insert = |name: &str| {
            if let Some(path) = inventory_path(name, escaped) {
                paths.insert(path.into_os_string());
            }
        };
        let kind = |v: &Value| match v {
            Value::Bool(_) => "bool",
            Value::Null => "NoneType",
            Value::Number(n) if n.is_f64() => "float",
            Value::Number(_) => "int",
            Value::Array(_) => "list",
            Value::Object(_) => "dict",
            Value::String(_) => "str",
        };
        match data.get("sources").ok_or("KeyError: 'sources'")? {
            Value::Object(fields) => fields.keys().for_each(|name| insert(name)),
            Value::String(_) => {}
            Value::Array(items) => {
                // All insertions precede sorting. The Git set includes a
                // string even when stdout is empty (the trailing NUL field).
                let mut invalid = None;
                for item in items {
                    match item {
                        Value::String(name) => insert(name),
                        Value::Array(_) | Value::Object(_) => {
                            return Err(
                                format!("TypeError: unhashable type: '{}'", kind(item)).into()
                            );
                        }
                        _ => {
                            invalid.get_or_insert(kind(item));
                        }
                    }
                }
                if let Some(ty) = invalid {
                    return Err(format!(
                        "TypeError: '<' not supported between instances of '{ty}' and 'str'"
                    )
                    .into());
                }
            }
            other => {
                return Err(format!("TypeError: '{}' object is not iterable", kind(other)).into());
            }
        }
        Ok(())
    }

    fn sources(root: &Path, log: &mut Vec<u8>) -> Result<(Option<PathBuf>, BTreeSet<OsString>)> {
        reg_declarations(root)?;
        let binding = interface_binding(root, log)?;
        let interface = if let Some((data, escaped)) = &binding {
            let source = inventory_directory(data, "source_dir")?;
            inventory_directory(data, "build")?;
            inventory_path(source, *escaped).as_deref().map(normalized)
        } else {
            Some(PathBuf::from(INTERFACE))
        };
        for dir in ["", "Reg", REG] {
            package(root, dir)?;
        }
        if binding.is_none() {
            package(root, INTERFACE)?;
        }
        let pin = root.join("Meta/tools-release.json");
        let packaged = pin.is_file();
        let (mut git, path_args) = source_query(root, packaged, binding.is_some());
        // Python sorts raw path strings, not path components or module names.
        let mut paths: BTreeSet<_> = run_with_paths(log, &mut git, path_args)?
            .split(|&b| b == 0)
            .filter(|s| !s.is_empty())
            .map(|s| std::ffi::OsStr::from_bytes(s).to_owned())
            .collect();
        if packaged {
            release_sources(root, &pin, binding.is_some(), &mut paths)?;
        }
        if let Some((data, escaped)) = binding {
            inventory_sources(&data, escaped, &mut paths)?;
        }
        Ok((interface, paths))
    }

    fn module_name(source: &Path, interface: Option<&Path>) -> Result<String> {
        let relative = source
            .strip_prefix(INSPECTOR)
            .ok()
            .or_else(|| source.strip_prefix(interface?).ok())
            .or_else(|| source.strip_prefix("src").ok())
            .unwrap_or(source);
        Ok(relative
            .with_extension("")
            .to_str()
            .ok_or("non-UTF-8 Lean source")?
            .replace('/', "."))
    }

    fn modules(
        root: &Path,
        interface: Option<&Path>,
        paths: BTreeSet<OsString>,
    ) -> Result<(Vec<String>, Vec<u8>)> {
        let mut names = Vec::new();
        let mut input = Vec::new();
        let mut seen = BTreeSet::new();
        for raw in paths {
            let path = normalized(Path::new(&raw));
            if !lean_file(&path) || !root.join(&path).is_file() {
                continue;
            }
            let name = module_name(&path, interface)?;
            if !seen.insert(name.clone()) {
                return Err(format!("ValueError: ambiguous module ownership: {name}").into());
            }
            names.push(name);
            input.extend_from_slice(path.as_os_str().as_bytes());
            input.push(b'\n');
        }
        Ok((names, input))
    }

    fn headers(root: &Path, input: &[u8], log: &mut Vec<u8>) -> Result<Value> {
        let mut command = Command::new("lean");
        command.current_dir(root).args(["--deps-json", "--stdin"]);
        #[cfg(test)]
        if let Some(reply) = crate::actions_identity::runtime::mock_output(&command, input) {
            let output = reply.map_err(|e| file_error(command.get_program(), e))?;
            log.extend_from_slice(&output.stderr);
            if !output.status.success() {
                return Err(crate::actions_identity::runtime::command_error(
                    &command,
                    output.status,
                    &[],
                )
                .into());
            }
            return Ok(serde_json::from_slice(&output.stdout)?);
        }
        let (reader, mut writer) = io::pipe()?;
        let bytes = std::thread::scope(|scope| -> Result<Vec<u8>> {
            let send = scope.spawn(move || writer.write_all(input));
            // Drop the command's copy of the reader before joining the writer,
            // including when Lean exits without consuming the entire input.
            let bytes = run(log, command.stdin(reader))?;
            drop(command);
            if let Err(e) = send.join().map_err(|_| "Lean input writer failed")? {
                if e.kind() != io::ErrorKind::BrokenPipe {
                    return Err(e.into());
                }
            }
            Ok(bytes)
        })?;
        Ok(serde_json::from_slice(&bytes)?)
    }

    // Python represents undecodable Unix argument bytes as surrogate escapes.
    fn select(
        names: &[String],
        headers: &Value,
        requested: &[OsString],
    ) -> Result<BTreeSet<String>> {
        let readings = headers["imports"].as_array().ok_or("KeyError: 'imports'")?;
        let mut graph = BTreeMap::new();
        // zip(strict=True) validates each paired header before detecting a length mismatch.
        for (name, header) in names.iter().zip(readings) {
            let errors = header["errors"].as_array().ok_or("KeyError: 'errors'")?;
            if !errors.is_empty() {
                let messages = errors
                    .iter()
                    .map(|e| {
                        e.as_str()
                            .map(|s| quoted(OsStr::new(s)))
                            .unwrap_or_else(|| e.to_string())
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                return Err(format!(
                    "ValueError: invalid Lean module header for {name}: [{messages}]"
                )
                .into());
            }
            let result = header.get("result").ok_or("KeyError: 'result'")?;
            let imports = result["imports"].as_array().ok_or("KeyError: 'imports'")?;
            let mut edges = Vec::with_capacity(imports.len());
            for item in imports {
                edges.push(item["module"].as_str().ok_or("KeyError: 'module'")?);
            }
            graph.insert(name.as_str(), edges);
        }
        if readings.len() < names.len() {
            return Err("ValueError: zip() argument 2 is shorter than argument 1".into());
        }
        if readings.len() > names.len() {
            return Err("ValueError: zip() argument 2 is longer than argument 1".into());
        }
        let mut pending: Vec<_> = requested.iter().map(|s| (s.as_os_str(), true)).collect();
        let mut included = BTreeSet::new();
        while let Some((name, explicit)) = pending.pop() {
            let Some(name) = name.to_str() else {
                return Err(format!("KeyError: {}", quoted(name)).into());
            };
            let edges = graph.get(name);
            let (unknown, expand) = visit(explicit, edges.is_some(), included.contains(name));
            if unknown {
                return Err(format!("KeyError: {}", quoted(OsStr::new(name))).into());
            }
            if expand {
                included.insert(name.to_owned());
                pending.extend(edges.into_iter().flatten().map(|&s| (OsStr::new(s), false)));
            }
        }
        Ok(included)
    }

    pub(crate) fn closure(
        root: &Path,
        requested: &[OsString],
        log: &mut Vec<u8>,
    ) -> Result<BTreeSet<String>> {
        let (interface, paths) = sources(root, log)?;
        let (names, input) = modules(root, interface.as_deref(), paths)?;
        let readings = headers(root, &input, log)?;
        select(&names, &readings, requested)
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use serde_json::json;

        #[test]
        fn bound_sources_update_the_git_set_before_sorting() -> Result<()> {
            let mut paths = BTreeSet::new();
            for v in [json!(""), json!("ignore.lean"), json!({}), json!([])] {
                inventory_sources(&json!({"sources":v}), false, &mut paths)?;
            }
            assert!(paths.is_empty());
            for (v, reason) in [
                (json!({}), "KeyError: 'sources'"),
                (
                    json!({"sources":null}),
                    "TypeError: 'NoneType' object is not iterable",
                ),
                (
                    json!({"sources":false}),
                    "TypeError: 'bool' object is not iterable",
                ),
                (
                    json!({"sources":3}),
                    "TypeError: 'int' object is not iterable",
                ),
                (
                    json!({"sources":[null, [], {}]}),
                    "TypeError: unhashable type: 'list'",
                ),
                (
                    json!({"sources":[3, {}, []]}),
                    "TypeError: unhashable type: 'dict'",
                ),
                (
                    json!({"sources":[null]}),
                    "TypeError: '<' not supported between instances of 'NoneType' and 'str'",
                ),
            ] {
                assert_eq!(
                    inventory_sources(&v, false, &mut paths)
                        .unwrap_err()
                        .to_string(),
                    reason
                );
            }
            let v = json!({"sources":{"bound/Foo.lean":["ignored.lean"], "bound/Bar.lean":false}});
            inventory_sources(&v, false, &mut paths)?;
            inventory_sources(&json!({"sources":["bound/Foo.lean"]}), false, &mut paths)?;
            assert_eq!(
                paths,
                BTreeSet::from([
                    OsString::from("bound/Foo.lean"),
                    OsString::from("bound/Bar.lean")
                ])
            );
            Ok(())
        }

        #[test]
        fn reg_globs_fail_before_source_discovery_and_recover() -> Result<()> {
            let root = std::env::temp_dir().join(format!("scope-{}", uuid::Uuid::new_v4()));
            fs::create_dir_all(root.join(REG))?;
            let file = root.join(REG).join("lakefile.toml");
            let unpack = "TypeError: Value after * must be an iterable, not int";
            for (input, expected) in [
                ("[[lean_lib]]\nname='A'\nglobs=1", unpack),
                ("lean_lib=[{globs=1}]", unpack),
                (
                    "lean_lib=[{name='A',globs=1,roots=[false]}]\nlean_exe=[{}]",
                    unpack,
                ),
                ("lean_lib=[{roots=1}]", unpack),
                (
                    "lean_lib=[{roots=1,globs=[]}]",
                    "TypeError: 'int' object is not iterable",
                ),
                (
                    "lean_lib=[{roots=[false],globs=[[1]]}]",
                    "TypeError: unsupported operand type(s) for +: 'bool' and 'str'",
                ),
                (
                    "lean_lib=[{name=1}]",
                    "TypeError: unsupported operand type(s) for +: 'int' and 'str'",
                ),
                (
                    "lean_lib=[{globs=[[1]],roots=[]}]",
                    "TypeError: unhashable type: 'list'",
                ),
                ("lean_lib=[{globs=[]}]", "KeyError: 'name'"),
                (
                    "lean_lib=[77]",
                    "TypeError: argument of type 'int' is not iterable",
                ),
                (
                    "lean_lib=[{roots=[[]]}]",
                    r#"TypeError: can only concatenate list (not "str") to list"#,
                ),
                (
                    "lean_exe=[1]",
                    "AttributeError: 'int' object has no attribute 'get'",
                ),
                ("lean_exe=[{root='A'}]", "KeyError: 'name'"),
                (
                    "lean_exe=[{name='A',root={}}]",
                    "TypeError: unhashable type: 'dict'",
                ),
            ] {
                fs::write(&file, input)?;
                let mut log = Vec::new();
                assert_eq!(
                    sources(&root, &mut log).unwrap_err().to_string(),
                    expected,
                    "{input}"
                );
                assert!(log.is_empty());
            }
            for valid in [
                "lean_lib=[{roots='A',globs={a=1}},{roots=[],globs=[1]}]\nlean_exe=[{name=[],root='D'}]",
                "lean_lib=[{roots=['A'],globs=['A.+']},{name='B'}]\nlean_exe=[{name='C',root='D'}]",
            ] {
                fs::write(&file, valid)?;
                reg_declarations(&root)?;
            }
            fs::remove_dir_all(root)?;
            Ok(())
        }

        #[test]
        fn ls_files_keeps_only_inspector_arguments_as_paths() -> Result<()> {
            // Run this Rust test as the failing Git stand-in, with the real
            // ls-files arguments after the test harness option delimiter.
            if std::env::args_os().any(|a| a == "mock-ls-files") {
                eprintln!("git rejected");
                std::process::exit(8);
            }
            let (_, test) = concat!(
                module_path!(),
                "::ls_files_keeps_only_inspector_arguments_as_paths"
            )
            .split_once("::")
            .unwrap();
            let root = Path::new("workspace with spaces");
            for (packaged, bound, suffix) in [
                (
                    false,
                    false,
                    ", PosixPath('tools/lean-inspector'), PosixPath('tools/lean-inspector-interface')",
                ),
                (false, true, ", PosixPath('tools/lean-inspector')"),
                (true, false, ""),
                (true, true, ""),
            ] {
                let (git, paths) = source_query(root, packaged, bound);
                assert_eq!(git.get_current_dir(), Some(root));
                assert_eq!(git.get_program(), "git");
                let mut mock = Command::new(std::env::current_exe()?);
                mock.args(["--exact", test, "--nocapture", "--", "mock-ls-files"])
                    .args(git.get_args());
                let mut log = Vec::new();
                let error = {
                    let _child = crate::TEST_PROCESS.write().unwrap();
                    run_with_paths(&mut log, &mut mock, paths).unwrap_err()
                };
                assert_eq!(log, b"git rejected\n");
                let program = quoted(mock.get_program());
                let expected = format!(
                    "subprocess.CalledProcessError: Command '[{program}, '--exact', '{test}', '--nocapture', '--', 'mock-ls-files', \
                    'ls-files', '-z', '--cached', '--others', '--exclude-standard', '--', \
                    'D5', 'Reg', 'src', 'Trureturing.lean'{suffix}]' returned non-zero exit status 8."
                );
                assert_eq!(error.to_string(), expected);
            }
            Ok(())
        }

        #[test]
        fn inspector_sources_depend_on_pin_and_binding() {
            assert_eq!(git_inspectors(false, false), (true, true));
            assert_eq!(git_inspectors(false, true), (true, false));
            assert_eq!(git_inspectors(true, false), (false, false));
            assert_eq!(git_inspectors(true, true), (false, false));
            let interface = Path::new("src/RegInterface");
            for (file, expected) in [
                ("src/RegInterface/Bridge.lean", "Bridge"),
                ("tools/lean-inspector/Root/Test.lean", "Root.Test"),
                ("Reg/Items.lean", "Reg.Items"),
                ("src/Local.lean", "Local"),
            ] {
                assert_eq!(
                    module_name(Path::new(file), Some(interface)).unwrap(),
                    expected
                );
            }
        }

        #[test]
        fn bound_interface_skips_bundled_sources_only() -> Result<()> {
            use flate2::{Compression, write::GzEncoder};

            let root = std::env::temp_dir().join(format!("scope-{}", uuid::Uuid::new_v4()));
            fs::create_dir(&root)?;
            let inspector = "tools/lean-inspector/Main.lean";
            let interface = "tools/lean-inspector-interface/Bridge.lean";
            let mut bundle = tar::Builder::new(GzEncoder::new(Vec::new(), Compression::fast()));
            for name in [inspector, interface] {
                let file = root.join(name);
                fs::create_dir_all(file.parent().unwrap())?;
                fs::write(&file, "import Init\n")?;
                bundle.append_path_with_name(file, name)?;
            }
            let bytes = bundle.into_inner()?.finish()?;
            let sha = digest(&bytes[..])?;
            let releases = root.join("build/tools-releases");
            fs::create_dir_all(&releases)?;
            fs::write(releases.join(format!("{sha}.tar.gz")), bytes)?;
            let pin = root.join("pin.json");
            fs::write(&pin, json!({"sha256": sha}).to_string())?;
            fs::write(root.join(interface), "changed")?;
            let mut paths = BTreeSet::new();
            release_sources(&root, &pin, true, &mut paths)?;
            assert_eq!(paths, BTreeSet::from([OsString::from(inspector)]));
            assert_eq!(
                release_sources(&root, &pin, false, &mut paths)
                    .unwrap_err()
                    .to_string(),
                format!("ValueError: installed Lean source differs from its pin: {interface}")
            );
            fs::remove_dir_all(root)?;
            Ok(())
        }

        #[test]
        fn query_preserves_raw_path_order_and_checks_ownership() -> Result<()> {
            let root = std::env::temp_dir().join(format!("scope-{}", uuid::Uuid::new_v4()));
            fs::create_dir(&root)?;
            let interface = Path::new(INTERFACE);
            let mut paths = BTreeSet::new();
            for file in [
                "D5/A/B.lean",
                "D5/A.lean",
                "D5/lakefile.lean",
                "src/First.lean",
                "Reg/Z.lean",
            ] {
                let path = root.join(file);
                fs::create_dir_all(path.parent().unwrap())?;
                fs::write(path, "")?;
                paths.insert(OsString::from(file));
            }
            paths.insert("D5/Deleted.lean".into());
            let (names, input) = modules(&root, Some(interface), paths.clone())?;
            assert_eq!(names, ["D5.A", "D5.A.B", "Reg.Z", "First"]);
            assert_eq!(
                input,
                b"D5/A.lean\nD5/A/B.lean\nReg/Z.lean\nsrc/First.lean\n"
            );
            fs::write(root.join("D5/A.B.lean"), "")?;
            paths.insert("D5/A.B.lean".into());
            assert_eq!(
                modules(&root, Some(interface), paths)
                    .unwrap_err()
                    .to_string(),
                "ValueError: ambiguous module ownership: D5.A.B"
            );
            fs::remove_dir_all(root)?;
            Ok(())
        }

        #[test]
        fn only_explicit_unknowns_fail_and_cycles_terminate() {
            let names = ["Root".into(), "Child".into(), "Other".into()];
            let headers = json!({"imports": [
                {"errors": [], "result": {"imports": [
                    {"module": "Init"}, {"module": "Child"}, {"module": "Child"}
                ]}},
                {"errors": [], "result": {"imports": [{"module": "Root"}]}},
                {"errors": [], "result": {"imports": []}}
            ]});
            assert_eq!(
                select(&names, &headers, &["Root".into(), "Root".into()]).unwrap(),
                BTreeSet::from(["Root".to_owned(), "Child".to_owned()])
            );
            assert_eq!(
                select(
                    &names,
                    &headers,
                    &["Missing".into(), "Init".into(), "Root".into()]
                )
                .unwrap_err()
                .to_string(),
                "KeyError: 'Init'"
            );
        }

        #[test]
        fn invalid_target_bytes_cannot_select_a_replacement_character_module() {
            let target = OsStr::from_bytes(b"D5.A\xff");
            let headers = json!({"imports": [{"errors": [], "result": {"imports": []}}]});
            let error = select(&["D5.A\u{fffd}".into()], &headers, &[target.into()]).unwrap_err();
            assert_eq!(error.to_string(), r"KeyError: 'D5.A\udcff'");
        }

        #[test]
        fn paired_header_errors_precede_count_and_target_errors() {
            let names = ["Other".into(), "Target".into()];
            let error = |headers| {
                select(&names, &headers, &["Unknown".into()])
                    .unwrap_err()
                    .to_string()
            };
            assert_eq!(
                error(json!({"imports": [{"errors": ["can't parse", "line\n2"]}]})),
                r#"ValueError: invalid Lean module header for Other: ["can't parse", 'line\n2']"#
            );
            let good = json!({"errors": [], "result": {"imports": []}});
            assert_eq!(
                error(json!({"imports": [good]})),
                "ValueError: zip() argument 2 is shorter than argument 1"
            );
            assert_eq!(
                error(json!({"imports": [good, good, {}]})),
                "ValueError: zip() argument 2 is longer than argument 1"
            );
        }
    }
}
