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
    use crate::actions_identity::runtime::{interface_binding, run};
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

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    const INSPECTOR: &str = "tools/lean-inspector";
    const REG: &str = "tools/lean-inspector-reg";
    const INTERFACE: &str = "tools/lean-inspector-interface";

    fn config(root: &Path, dir: &str) -> Result<toml::Table> {
        let path = root.join(dir).join("lakefile.toml");
        let text = fs::read_to_string(&path).map_err(|e| format!("{e}: '{}'", path.display()))?;
        Ok(toml::from_str(&text)?)
    }

    // The Reg glob pass precedes interface discovery. Ownership only changes
    // package/build metadata, which is not part of the header query.
    fn reg_declarations(root: &Path) -> Result<()> {
        let table = config(root, REG)?;
        for key in ["lean_lib", "lean_exe"] {
            let Some(rows) = table.get(key) else {
                continue;
            };
            for row in rows.as_array().ok_or("invalid Reg declarations")? {
                if key == "lean_lib" && row.get("roots").is_some() {
                    for item in row["roots"].as_array().ok_or("invalid Reg roots")? {
                        item.as_str().ok_or("invalid Reg root")?;
                    }
                } else {
                    row.get("name").ok_or("KeyError: 'name'")?;
                }
            }
        }
        Ok(())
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
                "'{}' is not in the subpath of '.lake/build'",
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
            .ok_or("invalid tools release digest")?;
        let mut file = File::open(root.join(format!("build/tools-releases/{sha}.tar.gz")))?;
        if digest(&file)? != sha {
            return Err("tools release archive differs from its pin".into());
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
                return Err(format!("invalid installed Lean source: {}", source.display()).into());
            }
            let actual = File::open(installed)?;
            if digest(entry)? != digest(actual)? {
                return Err(format!(
                    "installed Lean source differs from its pin: {}",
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

    fn sources(root: &Path, log: &mut Vec<u8>) -> Result<(PathBuf, BTreeSet<OsString>)> {
        reg_declarations(root)?;
        let binding = interface_binding(root, log)?;
        let interface = if let Some(data) = &binding {
            let source = data["source_dir"]
                .as_str()
                .ok_or("KeyError: 'source_dir'")?;
            data["build"].as_str().ok_or("KeyError: 'build'")?;
            normalized(Path::new(source))
        } else {
            PathBuf::from(INTERFACE)
        };
        for dir in ["", "Reg", REG] {
            package(root, dir)?;
        }
        if binding.is_none() {
            package(root, INTERFACE)?;
        }
        let pin = root.join("Meta/tools-release.json");
        let packaged = pin.is_file();
        let (inspector, bundled) = git_inspectors(packaged, binding.is_some());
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
        // Python sorts raw path strings, not path components or module names.
        let mut paths: BTreeSet<_> = run(log, &mut git)?
            .split(|&b| b == 0)
            .filter(|s| !s.is_empty())
            .map(|s| std::ffi::OsStr::from_bytes(s).to_owned())
            .collect();
        if packaged {
            release_sources(root, &pin, binding.is_some(), &mut paths)?;
        }
        if let Some(data) = binding {
            for source in data["sources"].as_array().ok_or("KeyError: 'sources'")? {
                paths.insert(source.as_str().ok_or("invalid Reg source path")?.into());
            }
        }
        Ok((interface, paths))
    }

    fn module_name(source: &Path, interface: &Path) -> Result<String> {
        let relative = source
            .strip_prefix(INSPECTOR)
            .or_else(|_| source.strip_prefix(interface))
            .or_else(|_| source.strip_prefix("src"))
            .unwrap_or(source);
        Ok(relative
            .with_extension("")
            .to_str()
            .ok_or("non-UTF-8 Lean source")?
            .replace('/', "."))
    }

    fn modules(
        root: &Path,
        interface: &Path,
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
                return Err(format!("ambiguous module ownership: {name}").into());
            }
            names.push(name);
            input.extend_from_slice(path.as_os_str().as_bytes());
            input.push(b'\n');
        }
        Ok((names, input))
    }

    fn headers(root: &Path, input: &[u8], log: &mut Vec<u8>) -> Result<Value> {
        let (reader, mut writer) = io::pipe()?;
        let bytes = std::thread::scope(|scope| -> Result<Vec<u8>> {
            let send = scope.spawn(move || writer.write_all(input));
            // Drop the command's copy of the reader before joining the writer,
            // including when Lean exits without consuming the entire input.
            let bytes = run(
                log,
                Command::new("lean")
                    .current_dir(root)
                    .args(["--deps-json", "--stdin"])
                    .stdin(reader),
            )?;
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
    pub(crate) fn quoted(text: &OsStr) -> String {
        use std::fmt::Write;
        use unicode_general_category::{GeneralCategory::*, get_general_category};

        let bytes = text.as_bytes();
        let quote = if bytes.contains(&b'\'') && !bytes.contains(&b'"') {
            '"'
        } else {
            '\''
        };
        let mut result = String::from(quote);
        for chunk in bytes.utf8_chunks() {
            for c in chunk.valid().chars() {
                match c {
                    '\n' => result.push_str("\\n"),
                    '\r' => result.push_str("\\r"),
                    '\t' => result.push_str("\\t"),
                    '\\' => result.push_str("\\\\"),
                    _ if c == quote => {
                        result.push('\\');
                        result.push(c);
                    }
                    _ if c != ' '
                        && matches!(
                            get_general_category(c),
                            Control
                                | Format
                                | Unassigned
                                | PrivateUse
                                | LineSeparator
                                | ParagraphSeparator
                                | SpaceSeparator
                        ) =>
                    {
                        let n = c as u32;
                        if n <= 0xff {
                            write!(result, "\\x{n:02x}").unwrap();
                        } else if n <= 0xffff {
                            write!(result, "\\u{n:04x}").unwrap();
                        } else {
                            write!(result, "\\U{n:08x}").unwrap();
                        }
                    }
                    _ => result.push(c),
                }
            }
            for byte in chunk.invalid() {
                write!(result, "\\udc{byte:02x}").unwrap();
            }
        }
        result.push(quote);
        result
    }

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
                return Err(format!("invalid Lean module header for {name}: [{messages}]").into());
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
            return Err("zip() argument 2 is shorter than argument 1".into());
        }
        if readings.len() > names.len() {
            return Err("zip() argument 2 is longer than argument 1".into());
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
        let (names, input) = modules(root, &interface, paths)?;
        let readings = headers(root, &input, log)?;
        select(&names, &readings, requested)
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use serde_json::json;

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
                assert_eq!(module_name(Path::new(file), interface).unwrap(), expected);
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
                format!("installed Lean source differs from its pin: {interface}")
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
            let (names, input) = modules(&root, interface, paths.clone())?;
            assert_eq!(names, ["D5.A", "D5.A.B", "Reg.Z", "First"]);
            assert_eq!(
                input,
                b"D5/A.lean\nD5/A/B.lean\nReg/Z.lean\nsrc/First.lean\n"
            );
            fs::write(root.join("D5/A.B.lean"), "")?;
            paths.insert("D5/A.B.lean".into());
            assert_eq!(
                modules(&root, interface, paths).unwrap_err().to_string(),
                "ambiguous module ownership: D5.A.B"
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
                r#"invalid Lean module header for Other: ["can't parse", 'line\n2']"#
            );
            let good = json!({"errors": [], "result": {"imports": []}});
            assert_eq!(
                error(json!({"imports": [good]})),
                "zip() argument 2 is shorter than argument 1"
            );
            assert_eq!(
                error(json!({"imports": [good, good, {}]})),
                "zip() argument 2 is longer than argument 1"
            );
        }
    }
}
