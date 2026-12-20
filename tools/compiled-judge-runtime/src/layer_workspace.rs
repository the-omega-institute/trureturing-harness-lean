//! Installed workspace observations for compiler layer builds and verification.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(required => ensures
    required == (complete && lean && !under_src)
))]
fn required_source(complete: bool, lean: bool, under_src: bool) -> bool {
    complete && lean && !under_src
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == ((same && !children_only) || (descendant && (subtree || children_only)))
))]
fn matches_glob(same: bool, descendant: bool, subtree: bool, children_only: bool) -> bool {
    (same && !children_only) || (descendant && (subtree || children_only))
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::{matches_glob, required_source};
    use crate::layer_graph::runtime::{checked, checked_text};
    use serde::Deserialize;
    use serde_json::{json, Value};
    use sha2::{Digest, Sha256};
    use std::collections::{BTreeMap, BTreeSet};
    use std::ffi::{OsStr, OsString};
    use std::os::unix::ffi::OsStrExt;
    use std::path::{Component, Path, PathBuf};
    use std::process::Command;
    use std::{env, fs};

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    const INSPECTOR: &str = "tools/lean-inspector";
    const REG_INSPECTOR: &str = "tools/lean-inspector-reg";
    const INTERFACE: &str = "tools/lean-inspector-interface";

    // pathlib removes redundant separators and "." without resolving links.
    fn normalized(path: &Path) -> PathBuf {
        path.components()
            .filter(|part| *part != Component::CurDir)
            .collect()
    }

    fn interface_binding(root: &Path) -> Result<Option<Value>> {
        let default = root.join(".config/mise/conf.d");
        let profile = "reg-interface.toml";
        if !default.join(profile).is_file() {
            return Ok(None);
        }
        let binary = match env::var_os("TRURETURING_INTERFACE_INVENTORY").filter(|s| !s.is_empty())
        {
            Some(path) => path,
            None => {
                let dir = env::var_os("TRURETURING_REG_CONFIG_DIR")
                    .filter(|s| !s.is_empty())
                    .map(|path| root.join(path))
                    .unwrap_or(default);
                // Path.resolve(strict=False) leaves missing paths for mise to handle.
                let dir = dir.canonicalize().unwrap_or(dir);
                let out = checked_text(
                    Command::new("mise")
                        .arg("-C")
                        .arg(&dir)
                        .args([
                            "which",
                            "trureturing-interface-inventory",
                            "--tool",
                            "http:trureturing-interface-inventory",
                        ])
                        .env("MISE_OVERRIDE_CONFIG_FILENAMES", profile)
                        .env("MISE_CEILING_PATHS", dir.parent().unwrap_or(&dir)),
                )?;
                OsString::from(std::str::from_utf8(&out)?.trim_end_matches(['\r', '\n']))
            }
        };
        Ok(serde_json::from_slice(&checked(
            Command::new(binary).arg(root),
        )?)?)
    }

    #[derive(Deserialize)]
    struct Interface {
        source_dir: PathBuf,
        build: PathBuf,
        sources: Vec<PathBuf>,
    }

    #[derive(Deserialize)]
    struct Library {
        name: Option<String>,
        roots: Option<Vec<String>>,
        globs: Option<Vec<String>>,
    }

    #[derive(Deserialize)]
    struct Executable {
        name: String,
        root: Option<String>,
    }

    #[derive(Deserialize)]
    struct Package {
        name: String,
        #[serde(rename = "buildDir")]
        build: Option<PathBuf>,
    }

    #[derive(Deserialize)]
    struct Inspector {
        #[serde(flatten)]
        package: Package,
        #[serde(default)]
        lean_lib: Vec<Library>,
        #[serde(default)]
        lean_exe: Vec<Executable>,
    }

    impl Package {
        fn load(root: &Path, directory: &str) -> Result<Self> {
            Ok(toml::from_str(&fs::read_to_string(
                root.join(directory).join("lakefile.toml"),
            )?)?)
        }

        fn output(&self, directory: &str) -> Result<(&str, PathBuf)> {
            let build = self.build.as_deref().unwrap_or(Path::new(".lake/build"));
            let mut normalized = PathBuf::new();
            for part in Path::new(directory).join(build).components() {
                match part {
                    Component::CurDir => {}
                    Component::Normal(name) => normalized.push(name),
                    Component::ParentDir if normalized.pop() => {}
                    _ => return Err("invalid package build directory".into()),
                }
            }
            let relative = normalized.strip_prefix(".lake/build")?;
            Ok((
                &self.name,
                if relative.as_os_str().is_empty() {
                    ".".into()
                } else {
                    relative.to_owned()
                },
            ))
        }
    }

    impl Inspector {
        fn patterns(&self) -> Result<Vec<String>> {
            let mut patterns = Vec::new();
            for lib in &self.lean_lib {
                let roots = match &lib.roots {
                    Some(roots) => roots.as_slice(),
                    None => std::slice::from_ref(lib.name.as_ref().ok_or("missing library name")?),
                };
                patterns.extend_from_slice(lib.globs.as_deref().unwrap_or(roots));
                patterns.extend(roots.iter().map(|root| format!("{root}.*")));
            }
            patterns.extend(
                self.lean_exe
                    .iter()
                    .map(|exe| exe.root.as_ref().unwrap_or(&exe.name).clone()),
            );
            Ok(patterns)
        }
    }

    fn matches(name: &str, pattern: &str) -> bool {
        let prefix = pattern
            .strip_suffix(".*")
            .or_else(|| pattern.strip_suffix(".+"))
            .unwrap_or(pattern);
        matches_glob(
            name == prefix,
            name.strip_prefix(prefix)
                .is_some_and(|s| s.starts_with('.')),
            pattern.ends_with(".*"),
            pattern.ends_with(".+"),
        )
    }

    fn tracked(root: &Path, bytes: &[u8], complete: bool) -> Result<BTreeSet<PathBuf>> {
        let paths: BTreeSet<_> = bytes
            .split(|&byte| byte == 0)
            .filter(|s| !s.is_empty())
            .map(OsStr::from_bytes)
            .map(PathBuf::from)
            .collect();
        for path in &paths {
            if required_source(
                complete,
                path.extension().is_some_and(|s| s == "lean"),
                path.starts_with("src"),
            ) && !root.join(path).is_file()
            {
                return Err(
                    format!("release compiler source is absent: {}", path.display()).into(),
                );
            }
        }
        Ok(paths)
    }

    fn inventory(
        root: &Path,
        package: &Path,
        mut sources: BTreeSet<PathBuf>,
        interface: Interface,
    ) -> Result<BTreeMap<String, Value>> {
        let source_dir = normalized(&interface.source_dir);
        sources.extend(interface.sources.iter().map(|p| normalized(p)));
        for listing in ["runtime-files.txt", "layer-workspace-files.txt"] {
            let files = fs::read_to_string(package.join(listing))?;
            sources.extend(
                files
                    .lines()
                    .map(|line| normalized(Path::new(line)))
                    .filter(|p| p.starts_with(INSPECTOR)),
            );
        }
        let workspace = Package::load(root, ".")?;
        let registry = Package::load(root, "Reg")?;
        let inspector: Inspector = toml::from_str(&fs::read_to_string(
            root.join(REG_INSPECTOR).join("lakefile.toml"),
        )?)?;
        let project = workspace.output(".")?;
        let reg = registry.output("Reg")?;
        let reg_inspector = inspector.package.output(REG_INSPECTOR)?;
        let patterns = inspector.patterns()?;
        let producer = ("leanInspector", PathBuf::from("lean-inspector/producer"));
        let mut api_build = normalized(&interface.build);
        if api_build.as_os_str().is_empty() {
            api_build.push(".");
        }
        let api = ("leanInspectorInterface", api_build);
        let mut modules = BTreeMap::new();
        for source in sources {
            if source.extension().is_none_or(|ext| ext != "lean")
                || source.file_name().is_some_and(|s| s == "lakefile.lean")
                || !root.join(&source).is_file()
            {
                continue;
            }
            let relative = source
                .strip_prefix(&source_dir)
                .or_else(|_| source.strip_prefix(INSPECTOR))
                .or_else(|_| source.strip_prefix("src"))
                .unwrap_or(&source);
            let name = relative
                .with_extension("")
                .to_str()
                .ok_or("invalid Lean source path")?
                .replace('/', ".");
            let owner = if source.starts_with(&source_dir) {
                &api
            } else if source.starts_with(INSPECTOR) {
                if patterns.iter().any(|glob| matches(&name, glob)) {
                    &reg_inspector
                } else {
                    &producer
                }
            } else if source.starts_with("Reg") {
                &reg
            } else {
                &project
            };
            let row = json!({"package":owner.0,"source":source,"build":owner.1});
            if modules.insert(name.clone(), row).is_some() {
                return Err(format!("ambiguous module ownership: {name}").into());
            }
        }
        Ok(modules)
    }

    pub(crate) fn modules(package: &Path, complete: bool) -> Result<BTreeMap<String, Value>> {
        let root = env::current_dir()?;
        let files = checked(Command::new("git").args([
            "ls-files",
            "-z",
            "--",
            "D5",
            "Reg",
            "src",
            "Trureturing.lean",
        ]))?;
        let sources = tracked(&root, &files, complete)?;
        let binding = interface_binding(&root)?
            .ok_or("compiler verification requires the pinned Reg interface inventory")?;
        inventory(&root, package, sources, serde_json::from_value(binding)?)
    }

    pub(crate) fn variants(name: &str, module: &Value) -> Result<Value> {
        let mut builds = vec![module["build"]
            .as_str()
            .ok_or("missing compiler build directory")?];
        if let Some(extra) = module.get("extra_builds") {
            for path in extra.as_array().ok_or("invalid extra compiler builds")? {
                builds.push(path.as_str().ok_or("invalid extra build path")?);
            }
        }
        let stem = name
            .split('.')
            .filter(|part| !part.is_empty())
            .collect::<Vec<_>>()
            .join("/");
        let mut variants = Vec::with_capacity(builds.len());
        for build in builds {
            let mut allowed = BTreeSet::new();
            let mut required = BTreeSet::new();
            let build = normalized(Path::new(build));
            let prefix = if build.as_os_str().is_empty() {
                String::new()
            } else {
                format!("{}/", build.display())
            };
            for (dir, suffixes) in [
                (
                    "lib/lean",
                    &[
                        "olean",
                        "olean.server",
                        "olean.private",
                        "ilean",
                        "ir",
                        "ir.sig",
                        "trace",
                    ][..],
                ),
                ("ir", &["c", "bc"][..]),
            ] {
                for &suffix in suffixes {
                    let path = format!("{prefix}{dir}/{stem}.{suffix}");
                    if matches!(suffix, "trace" | "olean" | "ilean" | "c") {
                        required.insert(path.clone());
                    }
                    allowed.insert(format!("{path}.hash"));
                    allowed.insert(path);
                }
            }
            variants.push(json!({"allowed":allowed,"required":required}));
        }
        Ok(Value::Array(variants))
    }

    fn configuration(root: &Path, interface: &Path) -> Result<String> {
        let interface = normalized(interface);
        let files = [
            Path::new(""),
            Path::new("Reg"),
            Path::new(INSPECTOR),
            Path::new(REG_INSPECTOR),
            interface.as_path(),
        ]
        .into_iter()
        .flat_map(|dir| {
            ["lakefile.lean", "lakefile.toml", "lake-manifest.json"]
                .into_iter()
                .map(move |name| dir.join(name))
        });
        let mut config = BTreeMap::new();
        for relative in std::iter::once(PathBuf::from("lean-toolchain")).chain(files) {
            let path = root.join(&relative);
            if path.is_symlink() {
                return Err(format!("Lake config is a symlink: {}", relative.display()).into());
            }
            if path.is_file() {
                let name = relative.to_str().ok_or("invalid Lake configuration path")?;
                config.insert(
                    name.to_owned(),
                    format!("{:x}", Sha256::digest(fs::read(path)?)),
                );
            }
        }
        // json.dumps(..., sort_keys=True, separators=(",", ":")) escapes UTF-16 code units.
        use std::fmt::Write;
        let mut wire = String::new();
        for word in serde_json::to_string(&config)?.encode_utf16() {
            if word >= 0x7f {
                write!(wire, "\\u{word:04x}")?;
            } else {
                wire.push(word as u8 as char);
            }
        }
        Ok(format!("{:x}", Sha256::digest(wire)))
    }

    fn platform(system: &str, machine: &str) -> Value {
        let system = match system {
            "macos" => "darwin",
            other => other,
        };
        let machine = match machine {
            "aarch64" => "arm64",
            "x86_64" | "amd64" => "x64",
            other => other,
        };
        json!([system, machine])
    }

    pub(crate) fn config() -> Result<Value> {
        let root = env::current_dir()?;
        let binding = interface_binding(&root)?;
        let dir = match &binding {
            Some(value) => value["config_dir"]
                .as_str()
                .ok_or("missing Reg config_dir")?,
            None => INTERFACE,
        };
        Ok(json!({
            "config":configuration(&root, Path::new(dir))?,
            "platform":platform(env::consts::OS, env::consts::ARCH),
        }))
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn complete_requires_only_tracked_lean_outside_src() -> Result<()> {
            let tmp = tempfile::tempdir()?;
            let root = tmp.path();
            assert_eq!(tracked(root, b"src/A.lean\0Reg/data.txt\0", true)?.len(), 2);
            let files = b"D5/B.lean\0Trureturing.lean\0";
            assert_eq!(tracked(root, files, false)?.len(), 2);
            assert!(tracked(root, files, true)
                .unwrap_err()
                .to_string()
                .contains("D5/B.lean"));
            Ok(())
        }

        #[test]
        fn roots_globs_and_executables() -> Result<()> {
            let pkg: Inspector = toml::from_str(
                r#"
                name = "regInspector"
                buildDir = "../../.lake/build/regInspector"
                [[lean_lib]]
                name = "Unused"
                roots = ["Core"]
                globs = ["Api.+", "Export.*", "Exact"]
                [[lean_exe]]
                name = "unused"
                root = "Main"
            "#,
            )?;
            let patterns = pkg.patterns()?;
            let owns = |name| patterns.iter().any(|pattern| matches(name, pattern));
            for name in [
                "Core",
                "Core.Child",
                "Api.Child",
                "Export",
                "Export.Child",
                "Exact",
                "Main",
            ] {
                assert!(owns(name), "{name}");
            }
            for name in ["CoreX", "Api", "Exact.Child", "Unused", "Main.Child"] {
                assert!(!owns(name), "{name}");
            }
            assert_eq!(
                pkg.package.output(REG_INSPECTOR)?.1,
                Path::new("regInspector")
            );
            assert!(pkg.package.output("Reg").is_err());
            Ok(())
        }

        #[test]
        fn workspace_uses_both_installed_lists_and_rejects_duplicate_ownership() -> Result<()> {
            let tmp = tempfile::tempdir()?;
            let root = tmp.path();
            let write = |name: &str, data: &str| -> Result<()> {
                let path = root.join(name);
                fs::create_dir_all(path.parent().unwrap())?;
                fs::write(path, data)?;
                Ok(())
            };
            write("lakefile.toml", "name='project'")?;
            write(
                "Reg/lakefile.toml",
                "name='reg'\nbuildDir='../.lake/build/reg'",
            )?;
            write(
                "tools/lean-inspector-reg/lakefile.toml",
                "name='reader'\nbuildDir='../../.lake/build/reader'\n[[lean_lib]]\nname='Inputs'",
            )?;
            write(
                "runtime-files.txt",
                "tools/lean-inspector/Producer.lean\nD5/Ignored.lean\n",
            )?;
            write(
                "layer-workspace-files.txt",
                "tools/lean-inspector/Inputs/A.lean\n",
            )?;
            for name in [
                "D5/Ignored.lean",
                "src/A.lean",
                "Reg/Test.lean",
                "tools/lean-inspector/Producer.lean",
                "tools/lean-inspector/Inputs/A.lean",
                "tools/lean-inspector/api/Interface.lean",
            ] {
                write(name, "")?;
            }
            let read = || {
                inventory(
                    root,
                    root,
                    tracked(root, b"src/A.lean\0Reg/Test.lean\0", true)?,
                    Interface {
                        source_dir: "./tools/lean-inspector/api".into(),
                        sources: vec!["tools/lean-inspector/api//Interface.lean".into()],
                        build: "./interface/".into(),
                    },
                )
            };
            let rows = read()?;
            assert_eq!(rows.len(), 5);
            assert_eq!(
                rows["A"],
                json!({"package":"project","source":"src/A.lean","build":"."})
            );
            assert_eq!(rows["Reg.Test"]["build"], "reg");
            assert_eq!(rows["Producer"]["build"], "lean-inspector/producer");
            assert_eq!(rows["Inputs.A"]["package"], "reader");
            assert_eq!(rows["Interface"]["package"], "leanInspectorInterface");
            assert_eq!(rows["Interface"]["build"], "interface");
            assert_eq!(
                rows["Interface"]["source"],
                "tools/lean-inspector/api/Interface.lean"
            );
            write("tools/lean-inspector/A.lean", "")?;
            write("runtime-files.txt", "tools/lean-inspector/A.lean\n")?;
            assert!(read()
                .unwrap_err()
                .to_string()
                .contains("ambiguous module ownership: A"));
            Ok(())
        }

        #[test]
        fn compiler_paths_are_sorted_and_exclude_native_objects() -> Result<()> {
            let rows = variants("D5.A", &json!({"build":".","extra_builds":["reg"]}))?;
            assert_eq!(
                rows[0]["required"],
                json!([
                    "ir/D5/A.c",
                    "lib/lean/D5/A.ilean",
                    "lib/lean/D5/A.olean",
                    "lib/lean/D5/A.trace"
                ])
            );
            let allowed = rows[0]["allowed"].as_array().unwrap();
            assert_eq!(allowed.len(), 18);
            assert!(allowed
                .windows(2)
                .all(|pair| pair[0].as_str() < pair[1].as_str()));
            for path in [
                "ir/D5/A.bc.hash",
                "lib/lean/D5/A.olean.private.hash",
                "lib/lean/D5/A.ir.sig",
            ] {
                assert!(allowed.contains(&json!(path)));
            }
            assert!(!allowed.contains(&json!("ir/D5/A.c.o")));
            assert_eq!(rows[1]["required"][0], "reg/ir/D5/A.c");
            Ok(())
        }

        #[test]
        fn configuration_hash_and_platform_match_wire() -> Result<()> {
            let tmp = tempfile::tempdir()?;
            let root = tmp.path();
            let interface = Path::new("tools/\u{3bb}\u{1f600}");
            fs::create_dir_all(root.join(interface))?;
            fs::write(root.join("lean-toolchain"), "v4\n")?;
            fs::write(root.join(interface).join("lakefile.lean"), "import Lake\n")?;
            assert_eq!(
                configuration(root, interface)?,
                "334d7ef53b6c04bb23888ee48c15adfa314fc8e72e51900227f63b5d5bb2af59"
            );
            std::os::unix::fs::symlink("absent", root.join("lakefile.toml"))?;
            assert!(configuration(root, interface).is_err());
            assert_eq!(platform("macos", "aarch64"), json!(["darwin", "arm64"]));
            assert_eq!(platform("linux", "x86_64"), json!(["linux", "x64"]));
            Ok(())
        }
    }
}
