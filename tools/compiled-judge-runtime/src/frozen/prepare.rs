//! Admit the prepared checkout without acquiring or repairing a dependency.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (matching_revision && clean && unique)
))]
fn prepared(matching_revision: bool, clean: bool, unique: bool) -> bool {
    matching_revision && clean && unique
}

// A workspace check can omit the interface only for the bundled path.
#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (omega_matches && (git == selected) && (!git || same_revision))
))]
fn workspace_matches(omega_matches: bool, git: bool, selected: bool, same_revision: bool) -> bool {
    omega_matches && git == selected && (!git || same_revision)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (known && !shadow && !repeated)
))]
fn owner(known: bool, shadow: bool, repeated: bool) -> bool {
    known && !shadow && !repeated
}

#[cfg(not(verus_keep_ghost))]
pub(super) use native::*;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::*;
    use crate::frozen::{graph::*, inventory::View, native::*};
    use crate::workspace::native::*;
    use serde::Deserialize;
    use serde_json::Value;
    use std::{
        env, fs,
        os::unix::fs::symlink,
        path::{Component, Path, PathBuf},
    };

    const REG: &str = "tools/lean-inspector-reg";

    #[derive(Deserialize)]
    pub(in crate::frozen) struct Interface {
        pub source_files: Sources,
        pub configuration_inputs: Vec<PathBuf>,
        pub library: PathBuf,
        pub lakefile: String,
    }

    pub(in crate::frozen) struct Prepared {
        pub original: Vec<Value>,
        pub lean: PathBuf,
        pub interface: Option<Interface>,
    }

    pub(in crate::frozen) struct Inventory {
        pub edges: Graph,
        pub sources: Sources,
    }

    fn tool(r: &Reader, config: &Path, pin: &str, program: &str, tool: &str) -> Result<PathBuf> {
        let mut cmd = mise(config, pin);
        let path = PathBuf::from(
            r.text(
                cmd.current_dir(r.root)
                    .args(["which", program, "--tool", tool]),
            )?,
        );
        if !path.is_absolute() || !path.is_file() {
            return Err(format!("missing installed {program}").into());
        }
        Ok(path)
    }

    pub(in crate::frozen) fn check_packages(r: &Reader) -> Result<()> {
        let manifest = load(&r.root.join("lake-manifest.json"))?;
        let mut names = Names::new();
        for entry in manifest["packages"]
            .as_array()
            .ok_or("missing pinned packages")?
        {
            let name = entry["name"].as_str().ok_or("missing package name")?;
            let rev = entry["rev"].as_str().ok_or("missing Git revision")?;
            if entry["type"] != "git"
                || !crate::pins::revision(rev)
                || !matches!(
                    Path::new(name).components().collect::<Vec<_>>().as_slice(),
                    [Component::Normal(_)]
                )
            {
                return Err(format!("invalid package {name}").into());
            }
            let path = Path::new(".lake/packages").join(name);
            if !directories(r.root, &path, false)?
                || !r.root.join(&path).join(".git").try_exists()?
            {
                return Err(format!("missing prepared dependency {name}").into());
            }
            let repo = r.root.join(path);
            let head = r.text(clean(&repo, "git").args(["rev-parse", "--verify", "HEAD"]))?;
            let status = r.call(clean(&repo, "git").args([
                "--no-optional-locks",
                "status",
                "--porcelain=v1",
                "--untracked-files=normal",
            ]))?;
            if !prepared(
                head == rev,
                status.is_empty(),
                names.insert(name.to_owned()),
            ) {
                return Err(format!("dirty, repeated or mismatched package: {name}").into());
            }
        }
        if !names.contains("omegamath") || !names.contains("mathlib") {
            return Err("missing required pins".into());
        }
        Ok(())
    }

    // Lake keys its configuration by the package index and the basename
    // after path resolution. Cover both the declared and physical names.
    fn config_names(source: &Path) -> Result<(usize, Names)> {
        let manifest = load(&source.join("lake-manifest.json"))?;
        let overrides = load(&source.join(".lake/package-overrides.json"))?;
        let packages = source.join(
            manifest["packagesDir"]
                .as_str()
                .ok_or("missing package root")?,
        );
        let mut files = Names::from(["lakefile.olean".into()]);
        let mut count = 0;
        for document in [&manifest, &overrides] {
            let rows = document["packages"]
                .as_array()
                .ok_or("missing package list")?;
            count += rows.len();
            for row in rows {
                let dir = if row["type"] == "path" && row["copy"] != true {
                    source.join(row["dir"].as_str().ok_or("missing package directory")?)
                } else {
                    packages
                        .join(row["name"].as_str().ok_or("missing package name")?)
                        .join(row["subDir"].as_str().unwrap_or(""))
                };
                let mut file = dir.join(row["configFile"].as_str().unwrap_or("lakefile"));
                if file.extension().is_none() {
                    file.set_extension("lean");
                }
                if file.extension().is_some_and(|ext| ext == "lean") {
                    for path in [file.clone(), file.canonicalize().unwrap_or(file)] {
                        let object = path.with_extension("olean");
                        files.insert(
                            object
                                .file_name()
                                .and_then(|s| s.to_str())
                                .ok_or("invalid config file")?
                                .to_owned(),
                        );
                    }
                }
            }
        }
        Ok((count, files))
    }

    // Reg's relative dependencies must see the same parent. Lake opens a lock
    // for stale traces or creates a new trace before writing a configuration.
    pub(in crate::frozen) fn view(root: &Path) -> Result<tempfile::TempDir> {
        let source = root.join(REG);
        let temp = tempfile::Builder::new()
            .prefix(".frozen-reg-")
            .tempdir_in(root.join("tools"))?;
        for item in fs::read_dir(&source)? {
            let item = item?;
            if item.file_name() != ".lake" {
                symlink(item.path(), temp.path().join(item.file_name()))?;
            }
        }
        let cache = temp.path().join(".lake");
        fs::create_dir(&cache)?;
        for item in fs::read_dir(source.join(".lake"))? {
            let item = item?;
            if item.file_name() != "config" {
                symlink(item.path(), cache.join(item.file_name()))?;
            }
        }
        let (count, files) = config_names(&source)?;
        for i in 0..=count {
            let relative = Path::new("config").join(i.to_string());
            let dir = cache.join(&relative);
            fs::create_dir_all(&dir)?;
            for name in &files {
                fs::create_dir(dir.join(format!("{name}.lock")))?;
                for part in [name.clone(), format!("{name}.trace")] {
                    let old = source.join(".lake").join(&relative).join(&part);
                    if old.is_file() {
                        symlink(old, dir.join(&part))?;
                    } else if part.ends_with(".trace") {
                        fs::create_dir(dir.join(&part))?;
                    }
                }
            }
        }
        Ok(temp)
    }

    pub(in crate::frozen) fn admit(
        r: &Reader,
        names: &[String],
        inputs: &mut Inputs,
    ) -> Result<Prepared> {
        for directory in [
            "",
            "Reg",
            "tools/lean-inspector",
            "tools/lean-inspector-interface",
            REG,
            ".lake/packages/omegamath",
        ] {
            let dir = r.root.join(directory);
            for file in [
                "lake-manifest.json",
                if directory == "tools/lean-inspector" {
                    "lakefile.lean"
                } else {
                    "lakefile.toml"
                },
            ] {
                inputs.track(&dir.join(file))?;
            }
            if directory.starts_with("tools/") {
                inputs.track(&dir.join(".lake/package-overrides.json"))?;
            }
        }
        inputs.track(&r.root.join("lean-toolchain"))?;
        inputs.track(&r.omega.join("lean-toolchain"))?;
        inputs.track(&r.inspector)?;
        let config = reg_config(r.root)?;
        let interface_tool = |key: &str, program: &str| -> Result<PathBuf> {
            if let Some(path) = env::var_os(key).filter(|v| !v.is_empty()) {
                return Ok(r.root.join(path));
            }
            tool(
                r,
                &config,
                "reg-interface.toml",
                program,
                "http:trureturing-interface-inventory",
            )
        };
        let pins = crate::pins::read_with(r.root, &r.root.join("tools"), |bytes| {
            let verifier = interface_tool("TRURETURING_REG_MANIFEST", "trureturing-reg-manifest")?;
            r.run.invoke(&mut clean(r.root, verifier), &bytes)?;
            Ok(())
        })?;
        check_packages(r)?;
        let checker = tool(
            r,
            &config,
            "reg-workspace.toml",
            "trureturing-reg-workspace",
            "http:trureturing-reg-workspace",
        )?;
        let selected = json(&r.call(clean(r.root, checker).arg("check").arg(r.root))?)?;
        // The pinned workspace owner checks the complete override sets. Both
        // Inspectors inherit the Git interface, the bundled verifier does not.
        let reg = load(&r.root.join("Reg/lake-manifest.json"))?;
        let mut interfaces = reg["packages"]
            .as_array()
            .ok_or("missing Reg packages")?
            .iter()
            .filter(|p| p["name"] == "leanInspectorInterface");
        let interface = interfaces.next().ok_or("missing Reg interface")?;
        if interfaces.next().is_some()
            || !matches!(interface["type"].as_str(), Some("git" | "path"))
        {
            return Err("invalid Reg interface".into());
        }
        let revision = selected["leanInspectorInterface"].as_str();
        if selected.as_object().is_none_or(|obj| {
            obj.iter().any(|(k, v)| {
                !matches!(k.as_str(), "omegamath" | "leanInspectorInterface")
                    || !v.as_str().is_some_and(crate::pins::revision)
            })
        }) || !workspace_matches(
            selected["omegamath"].as_str() == pins.omega_revision(),
            interface["type"] == "git",
            revision.is_some(),
            revision == interface["rev"].as_str(),
        ) {
            return Err("Reg workspace revision mismatch".into());
        }
        let inventory = interface_tool(
            "TRURETURING_INTERFACE_INVENTORY",
            "trureturing-interface-inventory",
        )?;
        let private = revision.map(|_| View::new(r.root)).transpose()?;
        let inspect = || -> Result<std::process::Command> {
            let mut cmd = clean(r.root, &inventory);
            if let Some(view) = &private {
                view.configure(&mut cmd, &r.run.search_path()?)?;
            }
            Ok(cmd)
        };
        if let Some(rev) = revision {
            let actual = json(&r.call(inspect()?.arg(r.root))?)?;
            if actual["revision"] != rev {
                return Err("interface revision mismatch".into());
            }
        } else {
            pins.check_overrides(r.root)?;
        }
        let view = view(r.root)?;
        let lake = || {
            let mut cmd = clean(r.root, "lake");
            // --no-cache prevents downloads. Lake 4.35 can still hard-link the
            // prepared Inspector into a local artifact cache, changing its ctime
            // mid-read when Make enables caching for deposit or frozen-refresh.
            cmd.env("LAKE_ARTIFACT_CACHE", "false")
                .arg("-d")
                .arg(view.path())
                .args(["--log-level=error", "--no-cache", "--no-build"]);
            cmd
        };
        // Lean 4.35 exposes exportInfo through importArts. The CLI rejects
        // exportInfo itself as non-buildable, even in no-build mode.
        r.call(
            lake()
                .args(["build", "@leanInspector/reportInspector"])
                .args(names.iter().map(|n| format!("+{n}:importArts"))),
        )?;
        let input = r.work.join("canonical-request.json");
        let output = r.work.join("canonical.json");
        fs::write(&input, serde_json::to_vec(names)?)?;
        r.call(
            lake()
                .arg("env")
                .arg(&r.inspector)
                .arg("--frozen-dependencies-v1")
                .arg(input)
                .arg(&output),
        )?;
        require_file(&output)?;
        let original = crate::frozen::measurement::decode(&fs::read(output)?, names)?;
        let lean = PathBuf::from(r.text(lake().args(["env", "printenv", "LEAN"]))?);
        if !lean.is_absolute() || !lean.is_file() {
            return Err("invalid prepared Lean path".into());
        }
        let interface = if names.iter().any(|n| root(n) == "Reg") {
            let bytes = r.call(inspect()?.arg("--omega-layout").arg(r.root))?;
            let layout: Interface = serde_json::from_value(json(&bytes)?)?;
            for path in &layout.configuration_inputs {
                inputs.track(&r.root.join(path))?;
            }
            Some(layout)
        } else {
            None
        };
        Ok(Prepared {
            original,
            lean,
            interface,
        })
    }

    pub(in crate::frozen) fn sources(r: &Reader, dir: &Path, spec: &[&str]) -> Result<Sources> {
        let bytes = r.call(
            // These internal patterns rely on Git's default recursive, case-sensitive
            // matching. Caller pathspec modes can silently drop nested Lean sources.
            clean(dir, "git")
                .env_remove("GIT_LITERAL_PATHSPECS")
                .env_remove("GIT_GLOB_PATHSPECS")
                .env_remove("GIT_NOGLOB_PATHSPECS")
                .env_remove("GIT_ICASE_PATHSPECS")
                .args(["ls-files", "-co", "--exclude-standard", "-z", "--"])
                .args(spec),
        )?;
        let mut files = Sources::new();
        if !bytes.is_empty() && !bytes.ends_with(&[0]) {
            return Err("truncated source inventory".into());
        }
        for file in std::str::from_utf8(&bytes)?.split_terminator('\0') {
            let path = dir.join(file);
            if !path.try_exists()? {
                continue;
            }
            require_file(&path)?;
            let relative = if dir == r.root {
                file
            } else {
                file.strip_prefix("checks/mathlib/src/")
                    .or_else(|| file.strip_prefix("src/"))
                    .or_else(|| file.strip_prefix("strict/"))
                    .ok_or("unexpected package source")?
            };
            let name = relative
                .strip_suffix(".lean")
                .ok_or("expected Lean source")?
                .replace('/', ".");
            if !owner(
                crate::inputs::report_name(&name),
                false,
                files.contains_key(&name),
            ) {
                return Err(format!("invalid or duplicate module source {file}").into());
            }
            files.insert(name, path);
        }
        Ok(files)
    }

    pub(in crate::frozen) fn discover(
        r: &Reader,
        prepared: &Prepared,
        inputs: &mut Inputs,
    ) -> Result<Inventory> {
        let mut files = sources(
            r,
            &r.omega,
            &[
                "strict/OmegaInit.lean",
                "strict/OmegaInit/*.lean",
                "strict/OmegaMathlib.lean",
                "strict/OmegaMathlib/*.lean",
                "src/OmegaMath.lean",
                "src/OmegaMath/*.lean",
                "src/OmegaChecks.lean",
                "src/OmegaChecks/*.lean",
                "src/OmegaBuild.lean",
                "src/OmegaBuild/*.lean",
            ],
        )?;
        if files.is_empty() {
            return Err("empty Omega source inventory".into());
        }
        let mut specs = vec!["D5/*.lean", "Trureturing.lean"];
        if prepared.interface.is_some() {
            specs.push("Reg/*.lean");
        }
        let mut host = sources(r, r.root, &specs)?;
        if let Some(layout) = &prepared.interface {
            for (name, path) in &layout.source_files {
                if !owner(
                    crate::inputs::report_name(name),
                    files.contains_key(name),
                    host.contains_key(name),
                ) {
                    return Err(format!("invalid or shadowed interface module {name}").into());
                }
                host.insert(name.clone(), r.root.join(path));
            }
        }
        let mut edges = Graph::new();
        for (dir, sources) in [(&r.omega as &Path, &files), (r.root, &host)] {
            if sources.is_empty() {
                continue;
            }
            let mut input = String::new();
            for path in sources.values() {
                inputs.track(path)?;
                let name = path.to_str().ok_or("invalid source path")?;
                if name.contains(['\n', '\r']) {
                    return Err("invalid source path".into());
                }
                input.push_str(name);
                input.push('\n');
            }
            let bytes = r.run.invoke(
                clean(dir, &prepared.lean).args(["--deps-json", "--stdin"]),
                input.as_bytes(),
            )?;
            headers(&mut edges, sources, &bytes)?;
        }
        files.extend(host);
        Ok(Inventory {
            edges,
            sources: files,
        })
    }
}
