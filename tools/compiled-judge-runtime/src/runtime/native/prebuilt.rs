#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (directory && git && inherited && paths)
))]
pub fn matches_workspace(directory: bool, git: bool, inherited: bool, paths: bool) -> bool {
    directory && git && inherited && paths
}

#[cfg(not(verus_keep_ghost))]
pub(super) use implementation::reader;

#[cfg(not(verus_keep_ghost))]
mod implementation {
    use super::super::*;
    use serde_json::Value;
    use std::collections::BTreeMap;
    use std::io::Seek;

    fn local(child: &mut Command) -> &mut Command {
        child
            .env_remove("LAKE_ARTIFACT_CACHE")
            .env("LAKE_NO_CACHE", "true")
            .env("MATHLIB_NO_CACHE_ON_UPDATE", "1")
            .env("CURL", "false")
            .env("GIT_NO_LAZY_FETCH", "1")
            .env("GIT_OPTIONAL_LOCKS", "0")
    }

    fn workspace_pins(bytes: &[u8]) -> Result<BTreeMap<String, String>> {
        use serde::de::{Error, MapAccess, Visitor};
        use serde::Deserializer;
        struct Pins;
        impl<'de> Visitor<'de> for Pins {
            type Value = BTreeMap<String, String>;
            fn expecting(&self, fmt: &mut std::fmt::Formatter) -> std::fmt::Result {
                fmt.write_str("Reg workspace pins")
            }
            fn visit_map<A: MapAccess<'de>>(
                self,
                mut input: A,
            ) -> std::result::Result<Self::Value, A::Error> {
                let mut pins = BTreeMap::new();
                while let Some((key, rev)) = input.next_entry::<String, String>()? {
                    if !matches!(key.as_str(), "omegamath" | "leanInspectorInterface")
                        || !revision(&rev)
                        || pins.insert(key, rev).is_some()
                    {
                        return Err(A::Error::custom("invalid Reg workspace revision"));
                    }
                }
                Ok(pins)
            }
        }
        let mut input = serde_json::Deserializer::from_slice(bytes);
        let result = input.deserialize_map(Pins)?;
        input.end()?;
        Ok(result)
    }

    pub(crate) fn reader(root: &Path, exe: &Path) -> Result<(File, Command)> {
        let config = reg_config(root)?;
        let pin = "reg-workspace.toml";
        let owner = "http:trureturing-reg-workspace";
        install_tool(&config, pin, owner)?;
        install_tool(
            &config,
            "reg-interface.toml",
            "http:trureturing-interface-inventory",
        )?;
        require_file(&root.join("lean-toolchain"))?;
        let manifest = fs::read_to_string(root.join("lake-manifest.json"))?;
        reg(root, &config, &manifest)?;
        let data: Value = serde_json::from_str(&manifest)?;
        inspectors(root, &data)?;
        let guard = lock(root)?;
        let binary = which(&config, pin, owner, "trureturing-reg-workspace")?;
        let check = checked_output(
            command(binary).current_dir(root).arg("check").arg(root),
            "Reg workspace",
        )?;
        let selected = workspace_pins(&check)?;
        let mut has_omega = false;
        for row in packages(&data)?.iter().filter(|row| row["type"] == "git") {
            let name = text(row, "name")?;
            let rev = text(row, "rev")?;
            if name == "omegamath" {
                has_omega = true;
                if selected.get(name).map(String::as_str) != Some(rev) {
                    return Err("Reg workspace Omega revision mismatch".into());
                }
            }
            checkout(root, name, rev)?;
        }
        if !has_omega && selected.contains_key("omegamath") {
            return Err("unexpected workspace Omega revision".into());
        }
        if let Some(rev) = selected.get("leanInspectorInterface") {
            let result = checked_output(
                local(command("python3").current_dir(root))
                    .arg("-B")
                    .arg(root.join("tools/lean-inspector/native.py"))
                    .arg("prebuilt-interface-inventory")
                    .arg(tool(&config, 0)?)
                    .arg(root),
                "prebuilt interface inventory",
            )?;
            let inventory: Value = serde_json::from_slice(&result)?;
            if inventory["revision"].as_str() != Some(rev.as_str()) {
                return Err("interface revision mismatch".into());
            }
        }
        let mut child = command(exe);
        local(&mut child).current_dir(root).env("FULL_BUILD", "0");
        Ok((guard, child))
    }

    fn lock(root: &Path) -> Result<File> {
        use sha2::{Digest, Sha256};
        let lake = root.join(".lake");
        directories(root, Path::new(".lake"), false)?;
        let guards = std::env::home_dir()
            .ok_or("missing user home")?
            .join(".cache/stratalint-lean-cache-guards");
        fs::create_dir_all(&guards)?;
        let key = Sha256::digest(lake.canonicalize()?.as_os_str().as_bytes());
        let guard = OpenOptions::new()
            .create(true)
            .append(true)
            .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
            .open(guards.join(format!("{key:x}.lock")))?;
        if !guard.metadata()?.is_file() {
            return Err("invalid cache guard".into());
        }
        guard
            .try_lock()
            .map_err(|_| "canonical cache writer guard is busy")?;
        Ok(guard)
    }

    fn checkout(root: &Path, name: &str, rev: &str) -> Result<()> {
        if !revision(rev) || matches!(name, "" | "." | "..") || name.contains(['/', '\\']) {
            return Err("invalid pinned Git package".into());
        }
        let relative = Path::new(".lake/packages").join(name);
        directories(root, &relative, false)?;
        let path = root.join(relative);
        if !path.join(".git").try_exists()? {
            return Err(format!("missing prebuilt Git dependency {name} at {rev}").into());
        }
        let git = |args: &[&str]| -> Result<Vec<u8>> {
            checked_output(
                command("git")
                    .current_dir(&path)
                    .env("GIT_NO_LAZY_FETCH", "1")
                    .env("GIT_OPTIONAL_LOCKS", "0")
                    .args(args),
                "git",
            )
        };
        if std::str::from_utf8(&git(&["rev-parse", "--verify", "HEAD"])?)?.trim() != rev {
            return Err(format!("{name} is not checked out at {rev}").into());
        }
        if name == "omegamath"
            && !git(&[
                "--no-optional-locks",
                "status",
                "--porcelain=v1",
                "--untracked-files=normal",
            ])?
            .is_empty()
        {
            return Err("omegamath is not clean".into());
        }
        Ok(())
    }

    fn tool(config: &Path, key: usize) -> Result<PathBuf> {
        let (variable, name) = REG_TOOLS[key];
        if let Some(path) = env::var_os(variable).filter(|s| !s.is_empty()) {
            return Ok(path.into());
        }
        which(
            config,
            "reg-interface.toml",
            "http:trureturing-interface-inventory",
            name,
        )
    }

    fn reg(root: &Path, config: &Path, manifest: &str) -> Result<()> {
        let mut input = tempfile::tempfile()?;
        serde_json::to_writer(
            &mut input,
            &serde_json::json!({
                "root_manifest":manifest,
                "reg_manifest":fs::read_to_string(root.join("Reg/lake-manifest.json"))?,
                "reg_lakefile":fs::read_to_string(root.join("Reg/lakefile.toml"))?
            }),
        )?;
        input.rewind()?;
        checked_status(
            command(tool(config, 1)?)
                .current_dir(root)
                .stdin(input)
                .stdout(Stdio::null()),
            "Reg manifest",
        )
    }

    fn text<'a>(row: &'a Value, key: &str) -> Result<&'a str> {
        row.get(key)
            .and_then(Value::as_str)
            .filter(|s| !s.is_empty())
            .ok_or_else(|| format!("missing or invalid Lake field: {key}").into())
    }

    fn packages(data: &Value) -> Result<&[Value]> {
        let rows = data["packages"].as_array().ok_or("missing package list")?;
        for row in rows {
            if !matches!(text(row, "type")?, "git" | "path") {
                return Err("unknown Lake package type".into());
            }
            text(row, "name")?;
        }
        Ok(rows)
    }

    fn revision(s: &str) -> bool {
        s.len() == 40
            && s.bytes()
                .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase())
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn pin_responses_are_exact() {
            let sha = "a".repeat(40);
            let pair = format!(r#""omegamath":"{sha}""#);
            assert_eq!(
                workspace_pins(format!("{{{pair}}}").as_bytes()).unwrap()["omegamath"],
                sha
            );
            for payload in [
                format!("{{{pair},{pair}}}"),
                format!(r#"{{"unknown":"{sha}"}}"#),
                r#"{"omegamath":"bad"}"#.into(),
                "[]".into(),
                "{} {}".into(),
            ] {
                assert!(workspace_pins(payload.as_bytes()).is_err());
            }
        }
    }

    fn git_entries(rows: &[Value], omit_omega: bool) -> Result<BTreeMap<[Option<&str>; 7], usize>> {
        let mut entries = BTreeMap::new();
        for row in rows.iter().filter(|r| r["type"] == "git") {
            let name = text(row, "name")?;
            if omit_omega && name == "omegamath" {
                continue;
            }
            let optional = |key: &str| -> Result<_> {
                match row.get(key) {
                    Some(Value::Null) => Ok(None),
                    _ => text(row, key).map(Some),
                }
            };
            let entry = [
                Some(name),
                Some(text(row, "url")?),
                Some(text(row, "rev")?),
                optional("inputRev")?,
                optional("subDir")?,
                Some(text(row, "configFile")?),
                optional("manifestFile")?,
            ];
            *entries.entry(entry).or_insert(0) += 1;
        }
        Ok(entries)
    }

    fn inspectors(root: &Path, manifest: &Value) -> Result<()> {
        let rows = packages(manifest)?;
        let omega: Vec<_> = rows.iter().filter(|p| p["name"] == "omegamath").collect();
        if let Some(pin) = omega.first() {
            if omega.len() != 1
                || manifest["packagesDir"] != ".lake/packages"
                || pin["type"] != "git"
                || pin.get("subDir") != Some(&Value::Null)
                || !revision(text(pin, "rev")?)
                || text(pin, "inputRev")?.trim().is_empty()
            {
                return Err("invalid root omegamath Git pin".into());
            }
        }
        let mathlib: Vec<_> = rows.iter().filter(|p| p["name"] == "mathlib").collect();
        if mathlib.len() != 1 || !revision(text(mathlib[0], "rev")?) {
            return Err("expected one resolved mathlib pin".into());
        }
        let expected = git_entries(rows, true)?;
        let parent = ("trureturing", "../..", "lakefile.toml", true);
        let interface = (
            "leanInspectorInterface",
            "../lean-inspector-interface",
            "lakefile.toml",
            true,
        );
        let local = |(name, dir, config, _)| (name, dir, config, false);
        for (workspace, config, paths) in [
            (
                "lean-inspector-reg",
                "lakefile.toml",
                vec![
                    ("reg", "../../Reg", "lakefile.toml", false),
                    ("leanInspector", "../lean-inspector", "lakefile.lean", false),
                    parent,
                    interface,
                ],
            ),
            (
                "lean-inspector",
                "lakefile.lean",
                vec![local(parent), local(interface)],
            ),
            (
                "lean-inspector-interface",
                "lakefile.toml",
                vec![local(parent)],
            ),
        ] {
            if workspace != "lean-inspector-reg" && omega.is_empty() {
                continue;
            }
            let dir = root.join("tools").join(workspace);
            require_file(&dir.join(config))?;
            let host: Value = serde_json::from_slice(&fs::read(dir.join("lake-manifest.json"))?)?;
            let entries = packages(&host)?;
            let same_git = expected == git_entries(entries, false)?;
            let inherited = entries
                .iter()
                .filter(|r| r["type"] == "git")
                .all(|r| r["inherited"] == true);
            let same_paths = entries.iter().filter(|r| r["type"] == "path").count() == paths.len()
                && paths.iter().all(|&(name, dir, config, inherited)| {
                    entries
                        .iter()
                        .filter(|r| {
                            r["type"] == "path"
                                && r["name"] == name
                                && r["dir"] == dir
                                && r["configFile"] == config
                                && r["manifestFile"] == "lake-manifest.json"
                                && r["inherited"] == inherited
                        })
                        .count()
                        == 1
                });
            if !super::matches_workspace(
                host["packagesDir"] == "../../.lake/packages",
                same_git,
                inherited,
                same_paths,
            ) {
                return Err(format!("inspector package agreement failed for {workspace}").into());
            }
        }
        Ok(())
    }
}
