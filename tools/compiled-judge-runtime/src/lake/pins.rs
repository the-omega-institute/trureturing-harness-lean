//! Worktree pin agreement for the Report cache reader.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use serde_json::{json, Value};
#[cfg(not(verus_keep_ghost))]
use sha2::{Digest, Sha256};

mod omega_override;

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid == ((48 <= byte && byte <= 57) || (97 <= byte && byte <= 102))
))]
fn revision_digit(byte: u8) -> bool {
    matches!(byte, 0x30..=0x39 | 0x61..=0x66)
}

#[cfg(not(verus_keep_ghost))]
const MANIFEST: &str = "lake-manifest.json";
#[cfg(not(verus_keep_ghost))]
const COMPONENT: &str = ".config/mise/conf.d/reg-interface.toml";
#[cfg(not(verus_keep_ghost))]
const REG: &str = "Reg";
#[cfg(not(verus_keep_ghost))]
const HOST: &str = "tools/lean-inspector-reg";
#[cfg(not(verus_keep_ghost))]
const INSPECTOR: &str = "tools/lean-inspector";
#[cfg(not(verus_keep_ghost))]
const INTERFACE: &str = "tools/lean-inspector-interface";
#[cfg(not(verus_keep_ghost))]
const OMEGA: &str = "omegamath";

#[cfg(not(verus_keep_ghost))]
type PathPin<'a> = (&'a str, &'a str, &'a str, bool);

#[cfg(not(verus_keep_ghost))]
fn paths(workspace: &str) -> &'static [PathPin<'static>] {
    match workspace {
        REG => &[
            ("trureturing", "..", "lakefile.toml", false),
            (
                "leanInspectorInterface",
                "../tools/lean-inspector-interface",
                "lakefile.toml",
                false,
            ),
        ],
        HOST => &[
            ("reg", "../../Reg", "lakefile.toml", false),
            ("leanInspector", "../lean-inspector", "lakefile.lean", false),
            ("trureturing", "../..", "lakefile.toml", true),
            (
                "leanInspectorInterface",
                "../lean-inspector-interface",
                "lakefile.toml",
                true,
            ),
        ],
        INSPECTOR => &[
            ("trureturing", "../..", "lakefile.toml", false),
            (
                "leanInspectorInterface",
                "../lean-inspector-interface",
                "lakefile.toml",
                false,
            ),
        ],
        INTERFACE => &[("trureturing", "../..", "lakefile.toml", false)],
        _ => unreachable!(),
    }
}

#[cfg(not(verus_keep_ghost))]
fn invalid(message: impl std::fmt::Display) -> Box<dyn std::error::Error> {
    format!("REG-MANIFEST-INVALID: {message}").into()
}

#[cfg(not(verus_keep_ghost))]
fn string<'a>(item: &'a Value, field: &str) -> Result<&'a str> {
    item[field]
        .as_str()
        .filter(|s| !s.is_empty())
        .ok_or_else(|| invalid(format!("{field} must be a nonempty string")))
}

#[cfg(not(verus_keep_ghost))]
fn nullable<'a>(item: &'a Value, field: &str) -> Result<Option<&'a str>> {
    match item.get(field) {
        None => Err(invalid(format!("missing {field}"))),
        Some(Value::Null) => Ok(None),
        Some(_) => Ok(Some(string(item, field)?)),
    }
}

#[cfg(not(verus_keep_ghost))]
fn packages(manifest: &Value) -> Result<&[Value]> {
    let rows = manifest["packages"]
        .as_array()
        .ok_or_else(|| invalid("packages must be an array"))?;
    for row in rows {
        if !matches!(string(row, "type")?, "git" | "path") {
            return Err(invalid("unknown package type"));
        }
    }
    Ok(rows)
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn revision(value: &str) -> bool {
    value.len() == 40 && value.bytes().all(revision_digit)
}

#[cfg(not(verus_keep_ghost))]
fn omega<'a>(root: &Value, rows: &'a [Value]) -> Result<Option<&'a Value>> {
    let mut found = None;
    for row in rows {
        if string(row, "name")? == OMEGA && found.replace(row).is_some() {
            return Err(invalid("root omegamath requires one release-tagged Git pin with a resolved OID in .lake/packages"));
        }
    }
    let Some(row) = found else { return Ok(None) };
    if string(root, "packagesDir")? != ".lake/packages"
        || string(row, "type")? != "git"
        || nullable(row, "subDir")?.is_some()
        || !revision(string(row, "rev")?)
        || nullable(row, "inputRev")?.is_none_or(|s| s.trim().is_empty())
    {
        return Err(invalid("root omegamath requires one release-tagged Git pin with a resolved OID in .lake/packages"));
    }
    Ok(Some(row))
}

#[cfg(not(verus_keep_ghost))]
fn git_entry(row: &Value) -> Result<[Option<&str>; 7]> {
    Ok([
        Some(string(row, "name")?),
        Some(string(row, "url")?),
        Some(string(row, "rev")?),
        nullable(row, "inputRev")?,
        nullable(row, "subDir")?,
        Some(string(row, "configFile")?),
        nullable(row, "manifestFile")?,
    ])
}

// Sorting retains multiplicity. Null is a valid value only for the three
// nullable fields, all of which must still be present.
#[cfg(not(verus_keep_ghost))]
fn git_entries(rows: &[Value], omit_omega: bool) -> Result<Vec<[Option<&str>; 7]>> {
    let mut entries = Vec::new();
    for row in rows.iter().filter(|row| row["type"] == "git") {
        if omit_omega && row["name"] == OMEGA {
            continue;
        }
        entries.push(git_entry(row)?);
    }
    entries.sort_unstable();
    Ok(entries)
}

#[cfg(not(verus_keep_ghost))]
fn path_entry(rows: &[Value], (name, dir, config, inherited): PathPin<'_>) -> Result<bool> {
    let mut count = 0;
    for row in rows.iter().filter(|row| row["type"] == "path") {
        if string(row, "name")? == name
            && string(row, "dir")? == dir
            && string(row, "configFile")? == config
            && string(row, "manifestFile")? == MANIFEST
            && row["inherited"].as_bool() == Some(inherited)
        {
            count += 1;
        }
    }
    Ok(count == 1)
}

#[cfg(not(verus_keep_ghost))]
fn agreement(root: &[Value], workspace: &str, text: &str, omit_omega: bool) -> Result<()> {
    let manifest: Value = serde_json::from_str(text).map_err(invalid)?;
    let directory = if workspace == REG {
        "../.lake/packages"
    } else {
        "../../.lake/packages"
    };
    if string(&manifest, "packagesDir")? != directory {
        return Err(format!("REG-MANIFEST-PACKAGES-DIR: expected {directory}").into());
    }
    let rows = packages(&manifest)?;
    if git_entries(root, omit_omega)? != git_entries(rows, false)? {
        return Err(
            "REG-MANIFEST-GIT-AGREEMENT: git package multisets differ from lake-manifest.json"
                .into(),
        );
    }
    if rows
        .iter()
        .any(|row| row["type"] == "git" && row["inherited"] != true)
    {
        return Err("REG-MANIFEST-INHERITED: every Reg git package must be inherited".into());
    }

    let own = paths(workspace);
    let mut allowed = own.len();
    if workspace == REG {
        for row in root.iter().filter(|row| row["type"] == "path") {
            let name = string(row, "name")?;
            if !own.iter().any(|entry| entry.0 == name) {
                let dir = format!("../{}", string(row, "dir")?);
                if path_entry(rows, (name, &dir, string(row, "configFile")?, true))? {
                    allowed += 1;
                }
            }
        }
    }
    let denied = "REG-MANIFEST-PATH-AGREEMENT: path requires differ from package ownership";
    if rows.iter().filter(|row| row["type"] == "path").count() != allowed {
        return Err(denied.into());
    }
    for &pin in own {
        if !path_entry(rows, pin)? {
            return Err(denied.into());
        }
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn pin_read_error(path: &Path, error: io::Error) -> io::Error {
    if error.kind() == io::ErrorKind::PermissionDenied {
        io::Error::new(
            error.kind(),
            format!(
                "pin files are unreadable: {}",
                admission::access_denied(path)
            ),
        )
    } else {
        error
    }
}

#[cfg(not(verus_keep_ghost))]
fn optional_text(path: &Path) -> Result<Option<String>> {
    if !path.is_file() {
        return Ok(None);
    }
    let mut text = fs::read_to_string(path).map_err(|e| pin_read_error(path, e))?;
    if text.starts_with('\u{feff}') {
        text.remove(0);
    }
    Ok(Some(text))
}

#[cfg(not(verus_keep_ghost))]
fn missing(workspace: &str) -> Box<dyn std::error::Error> {
    format!("REG-MANIFEST-MISSING: {workspace} requires its lakefile and lake-manifest.json").into()
}

#[cfg(not(verus_keep_ghost))]
fn required<'a>(workspace: &str, manifest: Option<&'a str>, lakefile: bool) -> Result<&'a str> {
    let text = manifest.ok_or_else(|| missing(workspace))?;
    if !lakefile {
        return Err(invalid(format!("{workspace} requires its lakefile")));
    }
    Ok(text)
}

#[cfg(not(verus_keep_ghost))]
fn mathlib(rows: &[Value]) -> Result<&str> {
    let mut entries = rows.iter().filter(|row| row["name"] == "mathlib");
    let rev = entries.next().and_then(|row| row["rev"].as_str());
    rev.filter(|value| revision(value) && entries.next().is_none())
        .ok_or_else(|| "pin files are unreadable: manifest requires exactly one mathlib package with a resolved 40-hex revision".into())
}

#[cfg(not(verus_keep_ghost))]
#[derive(Debug)]
pub(super) struct Snapshot {
    pub(super) identity: String,
    pub(super) mathlib: String,
    omega: Option<Value>,
}

#[cfg(not(verus_keep_ghost))]
impl Snapshot {
    pub(super) fn omega_revision(&self) -> Option<&str> {
        self.omega.as_ref()?.get("rev")?.as_str()
    }

    pub(super) fn check_overrides(&self, root: &Path) -> Result<()> {
        if let Some(pin) = &self.omega {
            omega_override::check(root, pin)?;
        }
        Ok(())
    }
}

#[cfg(not(verus_keep_ghost))]
fn read_with(
    root: &Path,
    tools: &Path,
    verify: impl FnOnce(Vec<u8>) -> Result<()>,
) -> Result<Snapshot> {
    let toolchain = root.join("lean-toolchain");
    let manifest = root.join(MANIFEST);
    if !toolchain.is_file() || !manifest.is_file() {
        return Err("pin files are absent".into());
    }
    let text = fs::read_to_string(&manifest).map_err(|e| pin_read_error(&manifest, e))?;
    let reg = optional_text(&root.join(REG).join(MANIFEST))?;
    let lakefile = optional_text(&root.join(REG).join("lakefile.toml"))?;
    let reg = reg.ok_or_else(|| missing(REG))?;
    let delegated = root.join(COMPONENT).is_file() && lakefile.is_some();
    if delegated {
        verify(serde_json::to_vec(&json!({
            "root_manifest": text,
            "reg_manifest": reg,
            "reg_lakefile": lakefile,
        }))?)?;
    }

    let manifest: Value = serde_json::from_str(&text).map_err(invalid)?;
    let rows = packages(&manifest)?;
    if !delegated {
        let reg = required(REG, Some(&reg), lakefile.is_some())?;
        agreement(rows, REG, reg, false)?;
    }

    // Only the two downstream workspaces are conditional on a root Omega pin.
    // Their effective Omega entry is supplied separately by the workspace owner.
    let host = tools.join(HOST.strip_prefix("tools/").unwrap());
    let host_text = optional_text(&host.join(MANIFEST))?.ok_or_else(|| missing(HOST))?;
    let omega = omega(&manifest, rows)?;
    let has_omega = omega.is_some();
    let host_text = required(HOST, Some(&host_text), host.join("lakefile.toml").is_file())?;
    agreement(rows, HOST, host_text, has_omega)?;
    for workspace in [INSPECTOR, INTERFACE] {
        let dir = tools.join(workspace.strip_prefix("tools/").unwrap());
        let content = optional_text(&dir.join(MANIFEST))?;
        if !has_omega {
            continue;
        }
        let config = if workspace == INSPECTOR {
            "lakefile.lean"
        } else {
            "lakefile.toml"
        };
        let content = required(workspace, content.as_deref(), dir.join(config).is_file())?;
        agreement(rows, workspace, content, has_omega)?;
    }
    fs::read(&toolchain).map_err(|e| pin_read_error(&toolchain, e))?;
    let mathlib = mathlib(rows)?.to_owned();
    Ok(Snapshot {
        identity: format!("sha256:{:x}", Sha256::digest(mathlib.as_bytes())),
        mathlib,
        omega: omega.cloned(),
    })
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn read(root: &Path) -> Result<Snapshot> {
    read_private(root, &root.join("tools"), &[])
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn read_private(
    root: &Path,
    tools: &Path,
    interfaces: &[(&str, PathBuf)],
) -> Result<Snapshot> {
    read_with(root, tools, |input| verify_snapshot(input, interfaces))
}

#[cfg(not(verus_keep_ghost))]
fn verify_snapshot(input: Vec<u8>, interfaces: &[(&str, PathBuf)]) -> Result<()> {
    const VERIFIER: &str = "TRURETURING_REG_MANIFEST";
    let program = interfaces
        .iter()
        .find(|(name, _)| *name == VERIFIER)
        .map(|(_, path)| path.as_os_str().to_owned())
        .or_else(|| env::var_os(VERIFIER))
        .filter(|s| !s.is_empty())
        .unwrap_or_else(|| "trureturing-reg-manifest".into());
    let exe = env::current_exe()?;
    let package = exe.parent().ok_or("missing runtime directory")?;
    let managed = package.join("managed");
    let mut cmd = command(program);
    cmd.current_dir(if managed.is_dir() { &managed } else { package });
    let output = process::run(&mut cmd, process::Check::Manifest(&input)).map_err(|e| {
        invalid(format!(
            "cannot run the installed Reg manifest verifier: {e}"
        ))
    })?;
    if output.status.success() {
        return Ok(());
    }
    let text = String::from_utf8_lossy(&output.stderr);
    let message = text.trim();
    if message.starts_with("REG-MANIFEST-") {
        Err(message.to_owned().into())
    } else {
        Err(invalid(message))
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
pub(super) mod tests {
    use super::*;

    #[test]
    fn revision_digits_match_lowercase_ascii_hex() {
        for byte in u8::MIN..=u8::MAX {
            let expected = byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte);
            assert_eq!(revision_digit(byte), expected, "{byte:02X}");
        }
    }

    fn git(name: &str) -> Value {
        json!({
            "type":"git", "name":name, "url":"https://example.invalid/git",
            "rev":"a".repeat(40), "inputRev":"v1", "subDir":null,
            "configFile":"lakefile.toml", "manifestFile":null, "inherited":true
        })
    }

    fn path(name: &str, dir: &str, file: &str, inherited: bool) -> Value {
        json!({"type":"path", "name":name, "dir":dir, "configFile":file,
               "manifestFile":"lake-manifest.json", "inherited":inherited})
    }

    fn write_manifest(root: &Path, workspace: &str, rows: &[Value]) -> Result<()> {
        let dir = root.join(workspace);
        fs::create_dir_all(&dir)?;
        let packages = match workspace {
            "" => ".lake/packages",
            REG => "../.lake/packages",
            _ => "../../.lake/packages",
        };
        fs::write(
            dir.join(MANIFEST),
            json!({"packagesDir":packages,"packages":rows}).to_string(),
        )?;
        Ok(())
    }

    pub(in crate::lake) fn fixture() -> Result<tempfile::TempDir> {
        let tmp = tempfile::tempdir()?;
        let root = tmp.path();
        fs::write(root.join("lean-toolchain"), "leanprover/lean4:v4.35.0\n")?;
        write_manifest(root, "", &[git("mathlib")])?;
        write_manifest(
            root,
            REG,
            &[
                git("mathlib"),
                path("trureturing", "..", "lakefile.toml", false),
                path(
                    "leanInspectorInterface",
                    "../tools/lean-inspector-interface",
                    "lakefile.toml",
                    false,
                ),
            ],
        )?;
        write_manifest(
            root,
            HOST,
            &[
                path("reg", "../../Reg", "lakefile.toml", false),
                path("leanInspector", "../lean-inspector", "lakefile.lean", false),
                path("trureturing", "../..", "lakefile.toml", true),
                path(
                    "leanInspectorInterface",
                    "../lean-inspector-interface",
                    "lakefile.toml",
                    true,
                ),
                git("mathlib"),
            ],
        )?;
        for workspace in [REG, HOST] {
            fs::write(
                root.join(workspace).join("lakefile.toml"),
                "name = 'fixture'\n",
            )?;
        }
        Ok(tmp)
    }

    #[test]
    fn pin_read_denial_names_the_file_without_reclassifying_other_errors() {
        let path = Path::new("/work tree/Reg/lake-manifest.json");
        let denied = pin_read_error(path, io::ErrorKind::PermissionDenied.into());
        assert_eq!(denied.kind(), io::ErrorKind::PermissionDenied);
        assert_eq!(denied.to_string(),
            "pin files are unreadable: Access to the path '/work tree/Reg/lake-manifest.json' is denied.");
        let missing = io::Error::from(io::ErrorKind::NotFound);
        let message = missing.to_string();
        assert_eq!(pin_read_error(path, missing).to_string(), message);
    }

    #[test]
    fn identity_hashes_only_the_resolved_mathlib_revision() -> Result<()> {
        let tmp = fixture()?;
        let root = tmp.path();
        let expected = "sha256:e33cdf9c7f7120b98e8c78408953e07f2ecd183006b5606df349b4c212acf43e";
        let snapshot = read(root)?;
        assert_eq!(snapshot.identity, expected);
        assert_eq!(snapshot.mathlib, "a".repeat(40));
        assert_eq!(snapshot.omega_revision(), None);
        snapshot.check_overrides(root)?;
        fs::write(root.join("lean-toolchain"), [0xffu8])?;
        assert_eq!(read(root)?.identity, expected);
        fs::remove_file(root.join("lean-toolchain"))?;
        assert!(read(root).is_err());
        let mut bad = git("mathlib");
        assert!(mathlib(&[]).is_err());
        assert!(mathlib(&[bad.clone(), bad.clone()]).is_err());
        for value in ["A".repeat(40), "1".repeat(39), "g".repeat(40)] {
            bad["rev"] = json!(value);
            assert!(mathlib(&[bad.clone()]).is_err());
        }
        Ok(())
    }

    #[test]
    fn git_multiplicity_nullable_fields_and_inheritance_must_match() -> Result<()> {
        let tmp = fixture()?;
        let root = tmp.path();
        let mut reg: Value = serde_json::from_slice(&fs::read(root.join(REG).join(MANIFEST))?)?;
        let rows = reg["packages"].as_array_mut().unwrap();
        rows.push(git("mathlib"));
        write_manifest(root, REG, rows)?;
        assert!(read(root)
            .unwrap_err()
            .to_string()
            .starts_with("REG-MANIFEST-GIT-AGREEMENT"));
        rows.pop();
        rows[0]["inherited"] = json!(false);
        write_manifest(root, REG, rows)?;
        assert!(read(root)
            .unwrap_err()
            .to_string()
            .starts_with("REG-MANIFEST-INHERITED"));
        rows[0] = git("mathlib");
        rows[0].as_object_mut().unwrap().remove("subDir");
        write_manifest(root, REG, rows)?;
        assert!(read(root)
            .unwrap_err()
            .to_string()
            .contains("missing subDir"));
        Ok(())
    }

    #[test]
    fn reg_can_inherit_a_root_path_only_under_its_relative_owner() -> Result<()> {
        let tmp = fixture()?;
        let root = tmp.path();
        write_manifest(
            root,
            "",
            &[git("mathlib"), path("Other", "lib", "lakefile.lean", false)],
        )?;
        read(root)?;
        let mut reg: Value = serde_json::from_slice(&fs::read(root.join(REG).join(MANIFEST))?)?;
        let rows = reg["packages"].as_array_mut().unwrap();
        rows.push(path("Other", "../lib", "lakefile.lean", true));
        write_manifest(root, REG, rows)?;
        read(root)?;
        rows.last_mut().unwrap()["dir"] = json!("lib");
        write_manifest(root, REG, rows)?;
        assert!(read(root)
            .unwrap_err()
            .to_string()
            .starts_with("REG-MANIFEST-PATH-AGREEMENT"));
        Ok(())
    }

    #[test]
    fn omega_requires_both_inspectors_but_is_absent_from_their_git_sets() -> Result<()> {
        let tmp = fixture()?;
        let root = tmp.path();
        let mut pin = git(OMEGA);
        pin["rev"] = json!("b".repeat(40));
        pin["scope"] = json!("owner");
        write_manifest(root, "", &[git("mathlib"), pin.clone()])?;
        let mut reg: Value = serde_json::from_slice(&fs::read(root.join(REG).join(MANIFEST))?)?;
        let rows = reg["packages"].as_array_mut().unwrap();
        rows.push(pin.clone());
        write_manifest(root, REG, rows)?;
        assert!(read(root)
            .unwrap_err()
            .to_string()
            .contains("REG-MANIFEST-MISSING"));
        let owner = path("trureturing", "../..", "lakefile.toml", false);
        write_manifest(
            root,
            INSPECTOR,
            &[
                git("mathlib"),
                owner.clone(),
                path(
                    "leanInspectorInterface",
                    "../lean-inspector-interface",
                    "lakefile.toml",
                    false,
                ),
            ],
        )?;
        write_manifest(root, INTERFACE, &[git("mathlib"), owner.clone()])?;
        fs::write(root.join(INSPECTOR).join("lakefile.lean"), "")?;
        fs::write(root.join(INTERFACE).join("lakefile.toml"), "")?;
        let snapshot = read(root)?;
        assert_eq!(snapshot.omega_revision(), pin["rev"].as_str());
        assert_eq!(snapshot.omega.as_ref(), Some(&pin));
        assert_eq!(
            snapshot.check_overrides(root).unwrap_err().to_string(),
            "Missing tools/lean-inspector-reg/.lake/package-overrides.json. Run make install-tools"
        );
        write_manifest(root, INTERFACE, &[git("mathlib"), owner, pin.clone()])?;
        assert!(read(root)
            .unwrap_err()
            .to_string()
            .starts_with("REG-MANIFEST-GIT-AGREEMENT"));
        let mut bad = pin;
        bad["inputRev"] = Value::Null;
        assert!(omega(&json!({"packagesDir":".lake/packages"}), &[bad]).is_err());
        Ok(())
    }

    #[test]
    fn pinned_reg_gets_exact_text_and_cannot_bypass_inspector_checks() -> Result<()> {
        let tmp = fixture()?;
        let root = tmp.path();
        fs::create_dir_all(root.join(".config/mise/conf.d"))?;
        fs::write(root.join(COMPONENT), "")?;
        fs::write(root.join(REG).join(MANIFEST), "{ }\n")?;
        read_with(root, &root.join("tools"), |input| {
            let snapshot: Value = serde_json::from_slice(&input)?;
            assert_eq!(
                snapshot,
                json!({
                    "root_manifest": fs::read_to_string(root.join(MANIFEST))?,
                    "reg_manifest": "{ }\n", "reg_lakefile": "name = 'fixture'\n"
                })
            );
            Ok(())
        })?;
        let err = read_with(root, &root.join("tools"), |_| {
            Err("REG-MANIFEST-TEST".into())
        })
        .unwrap_err();
        assert_eq!(err.to_string(), "REG-MANIFEST-TEST");
        fs::remove_file(root.join(HOST).join(MANIFEST))?;
        assert!(read_with(root, &root.join("tools"), |_| Ok(()))
            .unwrap_err()
            .to_string()
            .contains(HOST));
        fs::remove_file(root.join(REG).join(MANIFEST))?;
        assert!(
            read_with(root, &root.join("tools"), |_| panic!("unexpected verifier"))
                .unwrap_err()
                .to_string()
                .starts_with("REG-MANIFEST-MISSING")
        );
        Ok(())
    }
}
