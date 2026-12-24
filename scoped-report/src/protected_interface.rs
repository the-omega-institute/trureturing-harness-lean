//! Read the Reg interface ledger from release-authenticated data.
use crate::{Inventory, LedgerSource, Result, policy, reg_manifest};
use serde::Deserialize;
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{
    fs,
    io::ErrorKind,
    path::{Path, PathBuf},
};

const DIRECTORY: &str = "tools/lean-inspector-interface";
const PROFILE: &str = "Meta/inspector-manifests/mise.toml";
const INSPECTOR: &str = "http:trureturing-compiled-judge-runtime";
const GIT_INTERFACE: &str = "6d62d51d68b590b4d7aece5cfe095c9bd086d0fc";
const ORIGINAL: &str = include_str!("../interfaces/inspector-164.toml");
const REISSUED: &str = include_str!("../interfaces/inspector-839-from-164.toml");
const CACHE: &str = ".lake/packages/trureturing-interface-inventory/inspector-164";

macro_rules! member {
    ($name:literal) => {
        (
            $name,
            include_bytes!(concat!("../../tools/lean-inspector-interface/", $name)).as_slice(),
        )
    };
}

// All seven members also occur byte-for-byte in the original pr.110 tools archive.
const FILES: &[(&str, &[u8])] = &[
    member!("LeanInformationAuditInterface/Contract/Analysis/Source.lean"),
    member!("LeanInformationAuditInterface/Contract/Catalog.lean"),
    member!("LeanInformationAuditInterface/Contract/Core.lean"),
    member!("LeanInformationAuditInterface/Contract/Implementation.lean"),
    member!("LeanInformationAuditInterface/Contract/Registration.lean"),
    member!("lake-manifest.json"),
    member!("lakefile.toml"),
];

// Digests of the members of tools pr.110 and the pr.164 and pr.839.from.164 archives.
const RELEASED_DIGESTS: [&str; 7] = [
    "2c93efb167651ec3e3087d87885733abbb1e97daf0c01a824109645840bca68e",
    "ed42dc91a4ac6075fdbe3450bf8036f2f6edda52052bd9e4777471ebd4cb5210",
    "ed49c3c95fb453b270ddb32d14bc3160f474d9db2b254d492ab78cda5f872efa",
    "06f2fd408fc12c3e3973de2893460aac2da48dc2c37b7be972eabb1c6b646a44",
    "70d1ce9bb15cb27c9d823c1cfe7801c159dcd44e2ede8396b298e08544220a45",
    "3400c0935784e08f9af982682e941201f43bf584eacdc86ad4876050c5d8abdb",
    "7644a650886c46b723e2c5121bc02f90312aefa435e51d098e3a9c922f0f17d7",
];

fn source(profile: &str) -> Result<&str> {
    profile
        .lines()
        .next()
        .and_then(|line| line.strip_prefix("# Source "))
        .ok_or_else(|| "Inspector source revision differs from the release".into())
}

fn matches_profile(given: &toml::Table, profile: &str) -> Result<bool> {
    let issued: toml::Table = toml::from_str(profile)?;
    let package = given.get("tools").and_then(|tools| tools.get(INSPECTOR));
    let selector = issued.get("tools").and_then(|tools| tools.get(INSPECTOR));
    Ok(package.is_some() && package == selector && given.get("vars") == issued.get("vars"))
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Inputs {
    reg_lakefile: String,
    reg_manifest: String,
    root_manifest: String,
    inspector_profile: String,
}

impl Inputs {
    pub fn read(root: &Path) -> Result<Self> {
        Ok(Self {
            reg_lakefile: fs::read_to_string(root.join("Reg/lakefile.toml"))?,
            reg_manifest: fs::read_to_string(root.join("Reg/lake-manifest.json"))?,
            root_manifest: fs::read_to_string(root.join("lake-manifest.json"))?,
            inspector_profile: fs::read_to_string(root.join(PROFILE))?,
        })
    }

    fn verify(self) -> Result<String> {
        if FILES.len() != RELEASED_DIGESTS.len()
            || FILES
                .iter()
                .zip(RELEASED_DIGESTS)
                .any(|((_, bytes), expected)| format!("{:x}", Sha256::digest(bytes)) != expected)
        {
            return Err("interface member differs from its authenticated archive".into());
        }
        let manifest: Value = serde_json::from_str(&self.reg_manifest)?;
        reg_manifest::validate(reg_manifest::Snapshot {
            reg_lakefile: self.reg_lakefile,
            reg_manifest: self.reg_manifest,
            root_manifest: self.root_manifest,
        })?;
        let owner = manifest["packages"]
            .as_array()
            .unwrap()
            .iter()
            .find(|row| row["name"] == "leanInspectorInterface")
            .ok_or("missing Reg interface")?;
        // validate() bound the direct declaration, lock and inherited packages.
        let legacy = owner["type"] == "path";
        let known_git = owner["type"] == "git" && owner["rev"] == GIT_INTERFACE;
        let given: toml::Table = toml::from_str(&self.inspector_profile)?;
        let revision = source(&self.inspector_profile)?;
        let original = source(ORIGINAL)?;
        let reissued = source(REISSUED)?;
        if revision != original && revision != reissued {
            return Err("Inspector source revision differs from the release".into());
        }
        // The typed manifest drops fields from the other variant. Check the raw entry.
        let git_fields = ["url", "rev", "inputRev", "subDir"];
        if (legacy && git_fields.iter().any(|k| owner.get(k).is_some()))
            || (!legacy && owner.get("dir").is_some())
        {
            return Err("mixed Reg interface source declarations".into());
        }
        let bound = policy::paired_inspector(
            revision.as_bytes(),
            original.as_bytes(),
            reissued.as_bytes(),
            matches_profile(&given, ORIGINAL)?,
            matches_profile(&given, REISSUED)?,
        );
        if !policy::authenticated_interface(legacy, known_git, bound) {
            return Err(
                "Reg interface sources have no matching published Inspector identity".into(),
            );
        }
        Ok(revision.to_owned())
    }

    pub fn ledger(self) -> Result<Vec<LedgerSource>> {
        self.verify()?;
        Ok(ledger())
    }
}

fn ledger() -> Vec<LedgerSource> {
    FILES
        .iter()
        .filter(|(name, _)| name.ends_with(".lean"))
        .map(|(name, bytes)| LedgerSource {
            path: format!("{DIRECTORY}/{name}"),
            bytes: bytes.to_vec(),
        })
        .collect()
}

pub fn is_path(manifest: &Value) -> bool {
    manifest["packages"].as_array().is_some_and(|rows| {
        rows.iter()
            .any(|row| row["name"] == "leanInspectorInterface" && row["type"] == "path")
    })
}

// A dangling link, even at an intermediate component, is not an absent checkout.
fn absent(root: &Path, relative: &str) -> Result<bool> {
    let mut path = root.to_owned();
    for component in Path::new(relative) {
        path.push(component);
        match fs::symlink_metadata(&path) {
            Ok(meta) if meta.is_dir() => (),
            Ok(_) => return Err(format!("invalid interface directory: {}", path.display()).into()),
            Err(error) if error.kind() == ErrorKind::NotFound => return Ok(true),
            Err(error) => return Err(error.into()),
        }
    }
    Ok(false)
}

pub fn ledger_sources(root: &Path) -> Result<Vec<LedgerSource>> {
    let root = root.canonicalize()?;
    let manifest: Value = serde_json::from_slice(&fs::read(root.join("Reg/lake-manifest.json"))?)?;
    if is_path(&manifest) {
        return Inputs::read(&root)?.ledger();
    }
    let missing = absent(&root, crate::PACKAGE)?;
    if !missing {
        return Ok(crate::inventory(&root)?.ledger_sources);
    }
    let known_git = manifest["packages"].as_array().is_some_and(|rows| {
        rows.iter().any(|row| {
            row["name"] == "leanInspectorInterface"
                && row["type"] == "git"
                && row["rev"] == GIT_INTERFACE
                && row.get("dir").is_none()
        })
    });
    if !policy::use_released_ledger(known_git, missing, !absent(&root, DIRECTORY)?) {
        return Err("missing interface checkout has no unambiguous released source".into());
    }
    for name in [
        "Reg/lakefile.toml",
        "Reg/lake-manifest.json",
        "lake-manifest.json",
        PROFILE,
    ] {
        let path = root.join(name);
        if !path.is_file() || path.canonicalize()? != path {
            return Err(format!("invalid interface registration: {name}").into());
        }
    }
    Inputs::read(&root)?.ledger()
}

fn check_present(base: &Path, dir: &Path) -> Result<usize> {
    let mut count = 0;
    for entry in fs::read_dir(dir)? {
        let entry = entry?;
        let path = entry.path();
        let kind = entry.file_type()?;
        if kind.is_dir() {
            // Lake may have created its own build state beside the package.
            if path == base.join(".lake") {
                continue;
            }
            count += check_present(base, &path)?;
        } else {
            let rel = path
                .strip_prefix(base)?
                .to_str()
                .ok_or("non-UTF8 interface member")?;
            let known = FILES.iter().find(|(name, _)| *name == rel);
            if let Some((_, expected)) = known {
                if !kind.is_file() || fs::read(&path)? != *expected {
                    return Err(format!("interface member differs from its release: {rel}").into());
                }
                count += 1;
            } else if kind.is_symlink() || path.extension().is_some_and(|ext| ext == "lean") {
                return Err(format!("unexpected interface member: {rel}").into());
            }
        }
    }
    Ok(count)
}

fn available(root: &Path, relative: &Path) -> Result<usize> {
    let dir = root.join(relative);
    match fs::symlink_metadata(&dir) {
        Ok(_) if dir.canonicalize()? == dir => check_present(&dir, &dir),
        Ok(_) => Err("interface sources must be in the declared directory".into()),
        Err(err) if err.kind() == ErrorKind::NotFound => Ok(0),
        Err(err) => Err(err.into()),
    }
}

fn package_dir(root: &Path) -> Result<PathBuf> {
    if available(root, Path::new(DIRECTORY))? == FILES.len() {
        return Ok(DIRECTORY.into());
    }
    let relative = Path::new(CACHE);
    let dest = root.join(relative);
    // The private projection exposes real source files to callers of the path inventory.
    // Keep the original logical paths for protected ledger output.
    let mut parent = root.to_owned();
    for name in relative.parent().ok_or("missing cache parent")? {
        parent.push(name);
        match fs::create_dir(&parent) {
            Ok(()) => (),
            Err(e) if e.kind() == ErrorKind::AlreadyExists => (),
            Err(e) => return Err(e.into()),
        }
        if parent.canonicalize()? != parent || !parent.is_dir() {
            return Err("invalid interface cache parent".into());
        }
    }
    if !dest.try_exists()? {
        let stage = tempfile::tempdir_in(&parent)?;
        for (name, bytes) in FILES {
            let file = stage.path().join(name);
            fs::create_dir_all(file.parent().ok_or("missing member directory")?)?;
            fs::write(file, bytes)?;
        }
        if let Err(error) = fs::rename(stage.path(), &dest) {
            if !dest.is_dir() {
                return Err(error.into());
            }
        }
    }
    if available(root, relative)? != FILES.len() {
        return Err("incomplete published interface projection".into());
    }
    Ok(relative.into())
}

pub fn inventory(root: &Path) -> Result<Inventory> {
    let revision = Inputs::read(root)?.verify()?;
    let source = package_dir(root)?;
    let sources = FILES
        .iter()
        .filter(|(name, _)| name.ends_with(".lean"))
        .map(|(name, _)| source.join(name))
        .collect();
    Ok(Inventory {
        revision,
        config_dir: source.clone(),
        source_dir: source,
        build: "lean-inspector/interface",
        sources,
        ledger_sources: ledger(),
    })
}
