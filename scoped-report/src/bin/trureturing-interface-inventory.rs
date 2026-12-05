#[path = "../omega_interface.rs"]
mod omega_interface;
#[path = "../policy.rs"]
mod policy;
#[path = "../reg_manifest.rs"]
mod reg_manifest;

#[path = "../protected_interface.rs"]
mod protected_interface;

use serde::Serialize;
use serde_json::Value;
use std::error::Error;
use std::fs;
use std::io::ErrorKind;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

const REPOSITORY: &str = "https://github.com/the-omega-institute/trureturing-harness-lean";
const PACKAGE: &str = ".lake/packages/leanInspectorInterface";
const SOURCES: &str = "tools/lean-inspector-interface/LeanInformationAuditInterface";
const CONFIG: &str = "reg-interface/lakefile.lean";
const BUILD: &str = "lean-inspector/reg-interface";

type Result<T> = std::result::Result<T, Box<dyn Error>>;

fn git(dir: &Path, args: &[&str]) -> Result<Vec<u8>> {
    let output = Command::new("git").arg("-C").arg(dir).args(args).output()?;
    if !output.status.success() {
        return Err(String::from_utf8_lossy(&output.stderr)
            .trim()
            .to_owned()
            .into());
    }
    Ok(output.stdout)
}

fn lines0(bytes: &[u8]) -> Result<Vec<&str>> {
    let mut names: Vec<_> = std::str::from_utf8(bytes)?
        .split_terminator('\0')
        .filter(|path| path.ends_with(".lean"))
        .collect();
    names.sort_unstable();
    Ok(names)
}

// Lake can describe output files before the first build has created them.
fn resolved_path(path: &Path) -> Result<PathBuf> {
    match fs::symlink_metadata(path) {
        Ok(_) => Ok(path.canonicalize()?),
        Err(error) if error.kind() == ErrorKind::NotFound => {
            let parent = path.parent().ok_or("missing path parent")?;
            let file = path.file_name().ok_or("missing path name")?;
            Ok(resolved_path(parent)?.join(file))
        }
        Err(error) => Err(error.into()),
    }
}

fn check_lake_paths(root: &Path, files: &[&str]) -> Result<()> {
    let source_root = Path::new("tools/lean-inspector-interface");
    let lib = root.join(".lake/build").join(BUILD).join("lib/lean");
    let mut cmd = Command::new("lake");
    cmd.current_dir(root.join("Reg")).args([
        "script",
        "run",
        "leanInspectorInterface/interfacePaths",
    ]);
    let mut expected = Vec::new();
    for file in files {
        let relative = Path::new(file).strip_prefix(source_root)?;
        let module = relative.with_extension("");
        let name = module
            .to_str()
            .ok_or("invalid module path")?
            .replace('/', ".");
        cmd.arg(name);
        expected.push(serde_json::to_vec(&[
            root.join(PACKAGE).join(file),
            lib.join(relative.with_extension("olean")),
        ])?);
    }
    let output = cmd.output()?;
    if !output.status.success() {
        return Err(String::from_utf8_lossy(&output.stderr)
            .trim()
            .to_owned()
            .into());
    }
    let rows: Vec<[PathBuf; 2]> = serde_json::from_slice(&output.stdout)?;
    let mut observed = Vec::new();
    for [source, olean] in rows {
        observed.push(serde_json::to_vec(&[
            resolved_path(&source)?,
            resolved_path(&olean)?,
        ])?);
    }
    if !policy::complete_scope(&expected, &observed) {
        return Err(
            "the active Lake workspace resolved different interface sources or outputs".into(),
        );
    }
    Ok(())
}

#[derive(Serialize)]
struct Inventory {
    revision: String,
    source_dir: PathBuf,
    config_dir: PathBuf,
    build: &'static str,
    sources: Vec<PathBuf>,
    #[serde(skip)]
    ledger_sources: Vec<LedgerSource>,
}

#[derive(Serialize)]
struct LedgerSource {
    path: String,
    bytes: Vec<u8>,
}

fn inventory(root: &Path) -> Result<Inventory> {
    let root = root.canonicalize()?;
    let manifest: Value = serde_json::from_slice(&fs::read(root.join("Reg/lake-manifest.json"))?)?;
    if protected_interface::is_path(&manifest) {
        return protected_interface::inventory(&root);
    }
    let packages = manifest["packages"]
        .as_array()
        .ok_or("missing Lake packages")?;
    let mut matching = packages
        .iter()
        .filter(|dep| dep["name"] == "leanInspectorInterface");
    let dep = matching.next().ok_or("missing interface dependency")?;
    if matching.next().is_some()
        || manifest["packagesDir"] != "../.lake/packages"
        || dep["type"] != "git"
        || dep["subDir"] != "reg-interface"
        || dep["url"] != REPOSITORY
        || dep["configFile"] != "lakefile.lean"
        || dep["inherited"] != false
    {
        return Err("unexpected interface package, source or location".into());
    }
    let rev = dep["rev"].as_str().ok_or("missing interface revision")?;
    if !policy::exact_oid(rev.as_bytes()) || dep["inputRev"] != rev {
        return Err("interface requires an exact commit".into());
    }
    let checkout = root.join(PACKAGE);
    if checkout.canonicalize()? != checkout {
        return Err("interface checkout must be inside the declared packages directory".into());
    }

    let mut expected = vec![
        REPOSITORY.as_bytes().to_vec(),
        rev.as_bytes().to_vec(),
        checkout
            .to_str()
            .ok_or("invalid checkout path")?
            .as_bytes()
            .to_vec(),
    ];
    let mut observed = Vec::new();
    for args in [
        &["remote", "get-url", "origin"][..],
        &["rev-parse", "HEAD"][..],
        &["rev-parse", "--show-toplevel"][..],
    ] {
        let value = git(&checkout, args)?;
        observed.push(std::str::from_utf8(&value)?.trim_end().as_bytes().to_vec());
    }
    let expected_tree = git(
        &checkout,
        &["ls-tree", "-rz", "--name-only", rev, "--", SOURCES],
    )?;
    let working_tree = git(
        &checkout,
        &["ls-files", "-z", "--cached", "--others", "--", SOURCES],
    )?;
    let files = lines0(&expected_tree)?;
    if files.is_empty() || files != lines0(&working_tree)? {
        return Err("interface source set differs from the pinned tree".into());
    }
    for path in std::iter::once(CONFIG).chain(files.iter().copied()) {
        let actual = checkout.join(path);
        if actual.canonicalize()? != actual || !actual.is_file() {
            return Err(format!("invalid interface file {path}").into());
        }
        expected.push(git(
            &checkout,
            &["cat-file", "blob", &format!("{rev}:{path}")],
        )?);
        observed.push(fs::read(actual)?);
    }
    if !policy::complete_scope(&expected, &observed) {
        return Err(
            "checkout, package configuration or interface bytes differ from the pin".into(),
        );
    }

    check_lake_paths(&root, &files)?;
    // The checked source blobs follow the checkout identity and package configuration.
    let blobs = expected.split_off(expected.len() - files.len());
    let ledger_sources = files
        .iter()
        .copied()
        .zip(blobs)
        .map(|(name, bytes)| LedgerSource {
            path: name.to_owned(),
            bytes,
        })
        .collect();
    Ok(Inventory {
        revision: rev.to_owned(),
        source_dir: Path::new(PACKAGE).join("tools/lean-inspector-interface"),
        config_dir: Path::new(PACKAGE).join("reg-interface"),
        build: BUILD,
        sources: files
            .iter()
            .map(|name| Path::new(PACKAGE).join(name))
            .collect(),
        ledger_sources,
    })
}

fn main() -> ExitCode {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let result = match args.as_slice() {
        [mode] if mode == "--protected-ledger-sources" => {
            serde_json::from_reader::<_, protected_interface::Inputs>(std::io::stdin().lock())
                .map_err(Into::into)
                .and_then(|input| input.ledger())
                .and_then(|rows| Ok(serde_json::to_string(&rows)?))
        }
        [root] => {
            inventory(Path::new(root)).and_then(|inventory| Ok(serde_json::to_string(&inventory)?))
        }
        [mode, root] if mode == "--ledger-sources" => {
            let root = Path::new(root);
            let read = || -> Result<Vec<LedgerSource>> {
                let manifest: Value =
                    serde_json::from_slice(&fs::read(root.join("Reg/lake-manifest.json"))?)?;
                if protected_interface::is_path(&manifest) {
                    return protected_interface::Inputs::read(root)?.ledger();
                }
                Ok(inventory(root)?.ledger_sources)
            };
            read().and_then(|rows| Ok(serde_json::to_string(&rows)?))
        }
        [mode, root] if mode == "--omega-layout" => omega_interface::layout(Path::new(root))
            .and_then(|value| Ok(serde_json::to_string(&value)?)),
        _ => {
            eprintln!(
                "usage: trureturing-interface-inventory [--omega-layout|--ledger-sources] HOST_ROOT | --protected-ledger-sources"
            );
            return ExitCode::from(2);
        }
    };
    match result {
        Ok(json) => {
            println!("{json}");
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("interface inventory: {error}");
            ExitCode::FAILURE
        }
    }
}
