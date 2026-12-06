#![cfg(not(verus_keep_ghost))]

use crate::policy::{
    complete_scope, exact_oid, interface_override, retire_after_prepare, workspace_pins, Workspace,
};
use crate::reg_manifest::{
    encode, indexed, parse, registered_interface, Manifest, Package, Result, Source, INTERFACE,
};
use serde::Serialize;
use std::collections::BTreeMap;
use std::fs::{self, FileType};
use std::io::{ErrorKind, Write};
use std::path::{Path, PathBuf};
use std::process::ExitCode;

const VERSION: &str = "1.3.0";
const OMEGA: &str = "omegamath";
const REG_PIN: &str = ".config/mise/conf.d/reg-interface.toml";
const MANIFEST: &str = "lake-manifest.json";
const OVERRIDES: &str = "package-overrides.json";

#[derive(Clone, Copy)]
enum Mode {
    Prepare,
    Check,
}

const WORKSPACES: [(Workspace, &str); 3] = [
    (Workspace::Inspector, "lean-inspector"),
    (Workspace::RegInspector, "lean-inspector-reg"),
    (Workspace::Bundled, "lean-inspector-interface"),
];

struct Pins {
    omega: Option<Package>,
    interface: Option<Package>,
}

#[derive(Serialize)]
struct Overrides<'a> {
    version: &'a str,
    packages: Vec<&'a Package>,
}

fn kind(path: &Path) -> Result<Option<FileType>> {
    match fs::symlink_metadata(path) {
        Ok(metadata) => Ok(Some(metadata.file_type())),
        Err(error) if error.kind() == ErrorKind::NotFound => Ok(None),
        Err(error) => Err(format!("{}: {error}", path.display()).into()),
    }
}

fn regular_file(path: &Path) -> Result<bool> {
    match kind(path)? {
        Some(kind) if kind.is_file() => Ok(true),
        None => Ok(false),
        _ => Err(format!("expected a regular file at {}", path.display()).into()),
    }
}

fn require_file(path: &Path) -> Result<()> {
    if !regular_file(path)? {
        return Err(format!("missing {}", path.display()).into());
    }
    Ok(())
}

fn directory_or_absent(path: &Path) -> Result<()> {
    if kind(path)?.is_some_and(|kind| !kind.is_dir()) {
        return Err(format!("expected a directory at {}", path.display()).into());
    }
    Ok(())
}

fn staging_directory(path: &Path) -> Result<PathBuf> {
    let absolute = std::path::absolute(path)?;
    let mut directory = PathBuf::new();
    // Check each prefix without trailing separators and before traversing the next component.
    for component in absolute.components() {
        directory.push(component.as_os_str());
        directory_or_absent(&directory)?;
    }
    Ok(directory)
}

fn read_manifest(path: &Path) -> Result<Manifest> {
    require_file(path)?;
    parse(&fs::read(path)?).map_err(|error| format!("{}: {error}", path.display()).into())
}

fn select(root: &Path, mode: Mode) -> Result<Option<Pins>> {
    let root_path = root.join(MANIFEST);
    if matches!(mode, Mode::Prepare) && !regular_file(&root_path)? {
        // Sparse bootstrap installs the archive without Lean inputs.
        return Ok(None);
    }
    let Manifest {
        version,
        packages_dir,
        packages,
    } = read_manifest(&root_path)?;
    let mut packages = indexed(packages)?;
    let interface = if regular_file(&root.join(REG_PIN))? {
        let reg = root.join("Reg");
        let manifest = read_manifest(&reg.join(MANIFEST))?;
        let lakefile = reg.join("lakefile.toml");
        require_file(&lakefile)?;
        if manifest.version.as_deref() != Some(VERSION) {
            return Err(format!("{} requires Lake {VERSION}", reg.join(MANIFEST).display()).into());
        }
        Some(registered_interface(
            &packages,
            manifest,
            &fs::read_to_string(lakefile)?,
        )?)
    } else {
        None
    };
    let omega = packages.remove(OMEGA);
    if let Some(package) = &omega {
        let valid = matches!(&package.source,
            Source::Git { rev, sub_dir: None, input_rev: Some(input_rev), .. }
            if exact_oid(rev.as_bytes()) && !input_rev.trim().is_empty());
        if !valid || packages_dir.as_deref() != Some(".lake/packages") {
            return Err(
                "root omegamath requires one Git pin with a resolved OID in .lake/packages".into(),
            );
        }
    }
    if (omega.is_some() || interface.is_some()) && version.as_deref() != Some(VERSION) {
        return Err(format!("{} requires Lake {VERSION}", root_path.display()).into());
    }
    Ok(Some(Pins {
        omega: omega.map(inherited),
        interface: interface.and_then(|package| {
            let is_git = matches!(package.source, Source::Git { .. });
            interface_override(package, is_git).map(inherited)
        }),
    }))
}

fn inherited(mut package: Package) -> Package {
    package.inherited = true;
    package
}

fn prepare(path: &Path, expected: &Overrides<'_>) -> Result<()> {
    if expected.packages.is_empty() {
        if kind(path)?.is_some() {
            fs::remove_file(path)?;
        }
        return Ok(());
    }
    let mut bytes = serde_json::to_vec_pretty(expected)?;
    bytes.push(b'\n');
    if kind(path)?.is_some_and(|kind| kind.is_file()) && fs::read(path)? == bytes {
        return Ok(());
    }
    let parent = path.parent().expect("override directory");
    fs::create_dir_all(parent)?;
    let mut staged = tempfile::NamedTempFile::new_in(parent)?;
    staged.write_all(&bytes)?;
    staged.persist(path)?;
    Ok(())
}

fn compatible_version(version: Option<&str>, includes_interface: bool) -> bool {
    if includes_interface {
        return version == Some(VERSION);
    }
    // Keep the legacy Omega validator's canonical 1.MINOR.PATCH versions.
    let Some(version) = version else { return false };
    let mut parts = version.split('.');
    parts.next() == Some("1")
        && (0..2).all(|_| {
            parts.next().is_some_and(|part| {
                part.parse::<i32>()
                    .is_ok_and(|number| number >= 0 && number.to_string() == part)
            })
        })
        && parts.next().is_none()
}

fn check(path: &Path, expected: &Overrides<'_>) -> Result<()> {
    if expected.packages.is_empty() {
        if kind(path)?.is_some() {
            return Err("unexpected package overrides".into());
        }
        return Ok(());
    }
    let observed = read_manifest(path)?;
    let includes_interface = expected
        .packages
        .iter()
        .any(|package| package.name == INTERFACE);
    if !compatible_version(observed.version.as_deref(), includes_interface) {
        return Err("unsupported Lake package override schema".into());
    }
    let observed = indexed(observed.packages)?;
    let mut expected_by_name = expected.packages.clone();
    expected_by_name.sort_unstable_by_key(|package| &package.name);
    if !complete_scope(&encode(expected_by_name)?, &encode(observed.values())?) {
        return Err("expected exactly the inherited Git entries from the host locks".into());
    }
    Ok(())
}

const OMEGA_LIBRARIES: [&str; 5] = [
    "OmegaBuild",
    "OmegaChecks",
    "OmegaInit",
    "OmegaMath",
    "OmegaMathlib",
];

fn remove_if_present(path: &Path) -> Result<()> {
    match fs::remove_file(path) {
        Ok(()) => Ok(()),
        Err(error) if error.kind() == ErrorKind::NotFound => Ok(()),
        Err(error) => Err(format!("{}: {error}", path.display()).into()),
    }
}

fn retire_module(module: &Path) -> Result<()> {
    if !kind(module)?.is_some_and(|kind| kind.is_file()) {
        return Ok(());
    }
    // Keep the import file until all companion artifacts have been removed.
    for extension in [
        "olean.server",
        "olean.private",
        "ilean",
        "ir.sig",
        "ir",
        "trace",
        "olean",
    ] {
        remove_if_present(&module.with_extension(format!("{extension}.hash")))?;
        remove_if_present(&module.with_extension(extension))?;
    }
    Ok(())
}

fn retire_namespace(directory: &Path) -> Result<()> {
    if !kind(directory)?.is_some_and(|kind| kind.is_dir()) {
        return Ok(());
    }
    for entry in fs::read_dir(directory)? {
        let entry = entry?;
        let kind = entry.file_type()?;
        if kind.is_dir() {
            retire_namespace(&entry.path())?;
        } else if kind.is_file() && entry.path().extension().is_some_and(|ext| ext == "olean") {
            retire_module(&entry.path())?;
        }
    }
    Ok(())
}

fn retire_host_omega(root: &Path) -> Result<()> {
    for backend in ["", "omega-reference", "omega-strict", "omega-common"] {
        for workspace in ["", "reg", "leanInspectorInterface"] {
            let relative = Path::new(".lake/build")
                .join(backend)
                .join(workspace)
                .join("lib/lean");
            let mut directory = root.to_path_buf();
            let mut present = true;
            // Every ancestor must be a real directory. Never traverse linked build trees.
            for component in relative.components() {
                directory.push(component.as_os_str());
                if !kind(&directory)?.is_some_and(|kind| kind.is_dir()) {
                    present = false;
                    break;
                }
            }
            if present {
                for library in OMEGA_LIBRARIES {
                    retire_module(&directory.join(format!("{library}.olean")))?;
                    retire_namespace(&directory.join(library))?;
                }
            }
        }
    }
    Ok(())
}

fn process(root: PathBuf, tools: Option<PathBuf>, mode: Mode) -> Result<BTreeMap<String, String>> {
    let root = root.canonicalize()?;
    directory_or_absent(&root)?;
    let Some(Pins { omega, interface }) = select(&root, mode)? else {
        return Ok(BTreeMap::new());
    };
    let staged = tools.is_some();
    let tools = if let Some(staged) = tools {
        staging_directory(&staged)?
    } else {
        let active = root.join("tools");
        directory_or_absent(&active)?;
        active
    };
    let mut work = Vec::new();
    for (workspace, name) in WORKSPACES {
        let directory = tools.join(name);
        let lake = directory.join(".lake");
        let (omega, interface) = workspace_pins(workspace, omega.as_ref(), interface.as_ref());
        let packages: Vec<_> = omega.into_iter().chain(interface).collect();
        directory_or_absent(&directory)?;
        directory_or_absent(&lake)?;
        if !packages.is_empty() {
            require_file(&directory.join(MANIFEST))?;
        }
        work.push((
            lake.join(OVERRIDES),
            Overrides {
                version: VERSION,
                packages,
            },
        ));
    }
    for (path, expected) in work {
        let result = match mode {
            Mode::Prepare => prepare(&path, &expected),
            Mode::Check => check(&path, &expected),
        };
        result.map_err(|error| format!("{}: {error}", path.display()))?;
    }
    if matches!(mode, Mode::Prepare) && retire_after_prepare(staged, omega.is_some()) {
        retire_host_omega(&root)?;
    }
    Ok(omega
        .into_iter()
        .chain(interface)
        .map(|package| {
            let Source::Git { rev, .. } = package.source else {
                unreachable!("selected Git locks")
            };
            (package.name, rev)
        })
        .collect())
}

pub(super) fn prepare_and_check(target: &Path) -> Result<()> {
    process(target.into(), None, Mode::Prepare)?;
    process(target.into(), None, Mode::Check)?;
    Ok(())
}

pub fn run() -> ExitCode {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    if let [command, phase, source, target, _base, _reference] = args.as_slice() {
        if command == "prepare-contributor" {
            return crate::contributor::run(
                phase.to_str().unwrap_or(""),
                Path::new(source),
                Path::new(target),
            );
        }
    }
    if args.len() == 1 && args[0] == "--version" {
        println!("trureturing-reg-workspace {}", env!("CARGO_PKG_VERSION"));
        return ExitCode::SUCCESS;
    }
    if let [mode, root, distribution] = args.as_slice() {
        if mode == "check-materialized"
            || mode == "restore-materialized"
            || mode == "admit-materialized"
            || mode == "check-materialized-pins"
        {
            return match crate::materialized::restore(
                Path::new(root),
                Path::new(distribution),
                mode.to_str().unwrap(),
            ) {
                Ok(()) => {
                    println!("{{}}");
                    ExitCode::SUCCESS
                }
                Err(error) => {
                    eprintln!("Reg workspace: {error}");
                    ExitCode::FAILURE
                }
            };
        }
    }
    let (mode, root, tools) = match args.as_slice() {
        [mode, root] if mode == "prepare" => (Mode::Prepare, root, None),
        [mode, root, tools] if mode == "prepare" => (Mode::Prepare, root, Some(tools.into())),
        [mode, root] if mode == "check" => (Mode::Check, root, None),
        _ => {
            eprintln!("usage: trureturing-reg-workspace prepare HOST_ROOT [STAGED_TOOLS_DIR]");
            eprintln!("       trureturing-reg-workspace check HOST_ROOT");
            return ExitCode::from(2);
        }
    };
    match process(root.into(), tools, mode).and_then(|pins| Ok(serde_json::to_string(&pins)?)) {
        Ok(pins) => {
            println!("{pins}");
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("Reg workspace: {error}");
            ExitCode::FAILURE
        }
    }
}
