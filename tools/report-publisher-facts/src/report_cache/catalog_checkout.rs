//! Read the pinned checkout for catalog siblings, one lane, or the full Report plan.
#![cfg(not(verus_keep_ghost))]
use super::{batch::canonical, catalog_policy::starts_object};
use crate::interface_binding::runtime::{self as interface, Binding};
use serde::{
    de::{DeserializeOwned, IgnoredAny},
    Deserialize, Serialize,
};
use serde_json::Value;
use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs, io,
    path::{Path, PathBuf},
    process::{Command, Output, Stdio},
};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
pub(in crate::report_cache) fn publication_mathlib(root: &Path) -> Result<String> {
    Ok(mathlib_pin(root)?.0)
}

pub(super) fn mathlib_pin(root: &Path) -> Result<(String, String)> {
    let manifest = crate::unique_json::decode(&fs::read(root.join("lake-manifest.json"))?)?;
    let mut packages = manifest["packages"]
        .as_array()
        .ok_or("missing packages")?
        .iter()
        .filter(|p| p["name"] == "mathlib");
    let package = packages.next().ok_or("missing mathlib")?;
    if packages.next().is_some()
        || !package["inputRev"]
            .as_str()
            .is_some_and(crate::archives::release_version)
    {
        return Err("module shard publication requires a mathlib release version in lake-manifest.json inputRev".into());
    }
    let revision = package["rev"].as_str().ok_or("missing mathlib revision")?;
    Ok((
        super::catalog_reader::commit(revision)?.to_owned(),
        package["inputRev"]
            .as_str()
            .ok_or("missing mathlib release")?
            .to_owned(),
    ))
}

type Files = BTreeMap<PathBuf, Option<[u8; 32]>>;
type Rows = BTreeMap<String, BTreeMap<String, Value>>;
type Keys = BTreeMap<String, Option<String>>;

const PROFILE: &str = ".config/mise/conf.d/reg-interface.toml";
const HOST: &str = "TRURETURING_CACHE_RUNTIME_HOST";
const FILES: &str = "TRURETURING_CACHE_RUNTIME_FILES";

#[derive(Deserialize)]
struct Reply {
    targets: Rows,
}

#[derive(Deserialize)]
struct Compiler<M, E> {
    targets: Rows,
    modules: Option<M>,
    external: Option<E>,
}

#[derive(Deserialize, Serialize)]
pub(crate) struct Source {
    pub(crate) source: String,
    #[serde(flatten)]
    pub(crate) layout: serde_json::Map<String, Value>,
}

pub(crate) type Sources = BTreeMap<String, Source>;

#[derive(Deserialize)]
pub(crate) struct Projection {
    pub(crate) targets: BTreeMap<String, serde_json::Map<String, Value>>,
    pub(crate) reported: BTreeMap<String, String>,
    pub(crate) utilities: BTreeMap<String, Value>,
    // Derived from this checkout only. Never accept file bindings from the wire.
    #[serde(skip)]
    files: Files,
}

fn digest(root: &Path, path: &Path) -> Result<Option<[u8; 32]>> {
    use sha2::{Digest, Sha256};
    crate::compiler_install::runtime::clean_path(path)?;
    let file = root.join(path);
    if !file.try_exists()? && !file.is_symlink() {
        return Ok(None);
    }
    if !file.is_file() || file.canonicalize()? != file {
        return Err(format!("unsafe compiler input {}", path.display()).into());
    }
    let mut hash = Sha256::new();
    io::copy(&mut fs::File::open(file)?, &mut hash)?;
    Ok(Some(hash.finalize().into()))
}

impl Projection {
    #[cfg(test)]
    pub(crate) fn bind_fixture(&mut self, root: &Path, listed: &str) -> Result<()> {
        self.files = bindings(root, listed, || panic!("unexpected inventory"))?.0;
        Ok(())
    }

    pub(crate) fn recheck(&self, root: &Path) -> Result<()> {
        for (path, prior) in &self.files {
            if *prior != digest(root, path)? {
                return Err(
                    format!("compiler input differs from checkout: {}", path.display()).into(),
                );
            }
        }
        Ok(())
    }
}

enum Scope<'a> {
    Full(&'a str),
    Assigned(&'a [String]),
    Siblings(&'a [String]),
    Restore(&'a [String], bool),
}

pub(super) type External = BTreeMap<String, Vec<String>>;

#[derive(Serialize)]
struct Checkout<'a> {
    requested: Option<Vec<&'a str>>,
    restore_only: bool,
    scope_roots: Option<BTreeSet<&'a str>>,
    targets: Rows,
}

pub(super) fn supplement(root: &Path, manifest: &Path, missing: &[String]) -> Result<Keys> {
    let reader = env::var_os("TRURETURING_REPORT_TARGETS").map(PathBuf::from);
    checkout(reader.as_deref(), root, manifest, missing, Command::output)
}

pub(super) fn checkout(
    reader: Option<&Path>,
    root: &Path,
    manifest: &Path,
    missing: &[String],
    run: impl FnMut(&mut Command) -> io::Result<Output>,
) -> Result<Keys> {
    let (_, reply, _) = query::<IgnoredAny, Reply, IgnoredAny>(
        reader,
        root,
        manifest,
        Scope::Siblings(missing),
        run,
    )?;
    let rows = reply.targets;
    // The caller intersects the full projection with the recorded catalog.
    rows.into_iter()
        .map(|(name, mut row)| {
            let key = match row.remove("key") {
                Some(Value::String(key)) => Some(key),
                Some(Value::Null) | None => None,
                _ => return Err("Invalid Report checkout key".into()),
            };
            Ok((name, key))
        })
        .collect()
}

// Only the selected worker package supplies the ignored Inspector manifest.
// The separately pinned planner owns both commands, including on re-entry.
pub(super) fn installed() -> Result<(Option<PathBuf>, PathBuf)> {
    let worker = env::var_os("TRURETURING_REPORT_WORKER_RUNTIME")
        .map(PathBuf::from)
        .filter(|p| p.is_absolute() && p.is_file())
        .ok_or("missing installed Report worker")?;
    let manifest = worker.canonicalize()?.with_file_name("runtime-files.txt");
    let reader = env::var_os("TRURETURING_REPORT_TARGETS").map(PathBuf::from);
    Ok((reader, manifest))
}

pub(super) struct Assignment {
    pub sources: Sources,
    pub projection: Projection,
    pub external: Option<External>,
    pub manifest: PathBuf,
}

// The ordinary worker checks the complete projection after source setup.
// Retain all compiler module fields for installation and the external imports
// for the pinned Mathlib preparation. The final reader only needs a subset.
pub(super) fn ordinary(root: &Path) -> Result<Value> {
    let (reader, manifest) = installed()?;
    let listed = fs::read_to_string(&manifest)?;
    let (modules, mut projection, external) = query::<Value, Value, Value>(
        reader.as_deref(),
        root,
        &manifest,
        Scope::Full(&listed),
        Command::output,
    )?;
    let rows = projection
        .as_object_mut()
        .ok_or("invalid Report checkout projection")?;
    rows.insert("modules".into(), modules.ok_or("missing checkout modules")?);
    rows.insert("external".into(), external.unwrap_or(Value::Null));
    Ok(projection)
}

// PR inputs already include the Inspector's complete selection. Ordinary
// restores also ask the planner to add utility roots to the import closure.
pub(super) fn restore(
    reader: Option<&Path>,
    root: &Path,
    manifest: &Path,
    names: &[String],
    pr: bool,
    run: impl FnMut(&mut Command) -> io::Result<Output>,
) -> Result<Value> {
    let (modules, mut rows, _) =
        query::<Value, Value, IgnoredAny>(reader, root, manifest, Scope::Restore(names, pr), run)?;
    rows.as_object_mut()
        .ok_or("invalid Report checkout projection")?
        .insert("modules".into(), modules.ok_or("missing checkout modules")?);
    Ok(rows)
}

pub(super) fn seed(root: &Path, names: &[String]) -> Result<Value> {
    let (reader, manifest) = installed()?;
    let (modules, mut rows, _) = query::<Value, Value, IgnoredAny>(
        reader.as_deref(),
        root,
        &manifest,
        Scope::Assigned(names),
        Command::output,
    )?;
    rows.as_object_mut()
        .ok_or("invalid Report checkout projection")?
        .insert("modules".into(), modules.ok_or("missing checkout modules")?);
    Ok(rows)
}

pub(super) fn assigned(root: &Path, names: &[String]) -> Result<Assignment> {
    let (reader, manifest) = installed()?;
    let (sources, projection, external) = query(
        reader.as_deref(),
        root,
        &manifest,
        Scope::Assigned(names),
        Command::output,
    )?;
    Ok(Assignment {
        sources: sources.ok_or("missing checkout modules")?,
        projection,
        external,
        manifest,
    })
}

// Git excludes the hosted Inspector sources and package configuration.
// Record both missing and present configuration before the planner reads it.
fn bindings(
    root: &Path,
    manifest: &str,
    resolve: impl FnOnce() -> Result<Binding>,
) -> Result<(Files, Option<Binding>)> {
    let pin = Path::new("Meta/tools-release.json");
    let mut paths = BTreeSet::from([
        pin.to_owned(),
        PathBuf::from("lean-toolchain"),
        PathBuf::from("lake-manifest.json"),
        PathBuf::from(PROFILE),
    ]);
    if root.join(pin).is_file() {
        let value: Value = serde_json::from_reader(fs::File::open(root.join(pin))?)?;
        let sha = value["sha256"]
            .as_str()
            .filter(|s| crate::publication_policy::lowercase_hex(s.as_bytes(), 64))
            .ok_or("invalid tools release digest")?;
        let path = PathBuf::from(format!("build/tools-releases/{sha}.tar.gz"));
        paths.insert(path);
    }
    const CONFIG: [&str; 3] = ["lakefile.toml", "lakefile.lean", "lake-manifest.json"];
    for dir in [
        "tools/lean-inspector",
        "tools/lean-inspector-interface",
        "tools/lean-inspector-reg",
    ] {
        for name in CONFIG {
            paths.insert(Path::new(dir).join(name));
        }
        for name in manifest
            .lines()
            .map(Path::new)
            .filter(|p| p.starts_with(dir) && p.extension().is_some_and(|ext| ext == "lean"))
        {
            paths.insert(name.to_owned());
        }
    }
    // Resolve only after the original pin, archive and hosted paths pass.
    // Path-based inventory can write a projection even on a rejected job.
    let mut files = paths
        .into_iter()
        .map(|path| Ok((path.clone(), digest(root, &path)?)))
        .collect::<Result<Files>>()?;
    let profile = Path::new(PROFILE);
    if files[profile].is_none() {
        return Ok((files, None));
    }
    let binding = resolve()?;
    if files[profile] != digest(root, profile)? {
        return Err("Reg interface selection changed during inventory".into());
    }
    let config = CONFIG.map(|file| binding.config_dir.join(file));
    for path in binding.sources.iter().chain(&config) {
        if !files.contains_key(path) {
            files.insert(path.clone(), digest(root, path)?);
        }
    }
    Ok((files, Some(binding)))
}

// Read the registration once per full checkout. Only the pinned planner
// reads module keys. It returns all registered sources, including support
// modules outside the dependency closure of the current lane.
fn registered(root: &Path, reader: Option<&Path>) -> Result<Binding> {
    if !reader.is_some_and(|path| path.is_absolute() && path.is_file()) {
        return Err("missing pinned Report planner".into());
    }
    interface::compiler_inputs(root)?;
    interface::workspace(root)?;
    interface::interface_binding(root, |cmd| Ok(cmd.current_dir(root).output()?))?
        .ok_or_else(|| "missing Reg interface registration".into())
}

fn check_registration(binding: &Binding, sources: &Sources) -> Result<()> {
    let mut expected: Vec<_> = binding.sources.iter().map(PathBuf::as_path).collect();
    expected.sort_unstable();
    let mut actual = Vec::new();
    for source in sources.values() {
        let path = Path::new(&source.source);
        let package = source.layout.get("package").and_then(Value::as_str);
        if package == Some("leanInspectorInterface") || path.starts_with(&binding.source_dir) {
            let build = source
                .layout
                .get("build")
                .and_then(Value::as_str)
                .map(Path::new);
            if package != Some("leanInspectorInterface") || build != Some(binding.build.as_path()) {
                return Err("wrong Reg interface package or build".into());
            }
            actual.push(path);
        }
    }
    actual.sort_unstable();
    if !crate::final_report::agree(expected.len(), actual.len(), |i| expected[i] == actual[i]) {
        return Err("Reg interface sources differ from checkout".into());
    }
    Ok(())
}

pub(crate) fn full(root: &Path) -> Result<(Sources, Projection)> {
    bound(root, |reader, manifest, listed| {
        let (sources, projection, _) = query::<Sources, Projection, IgnoredAny>(
            reader,
            root,
            manifest,
            Scope::Full(listed),
            Command::output,
        )?;
        Ok((sources.ok_or("missing checkout modules")?, projection))
    })
}

// Repair uses the compiler graph just as the pinned host's compiler-only
// checkout does. Never infer it from a pending Report subset.
pub(crate) fn compiler(root: &Path) -> Result<(Sources, Projection)> {
    bound(root, |reader, _, listed| {
        let reader = reader
            .filter(|path| path.is_absolute())
            .ok_or("TRURETURING_REPORT_TARGETS must be an absolute path")?;
        compiler_only(reader, root, listed, Command::output)
    })
}

// Scoped compiler recovery reads the import graph without Report projection.
pub(super) fn restore_compilers(
    root: &Path,
    mut run: impl FnMut(&mut Command) -> io::Result<Output>,
) -> Result<Value> {
    let (reader, manifest) = installed()?;
    let reader = reader
        .filter(|path| path.is_absolute())
        .ok_or("TRURETURING_REPORT_TARGETS must be an absolute path")?;
    let listed = fs::read_to_string(manifest)?;
    let keys = source_keys::<Value, IgnoredAny>(&reader, root, &listed, &mut run)?;
    Ok(serde_json::json!({
        "modules":keys.modules.ok_or("missing checkout modules")?,
        "targets":keys.targets,
    }))
}

fn compiler_only(
    reader: &Path,
    root: &Path,
    listed: &str,
    mut run: impl FnMut(&mut Command) -> io::Result<Output>,
) -> Result<(Sources, Projection)> {
    let keys = source_keys::<Sources, IgnoredAny>(reader, root, listed, &mut run)?;
    Ok((
        keys.modules.ok_or("missing checkout modules")?,
        Projection {
            targets: keys
                .targets
                .into_iter()
                .map(|(n, row)| (n, row.into_iter().collect()))
                .collect(),
            reported: BTreeMap::new(),
            utilities: BTreeMap::new(),
            files: Files::new(),
        },
    ))
}

fn bound(
    root: &Path,
    fetch: impl FnOnce(Option<&Path>, &Path, &str) -> Result<(Sources, Projection)>,
) -> Result<(Sources, Projection)> {
    let (reader, manifest) = installed()?;
    let listed = fs::read_to_string(&manifest)?;
    let (files, registration) = bindings(root, &listed, || registered(root, reader.as_deref()))?;
    let (sources, mut projection) = fetch(reader.as_deref(), &manifest, &listed)?;
    if fs::read_to_string(&manifest)? != listed {
        return Err("Inspector input list changed during checkout".into());
    }
    projection.files = files;
    projection.recheck(root)?;
    if let Some(binding) = &registration {
        check_registration(binding, &sources)?;
    }
    // Historical bundles may supply additional Inspector sources. The
    // registered interface already has complete pre-query coverage.
    for source in sources.values() {
        let path = Path::new(&source.source);
        if path.starts_with("tools/lean-inspector")
            || source
                .layout
                .get("package")
                .is_some_and(|p| p == "leanInspectorInterface")
        {
            if !projection.files.contains_key(path) {
                let hash = digest(root, path)?.ok_or("missing bound Inspector source")?;
                projection.files.insert(path.to_owned(), Some(hash));
            }
        }
    }
    Ok((sources, projection))
}

fn read_checkout(
    root: &Path,
    command: &mut Command,
    run: &mut impl FnMut(&mut Command) -> io::Result<Output>,
) -> Result<Vec<u8>> {
    let output = run(command.current_dir(root).stderr(Stdio::inherit()))?;
    if !output.status.success() {
        return Err(format!("Report checkout reader failed: {}", output.status).into());
    }
    if !starts_object(&output.stdout) {
        return Err("Expected a checkout response object".into());
    }
    Ok(output.stdout)
}

// The compiler needs the ignored Inspector sources from the hosted runtime.
fn source_keys<M: DeserializeOwned, E: DeserializeOwned>(
    reader: &Path,
    root: &Path,
    listed: &str,
    run: &mut impl FnMut(&mut Command) -> io::Result<Output>,
) -> Result<Compiler<M, E>> {
    let data = read_checkout(
        root,
        Command::new(reader)
            .arg("compiler-source-keys")
            .env(HOST, root.canonicalize()?)
            .env(FILES, listed.replace("\r\n", "\n").replace('\r', "\n")),
        run,
    )?;
    Ok(serde_json::from_slice(&data)?)
}

fn query<M: DeserializeOwned, R: DeserializeOwned, E: DeserializeOwned>(
    reader: Option<&Path>,
    root: &Path,
    manifest: &Path,
    scope: Scope<'_>,
    mut run: impl FnMut(&mut Command) -> io::Result<Output>,
) -> Result<(Option<M>, R, Option<E>)> {
    let reader = reader
        .filter(|path| path.is_absolute())
        .ok_or("TRURETURING_REPORT_TARGETS must be an absolute path")?;
    let owned;
    let listed = match scope {
        Scope::Full(listed) => listed,
        _ => {
            owned = fs::read_to_string(manifest)?;
            &owned
        }
    };
    let Compiler::<M, E> {
        targets,
        modules,
        external,
    } = source_keys(reader, root, listed, &mut run)?;
    let siblings = matches!(scope, Scope::Siblings(_));
    if !siblings && modules.is_none() {
        return Err("missing checkout modules".into());
    }
    let requested = match scope {
        Scope::Full(_) => None,
        Scope::Assigned(names) | Scope::Siblings(names) | Scope::Restore(names, _) => {
            let mut ordered: Vec<_> = names.iter().map(String::as_str).collect();
            ordered.sort_unstable();
            Some(ordered)
        }
    };
    let directory = tempfile::tempdir()?;
    let request = std::path::absolute(directory.path())?.join("checkout.json");
    fs::write(
        &request,
        canonical(Checkout {
            scope_roots: requested
                .as_ref()
                .filter(|_| siblings || matches!(scope, Scope::Restore(_, false)))
                .map(|names| names.iter().copied().collect()),
            requested,
            restore_only: siblings || matches!(scope, Scope::Restore(..)),
            targets,
        })?,
    )?;
    let rows = read_checkout(
        root,
        Command::new(reader)
            .arg("checkout-report-targets")
            .arg(request)
            .env_remove(HOST)
            .env_remove(FILES),
        &mut run,
    )?;

    Ok((modules, serde_json::from_slice(&rows)?, external))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::{ffi::OsStr, os::unix::process::ExitStatusExt, process::ExitStatus};

    const READER: &str = "/pinned/trureturing-compiler-publication";
    const COMPILER: &str = concat!(
        r#"{"modules":{},"targets":{"Ω":{"key":"c","deps":["B"]},"#,
        r#""B":{"key":"b","deps":[]},"A":{"key":"a","deps":[]}}}"#
    );
    const REPORT: &str = concat!(
        r#"{"targets":{"A":{"key":null},"B":{"key":"b"},"Ω":{"key":"report"},"Other":{}},"#,
        r#""reported":{},"utilities":{},"scope_roots":["A","B","Ω"]}"#
    );

    fn reply(code: i32, body: &str) -> Output {
        Output {
            status: ExitStatus::from_raw(code << 8),
            stdout: body.as_bytes().to_vec(),
            stderr: b"reader diagnostic".to_vec(),
        }
    }

    #[test]
    fn inspector_files_and_absent_configurations_are_bound_before_lookup() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = dir.path().canonicalize()?;
        let name = "tools/lean-inspector/F.lean";
        let source = root.join(name);
        fs::create_dir_all(source.parent().unwrap())?;
        fs::write(&source, "old")?;
        let mut projection: Projection = serde_json::from_str(REPORT)?;
        projection.bind_fixture(&root, name)?;
        projection.recheck(&root)?;
        fs::write(&source, "new")?;
        assert!(projection.recheck(&root).is_err());
        fs::write(&source, "old")?;
        projection.recheck(&root)?;
        fs::write(root.join("tools/lean-inspector/lakefile.lean"), "changed")?;
        assert!(projection.recheck(&root).is_err());
        Ok(())
    }

    #[test]
    fn invalid_hosted_inputs_never_start_interface_inventory() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = dir.path().canonicalize()?;
        fs::create_dir_all(root.join(PROFILE).parent().unwrap())?;
        fs::write(root.join(PROFILE), "registered")?;
        fs::create_dir(root.join("Meta"))?;
        let pin = root.join("Meta/tools-release.json");
        let inspect = || {
            bindings(&root, "tools/lean-inspector/U.lean", || {
                panic!("unexpected inventory")
            })
        };
        for invalid in ["{", r#"{"sha256":"bad"}"#] {
            fs::write(&pin, invalid)?;
            assert!(inspect().is_err());
        }
        fs::remove_file(pin)?;
        let source = root.join("tools/lean-inspector/U.lean");
        fs::create_dir_all(source.parent().unwrap())?;
        std::os::unix::fs::symlink(root.join(PROFILE), source)?;
        assert!(inspect().is_err());
        Ok(())
    }

    #[test]
    fn registration_binds_sources_and_package_files_before_keys() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = dir.path().canonicalize()?;
        let src = "bound/src/Contract.lean";
        let config = "bound/config/lakefile.lean";
        let manifest = "bound/config/lake-manifest.json";
        let fallback = "bound/config/lakefile.toml";
        for path in [src, config] {
            fs::create_dir_all(root.join(path).parent().unwrap())?;
            fs::write(root.join(path), "first")?;
        }
        let binding: Binding = serde_json::from_value(serde_json::json!({
            "revision": "a".repeat(40), "source_dir": "bound/src", "config_dir": "bound/config",
            "build": "lean-inspector/reg-interface", "sources": [src]
        }))?;
        let mut projection: Projection = serde_json::from_str(REPORT)?;
        fs::create_dir_all(root.join(PROFILE).parent().unwrap())?;
        fs::write(root.join(PROFILE), "registered")?;
        let (files, selected) = bindings(&root, "tools/lean-inspector/U.lean", || Ok(binding))?;
        let binding = selected.unwrap();
        projection.files = files;
        for path in [src, config, manifest, fallback] {
            let file = root.join(path);
            let prior = fs::read(&file).ok();
            fs::write(&file, "second")?;
            assert!(projection.recheck(&root).is_err(), "{path}");
            match prior {
                Some(bytes) => fs::write(&file, bytes)?,
                None => fs::remove_file(&file)?,
            }
            projection.recheck(&root)?;
        }
        let module = serde_json::json!({"source":src, "package":"leanInspectorInterface",
            "build":"lean-inspector/reg-interface"});
        let mut rows = serde_json::json!({"Contract":module, "D5.A":{"source":"D5/A.lean"}});
        let check =
            |rows: &Value| check_registration(&binding, &serde_json::from_value(rows.clone())?);
        check(&rows)?;
        for field in ["source", "package", "build"] {
            rows["Contract"][field] = Value::String("other".into());
            assert!(check(&rows).is_err(), "{field}");
            rows["Contract"] = module.clone();
        }
        rows["Duplicate"] = module;
        assert!(check(&rows).is_err());
        assert!(check_registration(&binding, &Sources::new()).is_err());
        Ok(())
    }

    #[test]
    fn full_checkout_rechecks_every_target_and_uses_the_bound_worker_manifest() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = dir.path();
        let manifest = root.join("runtime-files.txt");
        fs::write(&manifest, "Inspector.lean\n")?;
        let compiler = r#"{"modules":{"A":{"source":"src/A.lean"}},"targets":{"A":{"key":"input"},"Other":{"key":"support"}}}"#;
        let projected = r#"{"targets":{"A":{"key":"current","report_inputs":["A"]},"Other":{"key":"support"}},"reported":{"A":"alias"},"utilities":{"alias":{"claimModule":"Other"}}}"#;
        for fail in [0, 1, 2] {
            let mut calls = 0;
            let mut request = PathBuf::new();
            let result = query::<Sources, Projection, IgnoredAny>(
                Some(Path::new(READER)),
                root,
                &manifest,
                Scope::Full("Inspector.lean\r\n"),
                |cmd| {
                    calls += 1;
                    assert_eq!(cmd.get_program(), OsStr::new(READER));
                    assert_eq!(cmd.get_current_dir(), Some(root));
                    let args: Vec<_> = cmd.get_args().collect();
                    let vars: BTreeMap<_, _> = cmd.get_envs().collect();
                    let code = i32::from(fail == calls);
                    if calls == 1 {
                        assert_eq!(args, [OsStr::new("compiler-source-keys")]);
                        assert_eq!(
                            vars[OsStr::new(HOST)],
                            Some(root.canonicalize()?.as_os_str())
                        );
                        assert_eq!(
                            vars[OsStr::new(FILES)],
                            Some(OsStr::new("Inspector.lean\n"))
                        );
                        return Ok(reply(code, compiler));
                    }
                    assert_eq!(args[0], OsStr::new("checkout-report-targets"));
                    assert_eq!(vars[OsStr::new(HOST)], None);
                    assert_eq!(vars[OsStr::new(FILES)], None);
                    request = PathBuf::from(args[1]);
                    assert_eq!(
                        fs::read_to_string(&request)?,
                        concat!(
                            r#"{"requested":null,"restore_only":false,"scope_roots":null,"targets":{"A":{"key":"input"},"Other":{"key":"support"}}}"#,
                            "\n"
                        )
                    );
                    Ok(reply(code, projected))
                },
            );
            assert_eq!(calls, if fail == 1 { 1 } else { 2 });
            if calls == 2 {
                assert!(!request.parent().unwrap().exists());
            }
            if fail == 0 {
                let (sources, projection, _) = result?;
                assert_eq!(sources.unwrap()["A"].source, "src/A.lean");
                assert_eq!(
                    projection.utilities[&projection.reported["A"]]["claimModule"],
                    "Other"
                );
            } else {
                assert!(result.is_err());
            }
        }
        Ok(())
    }

    #[test]
    fn repair_reads_the_full_compiler_graph_without_a_report_projection() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let mut calls = 0;
        let (_, input) =
            compiler_only(Path::new(READER), dir.path(), "Inspector.lean\r\n", |cmd| {
                calls += 1;
                assert_eq!(
                    cmd.get_args().collect::<Vec<_>>(),
                    [OsStr::new("compiler-source-keys")]
                );
                assert!(cmd
                    .get_envs()
                    .any(|(k, v)| k == FILES && v == Some(OsStr::new("Inspector.lean\n"))));
                Ok(reply(0, COMPILER))
            })?;
        assert_eq!(calls, 1);
        assert_eq!(input.targets["A"]["key"], "a");
        assert_eq!(input.targets["Ω"]["deps"], serde_json::json!(["B"]));
        Ok(())
    }

    #[test]
    fn assigned_projection_keeps_external_imports_and_never_requests_a_supplement() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let manifest = dir.path().join("runtime-files.txt");
        fs::write(&manifest, "Inspector.lean\\n")?;
        let names = ["B".into(), "A".into()];
        let (_, _, external) = query::<Sources, Projection, External>(
            Some(Path::new(READER)),
            dir.path(),
            &manifest,
            Scope::Assigned(&names),
            |cmd| {
                if let Some(request) = cmd.get_args().nth(1) {
                    assert_eq!(
                        fs::read_to_string(request)?.trim_end(),
                        r#"{"requested":["A","B"],"restore_only":false,"scope_roots":null,"targets":{}}"#
                    );
                    return Ok(reply(0, REPORT));
                }
                Ok(reply(
                    0,
                    r#"{"modules":{},"targets":{},"external":{"A":["Archive.M"]}}"#,
                ))
            },
        )?;
        assert_eq!(external.unwrap()["A"], ["Archive.M"]);
        for scope in [Scope::Assigned(&names), Scope::Siblings(&names)] {
            let result = query::<Sources, Projection, External>(
                Some(Path::new(READER)),
                dir.path(),
                &manifest,
                scope,
                |_| {
                    let mut output = reply(0, COMPILER);
                    output.status = ExitStatus::from_raw(libc::SIGKILL);
                    Ok(output)
                },
            );
            let error = result.err().expect("killed planner returned a projection");
            assert!(error.to_string().contains("checkout reader failed"));
            assert!(!error.is::<io::Error>());
        }
        Ok(())
    }

    #[test]
    fn restore_only_push_adds_scope_roots_to_the_inspector_request() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let manifest = dir.path().join("runtime-files.txt");
        fs::write(&manifest, "Inspector.lean\n")?;
        let names = ["Ω".into(), "A".into(), "A".into()];
        for pr in [false, true] {
            let mut calls = 0;
            let rows = restore(
                Some(Path::new(READER)),
                dir.path(),
                &manifest,
                &names,
                pr,
                |cmd| {
                    calls += 1;
                    if calls == 1 {
                        return Ok(reply(0, COMPILER));
                    }
                    let request: Value =
                        serde_json::from_slice(&fs::read(cmd.get_args().nth(1).unwrap())?)?;
                    assert_eq!(request["restore_only"], true);
                    assert_eq!(request["requested"], serde_json::json!(["A", "A", "Ω"]));
                    let roots = if pr {
                        Value::Null
                    } else {
                        serde_json::json!(["A", "Ω"])
                    };
                    assert_eq!(request["scope_roots"], roots);
                    Ok(reply(0, REPORT))
                },
            )?;
            assert_eq!(calls, 2);
            assert_eq!(rows["modules"], serde_json::json!({}));
            assert_eq!(rows["targets"]["Ω"]["key"], "report");
        }
        Ok(())
    }

    #[test]
    fn scoped_checkout_preserves_compiler_rows_and_nullable_keys() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = dir.path().join("host");
        fs::create_dir(&root)?;
        let root = root.join("../host");
        let manifest = dir.path().join("runtime-files.txt");
        fs::write(&manifest, "Inspector.lean\r\nOther.lean\r")?;
        let missing = ["Ω".into(), "A".into(), "A".into()];
        let mut request = PathBuf::new();
        let mut calls = 0;
        let keys = checkout(Some(Path::new(READER)), &root, &manifest, &missing, |cmd| {
            calls += 1;
            assert_eq!(cmd.get_program(), OsStr::new(READER));
            assert_eq!(cmd.get_current_dir(), Some(root.as_path()));
            let args: Vec<_> = cmd.get_args().collect();
            let vars: BTreeMap<_, _> = cmd.get_envs().collect();
            if calls == 1 {
                assert_eq!(args, [OsStr::new("compiler-source-keys")]);
                assert_eq!(
                    vars[OsStr::new(HOST)],
                    Some(root.canonicalize()?.as_os_str())
                );
                assert_eq!(
                    vars[OsStr::new(FILES)],
                    Some(OsStr::new("Inspector.lean\nOther.lean\n"))
                );
                return Ok(reply(0, COMPILER));
            }
            assert_eq!(calls, 2);
            assert_eq!(args.len(), 2);
            assert_eq!(args[0], OsStr::new("checkout-report-targets"));
            assert_eq!(vars[OsStr::new(HOST)], None);
            assert_eq!(vars[OsStr::new(FILES)], None);
            request = PathBuf::from(args[1]);
            assert!(request.is_absolute());
            assert_eq!(request.file_name(), Some(OsStr::new("checkout.json")));
            assert_eq!(
                fs::read_to_string(&request)?,
                concat!(
                    r#"{"requested":["A","A","\u03a9"],"restore_only":true,"scope_roots":["A","\u03a9"],"#,
                    r#""targets":{"A":{"deps":[],"key":"a"},"B":{"deps":[],"key":"b"},"#,
                    r#""\u03a9":{"deps":["B"],"key":"c"}}}"#,
                    "\n"
                )
            );
            Ok(reply(0, REPORT))
        })?;
        assert_eq!(calls, 2);
        assert!(!request.parent().unwrap().exists());
        assert_eq!(
            keys,
            BTreeMap::from([
                ("A".into(), None),
                ("B".into(), Some("b".into())),
                ("Ω".into(), Some("report".into())),
                ("Other".into(), None),
            ])
        );
        Ok(())
    }

    #[test]
    fn missing_binding_or_manifest_never_starts_a_reader() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = dir.path();
        let manifest = root.join("runtime-files.txt");
        let unused =
            |_: &mut Command| -> io::Result<Output> { panic!("unexpected checkout command") };
        let names = ["A".into()];
        assert!(checkout(Some(Path::new(READER)), root, &manifest, &names, unused).is_err());
        fs::write(&manifest, "")?;
        for reader in [None, Some(Path::new("trureturing-compiler-publication"))] {
            assert!(checkout(reader, root, &manifest, &names, unused).is_err());
        }
        Ok(())
    }

    #[test]
    fn failed_or_malformed_replies_stop_at_the_failing_command() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = dir.path();
        let manifest = root.join("runtime-files.txt");
        fs::write(&manifest, "Inspector.lean\n")?;
        let reader = Some(Path::new(READER));
        let names = ["A".into()];
        for (step, code, body) in [
            (1, 1, COMPILER),
            (1, 0, r#"[{"A":{}}]"#),
            (1, 0, r#"{"targets":[]}"#),
            (2, 1, REPORT),
            (2, 0, "{}"),
            (2, 0, r#"{"targets":{"A":[]}}"#),
            (2, 0, r#"{"targets":{"A":{"key":false}}}"#),
            (2, 0, r#"{"targets":{}} {}"#),
        ] {
            let mut calls = 0;
            let mut request = None;
            let result = checkout(reader, root, &manifest, &names, |cmd| {
                calls += 1;
                if calls == 2 {
                    request = cmd.get_args().nth(1).map(PathBuf::from);
                }
                Ok(if calls == step {
                    reply(code, body)
                } else {
                    reply(0, COMPILER)
                })
            });
            assert!(result.is_err(), "step {step}, status {code}, body {body}");
            assert_eq!(calls, step);
            if step == 2 {
                assert!(!request.unwrap().parent().unwrap().exists());
            }
        }
        Ok(())
    }
}
