//! Admit staged same-run compiler seeds against the assignment and the worker's Lake toolchain.
use crate::{pack, policy, products, Result};
use serde::Deserialize;
use serde_json::{json, Value};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::Write,
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

const INDEX: &str = "shard-members.json";

#[derive(Deserialize)]
struct Manifest {
    identity: Value,
    shard: Shard,
}

#[derive(Deserialize)]
struct Shard {
    artifact_kind: String,
    members: Vec<String>,
    bytes: u64,
    sha256: String,
    #[serde(flatten)]
    other: BTreeMap<String, Value>,
}

#[derive(Deserialize)]
struct Entry {
    build: String,
    paths: Vec<String>,
    #[serde(default)]
    extra_builds: Vec<String>,
    #[serde(default)]
    plugin_input: bool,
    #[serde(default)]
    report: bool,
    compiler_assembly: Option<Value>,
}

fn invoke(command: &mut Command, request: &Value) -> Result<Vec<u8>> {
    let mut child = command
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    let write = serde_json::to_writer(child.stdin.take().ok_or("missing command input")?, request);
    let output = child.wait_with_output()?;
    if !output.status.success() {
        return Err(format!("{command:?} exited {}", output.status).into());
    }
    write?;
    Ok(output.stdout)
}

fn safe_relative(path: &str) -> bool {
    !path.is_empty()
        && path
            .split('/')
            .all(|part| !part.is_empty() && part != "." && part != "..")
}

fn stem(build: &str, area: &str, name: &str) -> String {
    let name = name.replace('.', "/");
    if build == "." {
        format!("{area}/{name}")
    } else {
        format!("{build}/{area}/{name}")
    }
}

fn layout(name: &str, build: &str, plugin: bool) -> BTreeSet<String> {
    let lib = stem(build, "lib/lean", name);
    let ir = stem(build, "ir", name);
    let mut paths = BTreeSet::new();
    for (stem, suffixes) in [
        (
            &lib,
            &[
                "trace",
                "olean",
                "ilean",
                "olean.server",
                "olean.private",
                "ir",
                "ir.sig",
            ][..],
        ),
        (&ir, &["c", "bc"][..]),
    ] {
        for suffix in suffixes {
            let path = format!("{stem}.{suffix}");
            paths.insert(format!("{path}.hash"));
            paths.insert(path);
        }
    }
    if plugin {
        for suffix in ["c.o.export", "c.o.export.hash", "c.o.export.trace"] {
            paths.insert(format!("{ir}.{suffix}"));
        }
    }
    paths
}

fn archived_paths(name: &str, row: &Entry) -> Result<BTreeSet<String>> {
    if row.report
        || !name.split('.').all(|p| {
            !p.is_empty()
                && p.bytes()
                    .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-'))
        })
    {
        return Err(format!("invalid compiler inventory for {name}").into());
    }
    let mut layouts = BTreeSet::new();
    let mut allowed = BTreeSet::new();
    for build in std::iter::once(&row.build).chain(&row.extra_builds) {
        if (build != "." && !safe_relative(build)) || !layouts.insert(build) {
            return Err(format!("invalid build root for {name}").into());
        }
        allowed.extend(layout(name, build, false));
    }
    if row.plugin_input {
        allowed.extend(layout(name, &row.build, true));
    }
    let paths: BTreeSet<_> = row.paths.iter().cloned().collect();
    if paths.is_empty() || paths.len() != row.paths.len() || !paths.is_subset(&allowed) {
        return Err(format!("invalid archived compiler files for {name}").into());
    }
    Ok(paths)
}

#[derive(Deserialize)]
struct LakeTrace {
    outputs: Outputs,
}

#[derive(Deserialize)]
struct Outputs {
    o: Vec<String>,
    i: String,
    c: String,
    #[serde(flatten)]
    optional: BTreeMap<String, Value>,
}

#[derive(Default)]
struct Readings {
    traces: Vec<PathBuf>,
    files: Vec<PathBuf>,
    hashes: Vec<String>,
}

fn trace_files(
    stage: &Path,
    name: &str,
    build: &str,
    paths: &BTreeSet<String>,
    checks: &mut Readings,
) -> Result<()> {
    let library = stem(build, "lib/lean", name);
    let ir = stem(build, "ir", name);
    let trace = format!("{library}.trace");
    let raw = fs::read(stage.join(&trace))?;
    serde_json::from_slice::<crate::trace_json::UniqueKeys>(&raw)?;
    let outputs = serde_json::from_slice::<LakeTrace>(&raw)?.outputs;
    let split = outputs.optional.get("m") == Some(&Value::Bool(true));
    if outputs.o.len() != if split { 3 } else { 1 } || outputs.optional.contains_key("b") {
        return Err(format!("incompatible Lake output facets for {name}").into());
    }
    let mut expected = BTreeSet::from([trace.clone()]);
    let mut facets = vec![("ilean", outputs.i.as_str()), ("c", outputs.c.as_str())];
    facets.extend(
        ["olean", "olean.server", "olean.private"]
            .into_iter()
            .zip(outputs.o.iter().map(String::as_str)),
    );
    for (field, suffix) in [("r", "ir"), ("rs", "ir.sig")] {
        if let Some(value) = outputs.optional.get(field) {
            facets.push((
                suffix,
                value.as_str().ok_or("invalid Lake output description")?,
            ));
        }
    }
    for (suffix, description) in facets {
        let hash = description
            .strip_suffix(&format!(".{suffix}"))
            .ok_or("invalid Lake output extension")?;
        if hash.len() != 16
            || !hash
                .bytes()
                .all(|c| c.is_ascii_digit() || (b'a'..=b'f').contains(&c))
        {
            return Err("invalid Lake output digest".into());
        }
        let stem = if suffix == "c" { &ir } else { &library };
        let output = format!("{stem}.{suffix}");
        let sidecar = format!("{output}.hash");
        if !paths.contains(&output)
            || !paths.contains(&sidecar)
            || fs::read(stage.join(&sidecar))? != hash.as_bytes()
        {
            return Err(format!("Lake sidecar or output differs for {output}").into());
        }
        checks.files.push(stage.join(&output));
        checks.hashes.push(hash.to_owned());
        expected.extend([output, sidecar]);
    }
    if &expected != paths {
        return Err(format!("untraced compiler outputs for {name}").into());
    }
    checks.traces.push(stage.join(trace));
    Ok(())
}

fn check_lake(parent: &Path, checks: &Readings) -> Result<()> {
    if checks.files.is_empty() {
        return Ok(());
    }
    let mut script = tempfile::Builder::new()
        .prefix("OmegaSeed")
        .suffix(".lean")
        .tempfile_in(parent)?;
    script.write_all(include_bytes!("SeedHashes.lean"))?;
    let result = invoke(
        Command::new("lean").arg("--run").arg(script.path()),
        &json!({"traces":checks.traces,"files":checks.files}),
    )?;
    if !std::str::from_utf8(&result)?
        .lines()
        .eq(checks.hashes.iter().map(String::as_str))
    {
        return Err("compiler content differs from its Lake trace".into());
    }
    Ok(())
}

fn ensure_directory(path: &Path) -> Result<()> {
    match fs::create_dir(path) {
        Ok(()) => (),
        Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => (),
        Err(err) => return Err(err.into()),
    }
    if !fs::symlink_metadata(path)?.is_dir() {
        return Err(format!("invalid Lake directory: {}", path.display()).into());
    }
    Ok(())
}

fn install(directory: &Path, shard: Shard, members: BTreeSet<String>) -> Result<()> {
    let lake = Path::new(".lake");
    ensure_directory(lake)?;
    let scratch = tempfile::tempdir_in(lake.canonicalize()?)?;
    let stage = scratch.path().join("stage");
    let result = invoke(
        Command::new("chrono-cache")
            .arg("unpack-files")
            .arg("--archive")
            .arg(directory.join("compiler.tar.gz"))
            .arg("--output")
            .arg(&stage),
        &json!({"bytes":shard.bytes,"sha256":shard.sha256,"manifest_path":INDEX,"manifest_max_bytes":128*1024*1024}),
    )?;
    let staged: Value = serde_json::from_slice(&result)?;
    let index: BTreeMap<String, Entry> =
        serde_json::from_reader(fs::File::open(stage.join(INDEX))?)?;
    if !index.keys().eq(members.iter()) {
        return Err("shard manifest differs from descriptor".into());
    }
    if let Some(origins) = shard.other.get("origins") {
        let group = shard
            .other
            .get("group")
            .ok_or("missing compiler assembly group")?;
        if index
            .first_key_value()
            .and_then(|(_, v)| v.compiler_assembly.as_ref())
            != Some(&json!({"group":group,"origins":origins}))
        {
            return Err("compiler assembly differs".into());
        }
    }
    let mut all = BTreeSet::new();
    let mut groups = Vec::new();
    let mut checks = Readings::default();
    for (name, row) in index {
        let paths = archived_paths(&name, &row)?;
        for p in &paths {
            if !all.insert(p.clone()) || !stage.join(p).is_file() {
                return Err(format!("missing or duplicate archive member {p}").into());
            }
        }
        let build = if name.split('.').next() == Some("Reg") {
            "reg"
        } else {
            "."
        };
        let ordinary: BTreeSet<_> = paths
            .intersection(&layout(&name, build, false))
            .cloned()
            .collect();
        let bitcode = ordinary.contains(&format!("{}.bc", stem(build, "ir", &name)));
        if !policy::restores_local_seed(row.build == build, row.plugin_input, bitcode) {
            continue;
        }
        trace_files(&stage, &name, build, &ordinary, &mut checks)?;
        groups.push(json!({"id":name,"paths":ordinary}));
    }
    if staged["members"].as_u64() != Some(all.len() as u64 + 1) {
        return Err("archive contains unindexed files".into());
    }
    check_lake(scratch.path(), &checks)?;
    let target = lake.join("build");
    ensure_directory(&target)?;
    let result = invoke(
        Command::new("chrono-cache")
            .arg("install-groups")
            .arg("--stage")
            .arg(&stage)
            .arg("--host-root")
            .arg(&target),
        &json!({"groups":groups}),
    )?;
    let installed: Value = serde_json::from_slice(&result)?;
    let restored = installed["restored"]
        .as_array()
        .ok_or("invalid cache installation receipt")?
        .len();
    println!(
        "CURRENT_OMEGA_PRODUCT restored={restored} selected={} bytes={}",
        members.len(),
        shard.bytes
    );
    Ok(())
}

pub(super) fn run(plan: &Path, directory: &Path, batch: &str, prefix: &str) -> Result<()> {
    let (origin, attempt, plan, mut batches) = products::load::<products::Assignment>(plan)?;
    let raw = prefix
        .strip_prefix("current-omega-product-")
        .ok_or("invalid compiler attempt prefix")?;
    let producer = raw.parse::<u64>()?;
    if producer.to_string() != raw || !policy::belongs_to_attempt(origin.attempt, producer, attempt)
    {
        return Err("invalid current compiler artifact attempt".into());
    }
    let assigned =
        products::assigned_modules(&plan, batches.remove(batch).ok_or("unknown worker batch")?)?;
    let file = directory.join("manifest.json");
    match fs::symlink_metadata(&file) {
        Ok(meta) if meta.is_file() => (),
        Ok(_) => return Err("invalid current compiler manifest file".into()),
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => return Ok(()),
        Err(err) => return Err(err.into()),
    }
    let manifest: Manifest = serde_json::from_reader(fs::File::open(file)?)?;
    let members: BTreeSet<_> = manifest.shard.members.iter().cloned().collect();
    if manifest.identity != pack::identity(&origin, producer, batch)
        || manifest.shard.artifact_kind != "compiler"
        || members.is_empty()
        || members.len() != manifest.shard.members.len()
        || !members.is_subset(&assigned)
    {
        return Err(
            "current compiler artifact differs from the candidate or Omega assignment".into(),
        );
    }
    install(directory, manifest.shard, members)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn validates_inventory_before_selecting_a_build() {
        let mut entry: Entry = serde_json::from_value(json!({
            "build":"reg","extra_builds":["other"],"paths":["reg/lib/lean/Reg/A.olean","other/ir/Reg/A.c"]
        })).unwrap();
        assert_eq!(archived_paths("Reg.A", &entry).unwrap().len(), 2);
        entry.paths.push(entry.paths[0].clone());
        assert!(archived_paths("Reg.A", &entry).is_err());
        entry.paths.pop();
        entry.paths[0] = "reg/lib/lean/Reg/B.olean".into();
        assert!(archived_paths("Reg.A", &entry).is_err());
        entry.paths.remove(0);
        entry.extra_builds.push("../escaped".into());
        assert!(archived_paths("Reg.A", &entry).is_err());
    }

    #[test]
    fn limits_seed_attempt_and_facets() {
        assert!(policy::belongs_to_attempt(1, 2, 2));
        for (plan, producer, current) in [(0, 1, 2), (2, 1, 2), (1, 3, 2)] {
            assert!(!policy::belongs_to_attempt(plan, producer, current));
        }
        assert!(policy::restores_local_seed(true, false, false));
        for (same_build, plugin, bitcode) in [
            (false, false, false),
            (true, true, false),
            (true, false, true),
        ] {
            assert!(!policy::restores_local_seed(same_build, plugin, bitcode));
        }
    }
}
