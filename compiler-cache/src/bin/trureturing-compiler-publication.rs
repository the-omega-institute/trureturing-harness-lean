//! JSON interface for exact.py. Each operation reads one request from stdin and
//! returns one JSON value on success. An empty facet request emits no file bytes.
//! The producer probe accepts a directory
//! and writes the physical DLL path when that bundle can be reused. Exit 2 signals a request for the rolling
//! reader, and exit 1 refuses the publication or reports an observation error.
//! The compiler operation reads the authenticated index and plan from private
//! files, retaining the fields needed by the staged compiler admission.

#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

#[path = "../git_inventory.rs"]
mod git_inventory;

#[path = "../publication_policy.rs"]
mod publication_policy;

#[path = "../module_publication.rs"]
mod module_publication;

#[path = "../module_promotion.rs"]
mod module_promotion;

#[path = "../assigned_units.rs"]
mod assigned_units;

#[path = "../operation_budget.rs"]
mod operation_budget;

#[path = "../report_glob.rs"]
mod report_glob;

#[path = "../report_selection.rs"]
mod report_selection;

#[path = "../utility_inputs.rs"]
mod utility_inputs;

#[path = "../lean_imports.rs"]
mod lean_imports;

#[path = "../utility_workspace.rs"]
mod utility_workspace;

#[path = "../inspector_utility.rs"]
mod inspector_utility;

#[path = "../inspector_materials.rs"]
mod inspector_materials;
#[path = "../inspector_prepare.rs"]
mod inspector_prepare;

#[path = "../inspector_batch.rs"]
mod inspector_batch;
#[path = "../inspector_child.rs"]
mod inspector_child;
#[path = "../inspector_chunk.rs"]
mod inspector_chunk;
#[path = "../inspector_compact.rs"]
mod inspector_compact;
#[path = "../../../tools/compiled-judge-runtime/src/inspector_material.rs"]
mod inspector_material;
#[path = "../inspector_module.rs"]
mod inspector_module;
#[path = "../../../tools/compiled-judge-runtime/src/inspector_rows.rs"]
mod inspector_rows;
#[path = "../inspector_spool.rs"]
mod inspector_spool;
#[path = "../inspector_windows.rs"]
mod inspector_windows;
#[path = "../inspector_zip.rs"]
mod inspector_zip;

#[path = "../inspector_links.rs"]
mod inspector_links;

#[path = "../inspector_release.rs"]
mod inspector_release;

#[path = "../compiler_dispatch.rs"]
mod compiler_dispatch;
#[path = "../compiler_jobs.rs"]
mod compiler_jobs;
#[path = "../compiler_matrix.rs"]
mod compiler_matrix;
#[path = "../compiler_pending.rs"]
mod compiler_pending;
#[path = "../compiler_ready.rs"]
mod compiler_ready;
#[path = "../compiler_receipts.rs"]
mod compiler_receipts;

#[path = "../compiler_archive.rs"]
mod compiler_archive;
#[path = "../compiler_checkout.rs"]
mod compiler_checkout;
#[path = "../compiler_imports.rs"]
mod compiler_imports;
#[path = "../compiler_layout.rs"]
mod compiler_layout;
#[path = "../compiler_legacy.rs"]
mod compiler_legacy;
#[path = "../compiler_recovery.rs"]
mod compiler_recovery;
#[path = "../compiler_schedule.rs"]
mod compiler_schedule;
#[path = "../compiler_selection.rs"]
mod compiler_selection;
#[path = "../compiler_workers.rs"]
mod compiler_workers;
#[path = "../compiler_writer.rs"]
mod compiler_writer;
#[path = "../../../tools/shared/scoped_install.rs"]
mod scoped_install;

#[path = "../module_page.rs"]
mod module_page;

#[path = "../custom_v4.rs"]
mod custom_v4;

#[path = "../preparation_adopt.rs"]
mod preparation_adopt;

#[path = "../preparation_pack.rs"]
mod preparation_pack;

#[path = "../pr_preparation.rs"]
mod pr_preparation;

#[path = "../public_preflight.rs"]
mod public_preflight;

#[path = "../write_snapshot.rs"]
mod write_snapshot;

#[path = "../observer_io.rs"]
mod observer_io;

#[path = "../checkpoint.rs"]
mod checkpoint;
#[path = "../checkpoint_archive.rs"]
mod checkpoint_archive;
#[path = "../checkpoint_binding.rs"]
mod checkpoint_binding;
#[path = "../checkpoint_index.rs"]
mod checkpoint_index;
#[path = "../checkpoint_layout.rs"]
mod checkpoint_layout;
#[path = "../checkpoint_pack.rs"]
mod checkpoint_pack;

#[path = "../catalog_rate.rs"]
mod catalog_rate;

#[path = "../catalog_transport.rs"]
mod catalog_transport;

#[path = "../progress.rs"]
mod progress;
#[path = "../progress_archive.rs"]
mod progress_archive;
#[path = "../progress_scan.rs"]
mod progress_scan;

#[path = "../release_catalog.rs"]
mod release_catalog;

#[path = "../staged_asset.rs"]
mod staged_asset;
#[path = "../staged_compiler.rs"]
mod staged_compiler;

#[path = "../shard_plan.rs"]
mod shard_plan;

#[path = "../report_matrix.rs"]
mod report_matrix;

#[path = "../report_shard_pack.rs"]
mod report_shard_pack;
#[path = "../report_shard_projection.rs"]
mod report_shard_projection;
#[path = "../report_shard_verify.rs"]
mod report_shard_verify;

#[path = "../source_graph.rs"]
mod source_graph;

#[path = "../module_settings.rs"]
mod module_settings;

#[path = "../compiler_keys.rs"]
mod compiler_keys;
#[path = "../legacy_discovery.rs"]
mod legacy_discovery;
#[path = "../legacy_keys.rs"]
mod legacy_keys;
#[path = "../legacy_receipt.rs"]
mod legacy_receipt;

#[path = "../sparse_base.rs"]
mod sparse_base;
#[path = "../sparse_identity.rs"]
mod sparse_identity;
#[path = "../sparse_inputs.rs"]
mod sparse_inputs;
#[path = "../sparse_manifest.rs"]
mod sparse_manifest;
#[path = "../sparse_select.rs"]
mod sparse_select;

#[path = "../lake_seed.rs"]
mod lake_seed;

#[path = "../cold_support.rs"]
mod cold_support;

// This Cargo integration suite runs the publication binary with release fixtures.
#[cfg(verus_keep_ghost)]
#[path = "../../tests/publication.rs"]
mod publication_fixtures;

#[cfg(verus_keep_ghost)]
#[path = "../../tests/staged_compiler.rs"]
mod staged_compiler_fixtures;

// The installed-package regressions execute these external inputs in Cargo.
#[cfg(verus_keep_ghost)]
#[path = "../../tests/package_replays.rs"]
mod package_replays;

#[cfg(not(verus_keep_ghost))]
use publication_policy as policy;
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize, de::DeserializeOwned};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::collections::BTreeMap;
#[cfg(not(verus_keep_ghost))]
use std::error::Error;
#[cfg(not(verus_keep_ghost))]
use std::ffi::{OsStr, OsString};
#[cfg(not(verus_keep_ghost))]
use std::fs::{self, File};
#[cfg(not(verus_keep_ghost))]
use std::io::{self, BufReader, Read, Write};
#[cfg(not(verus_keep_ghost))]
use std::path::Path;
#[cfg(not(verus_keep_ghost))]
use std::process::{Command, ExitCode, Stdio};

#[cfg(not(verus_keep_ghost))]
const PLAN_ASSET: &str = "compiler-plan-v2.json";
#[cfg(not(verus_keep_ghost))]
const INDEX_ASSET: &str = "index.json";
#[cfg(not(verus_keep_ghost))]
const INPUT_PATHS: &[&str] = &[
    "*.lean",
    "lean-toolchain",
    "*lake-manifest.json",
    "*lakefile.toml",
    "Meta/tools-release.json",
    "lean-report-inputs.json",
    "src/D5Checks/*.py",
    "src/OmegaChecks/*.py",
];

#[cfg(not(verus_keep_ghost))]
enum Failure {
    Unsupported(String),
    Refused(Box<dyn Error>),
}

#[cfg(not(verus_keep_ghost))]
impl<E: Into<Box<dyn Error>>> From<E> for Failure {
    fn from(error: E) -> Self {
        Self::Refused(error.into())
    }
}

#[cfg(not(verus_keep_ghost))]
type Result<T> = std::result::Result<T, Failure>;

#[cfg(not(verus_keep_ghost))]
fn unsupported<T>(reason: impl Into<String>) -> Result<T> {
    Err(Failure::Unsupported(reason.into()))
}

#[cfg(not(verus_keep_ghost))]
type Environment = (String, Vec<String>, String);
#[cfg(not(verus_keep_ghost))]
type Assets = BTreeMap<String, Value>;

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Platform {
    system: String,
    machine: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize, Serialize)]
struct Input {
    source: String,
    compiler_input: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize, Serialize)]
struct Checkout {
    source: String,
    environment: Environment,
    input: Input,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Manifest {
    packages: Vec<Package>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Package {
    name: String,
    rev: Option<String>,
}

#[cfg(not(verus_keep_ghost))]
fn environment(root: &Path, platform: Platform) -> Result<Environment> {
    let overrides = ["LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_OPTS"]
        .map(|name| std::env::var_os(name).unwrap_or_default());
    let [path, src_path, sysroot, opts] =
        overrides.each_ref().map(|value| value.as_encoded_bytes());
    if !policy::unoverridden(path, src_path, sysroot, opts) {
        return Err("overridden compiler environment".into());
    }
    let manifest: Manifest = read(&root.join("lake-manifest.json"))?;
    let names: Vec<_> = manifest
        .packages
        .iter()
        .map(|p| p.name.as_bytes())
        .collect();
    let revision = policy::resolved_mathlib(&names)
        .and_then(|i| manifest.packages[i].rev.as_deref())
        .filter(|rev| policy::commit_id(rev.as_bytes()))
        .ok_or("invalid resolved mathlib revision")?;
    let machine = platform.machine.to_lowercase();
    let machine = match machine.as_str() {
        "aarch64" => "arm64",
        "x86_64" | "amd64" => "x64",
        machine => machine,
    };
    let host = format!("{}-{machine}", platform.system.to_lowercase());
    let partitions = match host.as_str() {
        "darwin-arm64" | "linux-arm64" => vec![
            format!("{revision}/darwin-arm64"),
            format!("{revision}/linux-arm64"),
        ],
        _ => vec![format!("{revision}/{host}")],
    };
    let elan = std::env::var_os("ELAN_TOOLCHAIN").unwrap_or_default();
    Ok((
        fs::read_to_string(root.join("lean-toolchain"))?
            .trim()
            .to_owned(),
        partitions,
        elan.into_string().map_err(|_| "invalid ELAN_TOOLCHAIN")?,
    ))
}

#[cfg(not(verus_keep_ghost))]
fn git(root: &Path, command: &[&str], paths: &[&str]) -> Result<String> {
    let output = Command::new("git")
        .arg("--no-optional-locks")
        .arg("-C")
        .arg(root)
        .args(command)
        .args(paths)
        .output()?;
    if !output.status.success() {
        return Err(format!(
            "git {}: {}",
            command[0],
            String::from_utf8_lossy(&output.stderr).trim()
        )
        .into());
    }
    Ok(String::from_utf8(output.stdout)?.trim().to_owned())
}

#[cfg(not(verus_keep_ghost))]
fn input_status(
    root: &Path,
    observe_git: impl FnOnce(&Path, &[&str], &[&str]) -> Result<String>,
) -> Result<String> {
    observe_git(
        root,
        &["status", "--porcelain=v1", "--untracked-files=all", "--"],
        INPUT_PATHS,
    )
}

#[cfg(not(verus_keep_ghost))]
fn leaf(
    root: &Path,
    module: &OsStr,
    admission: &Path,
    env: &Environment,
    initial: bool,
) -> Result<Input> {
    let request = serde_json::to_vec(env)?;
    let mut child = Command::new(admission)
        .arg("leaf-input")
        .arg(root)
        .arg(module)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    let mut stdin = child.stdin.take().unwrap();
    let written = stdin.write_all(&request);
    drop(stdin);
    let output = child.wait_with_output()?;
    let diagnostic = String::from_utf8_lossy(&output.stderr);
    if initial && output.status.code() == Some(2) {
        return unsupported(diagnostic.trim());
    }
    if !output.status.success() {
        return Err(format!("compiler input: {}", diagnostic.trim()).into());
    }
    written?;
    Ok(serde_json::from_slice(&output.stdout)?)
}

#[cfg(not(verus_keep_ghost))]
fn checkout(
    root: &Path,
    version: &str,
    module: &OsStr,
    admission: &Path,
    platform: Platform,
) -> Result<Checkout> {
    let source = version.strip_prefix("lean-modules-").unwrap_or_default();
    if !policy::addressed_tag(version.as_bytes(), source.as_bytes(), false)
        || !policy::ordinary_module(module.as_encoded_bytes())
    {
        return unsupported("requires the producing checkout and an addressed ordinary module");
    }
    let head = git(root, &["rev-parse", "--verify", "HEAD"], &[])?;
    if !policy::equal_bytes(source.as_bytes(), head.as_bytes()) {
        return unsupported("requires the producing checkout and an addressed ordinary module");
    }
    let status = input_status(root, git)?;
    if !policy::clean_checkout(source.as_bytes(), head.as_bytes(), status.as_bytes()) {
        return unsupported("current compiler inputs differ from the checkout");
    }
    let env = environment(root, platform)?;
    let input = leaf(root, module, admission, &env, true)?;
    Ok(Checkout {
        source: source.into(),
        environment: env,
        input,
    })
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Recheck {
    original: Checkout,
    platform: Platform,
}

#[cfg(not(verus_keep_ghost))]
fn recheck(root: &Path, module: &OsStr, admission: &Path, request: Recheck) -> Result<()> {
    let original = request.original;
    let env = environment(root, request.platform)?;
    if !policy::equal_bytes(
        &serde_json::to_vec(&original.environment)?,
        &serde_json::to_vec(&env)?,
    ) {
        return Err("checkout changed during compiler restore".into());
    }
    let input = leaf(root, module, admission, &env, false)?;
    if !policy::same_leaf_input(
        original.input.source.as_bytes(),
        input.source.as_bytes(),
        original.input.compiler_input.as_bytes(),
        input.compiler_input.as_bytes(),
    ) {
        return Err("compiler input changed during restore".into());
    }
    recheck_checkout(root, &original.source, git)
}

#[cfg(not(verus_keep_ghost))]
fn recheck_checkout(
    root: &Path,
    source: &str,
    observe_git: impl Fn(&Path, &[&str], &[&str]) -> Result<String>,
) -> Result<()> {
    let head = observe_git(root, &["rev-parse", "--verify", "HEAD"], &[])?;
    let status = input_status(root, observe_git)?;
    if !policy::clean_checkout(source.as_bytes(), head.as_bytes(), status.as_bytes()) {
        return Err("checkout changed during compiler restore".into());
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(rename_all = "lowercase")]
enum Kind {
    Compiler,
    Report,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct ReleaseRequest {
    version: String,
    source: String,
    kind: Kind,
    release: GitHubRelease,
    reference: GitHubRef,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct GitHubRelease {
    tag_name: String,
    draft: bool,
    prerelease: bool,
    assets: Vec<Value>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct GitHubRef {
    #[serde(rename = "ref")]
    name: String,
    object: GitHubObject,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct GitHubObject {
    #[serde(rename = "type")]
    kind: String,
    sha: String,
}

#[cfg(not(verus_keep_ghost))]
fn release(request: ReleaseRequest) -> Result<Assets> {
    let report = matches!(request.kind, Kind::Report);
    let version = request.version.as_bytes();
    let source = request.source.as_bytes();
    let release = request.release;
    let reference = request.reference;
    if !policy::addressed_tag(version, source, report)
        || !policy::release_matches(
            version,
            source,
            &policy::Release {
                tag: release.tag_name.as_bytes(),
                draft: release.draft,
                prerelease: release.prerelease,
                reference: reference.name.as_bytes(),
                object_type: reference.object.kind.as_bytes(),
                object_sha: reference.object.sha.as_bytes(),
            },
        )
    {
        return Err("release does not identify the published source".into());
    }
    let mut assets = Assets::new();
    for asset in release.assets {
        let name = string(&asset, "name")?.to_owned();
        if assets.insert(name, asset).is_some() {
            return Err("duplicate release asset".into());
        }
    }
    let Some(index) = assets.get(INDEX_ASSET) else {
        return unsupported("promotion requires the rolling publication reader");
    };
    let label = index["label"].as_str().unwrap_or_default();
    if !policy::verified_index(string(index, "name")?.as_bytes(), label.as_bytes(), report) {
        return unsupported("promotion requires the rolling publication reader");
    }
    if !report && !assets.contains_key(PLAN_ASSET) {
        return unsupported("publication does not supply a compiler DAG");
    }
    Ok(assets)
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize, Serialize)]
struct Header {
    schema: String,
    kind: String,
    source: String,
    version: String,
    mathlib: String,
}

#[cfg(not(verus_keep_ghost))]
impl Header {
    fn facts(&self) -> policy::Header<'_> {
        policy::Header {
            schema: self.schema.as_bytes(),
            kind: self.kind.as_bytes(),
            source: self.source.as_bytes(),
            version: self.version.as_bytes(),
            mathlib: self.mathlib.as_bytes(),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Index {
    #[serde(flatten)]
    header: Header,
    targets: BTreeMap<String, Value>,
    shards: BTreeMap<String, Value>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Plan {
    #[serde(flatten)]
    header: Header,
    targets: BTreeMap<String, Value>,
    compiler_dag: CompilerDag,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct CompilerDag {
    environment: Value,
    modules: BTreeMap<String, Value>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct CompilerRequest {
    module: String,
    version: String,
    checkout: Checkout,
    assets: Assets,
}

// The producer's seven-slot compiler DAG module row.
#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct ModuleRow(String, String, String, Vec<Value>, bool, Vec<Value>, bool);

#[cfg(not(verus_keep_ghost))]
fn ordinary_module<'a>(plan: &'a Plan, module: &str, source: &str) -> Option<&'a Value> {
    let (graph_name, graph) = plan.targets.get_key_value(module)?;
    let (dag_name, row) = plan.compiler_dag.modules.get_key_value(module)?;
    let ModuleRow(package, path, build, extra, conditional, shared, plugin) =
        serde_json::from_value(row.clone()).ok()?;
    let deps = graph.get("deps")?.as_array()?.len();
    policy::ordinary_target(
        module.as_bytes(),
        source.as_bytes(),
        &policy::Module {
            graph_name: graph_name.as_bytes(),
            dag_name: dag_name.as_bytes(),
            deps,
            package: package.as_bytes(),
            source: path.as_bytes(),
            build: build.as_bytes(),
            extra_builds: extra.len(),
            conditional_backends: conditional,
            shared_builds: shared.len(),
            plugin_input: plugin,
        },
    )
    .then_some(graph)
}

#[cfg(not(verus_keep_ghost))]
fn compiler(request: CompilerRequest, index: Index, plan: Plan) -> Result<Value> {
    let checkout = request.checkout;
    let module = request.module;
    let version = request.version.as_bytes();
    let mathlib = checkout
        .environment
        .1
        .first()
        .and_then(|partition| partition.split_once('/'))
        .map(|(revision, _)| revision)
        .ok_or("invalid resolved mathlib revision")?;
    if !policy::addressed_tag(version, checkout.source.as_bytes(), false)
        || !policy::compiler_headers(
            &index.header.facts(),
            &plan.header.facts(),
            checkout.source.as_bytes(),
            version,
            mathlib.as_bytes(),
        )
    {
        return Err("compiler publication identity mismatch".into());
    }
    let Some(graph) = ordinary_module(&plan, &module, &checkout.input.source) else {
        return unsupported("module has dependency or backend obligations");
    };
    let Some((indexed_module, target)) = index.targets.get_key_value(&module) else {
        return Err("compiler inputs do not match the published plan".into());
    };
    let key = string(target, "key")?;
    let index_input = match target.get("compiler_input") {
        None => key,
        Some(value) => value
            .as_str()
            .ok_or("compiler inputs do not match the published plan")?,
    };
    if !policy::compiler_inputs(
        module.as_bytes(),
        indexed_module.as_bytes(),
        checkout.input.compiler_input.as_bytes(),
        string(graph, "key")?.as_bytes(),
        index_input.as_bytes(),
        &serde_json::to_vec(&checkout.environment)?,
        &serde_json::to_vec(&plan.compiler_dag.environment)?,
    ) {
        return Err("compiler inputs do not match the published plan".into());
    }
    let target_shard = string(target, "shard")?;
    let (shard_id, shard) = index
        .shards
        .get_key_value(target_shard)
        .ok_or("shard missing from index")?;
    let asset_name = string(shard, "asset")?;
    let Some(asset) = request.assets.get(asset_name) else {
        return unsupported("shard uses a separate publication owner");
    };
    if !policy::physical_owner(
        target_shard.as_bytes(),
        shard_id.as_bytes(),
        string(shard, "version")?.as_bytes(),
        version,
        asset_name.as_bytes(),
        string(asset, "name")?.as_bytes(),
    ) {
        return unsupported("shard uses a separate publication owner");
    }
    let mut plan_header = serde_json::to_value(plan.header)?;
    plan_header["compiler_dag"] = json!({"environment": plan.compiler_dag.environment});
    Ok(json!({
        "asset": asset,
        "sha256": string(shard, "sha256")?,
        "bytes": shard.get("bytes").ok_or("missing shard byte count")?,
        "plan": plan_header
    }))
}

#[cfg(not(verus_keep_ghost))]
fn string<'a>(row: &'a Value, field: &str) -> Result<&'a str> {
    row[field]
        .as_str()
        .ok_or_else(|| format!("missing or invalid {field}").into())
}

#[cfg(not(verus_keep_ghost))]
fn read<T: DeserializeOwned>(path: &Path) -> Result<T> {
    Ok(serde_json::from_reader(BufReader::new(File::open(path)?))?)
}

#[cfg(not(verus_keep_ghost))]
fn request<T: DeserializeOwned>() -> Result<T> {
    Ok(serde_json::from_reader(io::stdin().lock())?)
}

#[cfg(not(verus_keep_ghost))]
fn run(args: &[OsString]) -> Result<Value> {
    match args {
        [command] if command == "report-observed-receipts" => {
            let (units, entries, physical) = request()?;
            match compiler_receipts::runtime::observed(units, entries, physical)? {
                Some(rows) => Ok(rows),
                None => unsupported("report receipts require the rolling reader"),
            }
        }
        [command] if command == "pack-report-shard" => {
            Ok(report_shard_pack::runtime::command(request()?)?)
        }
        [command, root, version, module, admission] if command == "checkout" => {
            Ok(serde_json::to_value(checkout(
                Path::new(root),
                version.to_str().ok_or("invalid compiler version")?,
                module,
                Path::new(admission),
                request()?,
            )?)?)
        }
        [command, root] if command == "environment" => Ok(serde_json::to_value(environment(
            Path::new(root),
            request()?,
        )?)?),
        [command, root, module, admission] if command == "recheck" => {
            recheck(Path::new(root), module, Path::new(admission), request()?)?;
            Ok(Value::Null)
        }
        [command] if command == "release" => Ok(serde_json::to_value(release(request()?)?)?),
        [command, index, plan] if command == "compiler" => {
            compiler(request()?, read(Path::new(index))?, read(Path::new(plan))?)
        }
        _ => Err(
            "usage: trureturing-compiler-publication checkout|environment|recheck|release|compiler"
                .into(),
        ),
    }
}

#[cfg(not(verus_keep_ghost))]
fn probe_producer(args: &[OsString]) -> io::Result<ExitCode> {
    let [directory] = args else {
        eprintln!("judge-lean-producer: BUNDLE_DIRECTORY is required");
        return Ok(ExitCode::from(2));
    };
    if directory.is_empty() {
        eprintln!("judge-lean-producer: BUNDLE_DIRECTORY is required");
        return Ok(ExitCode::from(2));
    }
    let directory = Path::new(directory);
    if !directory.is_dir() {
        eprintln!("JUDGE_LEAN_PRODUCER fallback reason=bundle-absent");
        return Ok(ExitCode::SUCCESS);
    }
    let directory = directory.canonicalize()?;
    let dll = directory.join("StrataLint.Lean.dll");
    let complete = dll.is_file()
        && directory.join("StrataLint.Lean.deps.json").is_file()
        && directory
            .join("StrataLint.Lean.runtimeconfig.json")
            .is_file();
    if !complete {
        eprintln!("JUDGE_LEAN_PRODUCER fallback reason=bundle-incomplete");
        return Ok(ExitCode::SUCCESS);
    }

    // Preserve the ordering of the process's stdout and stderr, as in the shell probe.
    let (mut output, writer) = io::pipe()?;
    let child = Command::new("dotnet")
        .arg(&dll)
        .stdout(writer.try_clone()?)
        .stderr(writer)
        .spawn();
    let mut message = Vec::new();
    let mut status = None;
    if let Ok(mut child) = child {
        let read = output.read_to_end(&mut message);
        let exit = child.wait()?;
        read?;
        status = exit.code();
    }
    while message.last() == Some(&b'\n') {
        message.pop();
    }
    if policy::runnable_producer(complete, status.unwrap_or(-1), &message) {
        eprintln!("JUDGE_LEAN_PRODUCER reused");
        let mut out = io::stdout().lock();
        out.write_all(dll.as_os_str().as_encoded_bytes())?;
        out.write_all(b"\n")?;
    } else {
        eprintln!("JUDGE_LEAN_PRODUCER fallback reason=bundle-not-runnable");
    }
    Ok(ExitCode::SUCCESS)
}

#[cfg(not(verus_keep_ghost))]
fn facet_members(
    input: impl Read,
    mut output: impl Write,
) -> std::result::Result<(), Box<dyn Error>> {
    let (reports, inputs) = serde_json::from_reader(input)?;
    let bytes = report_shard_pack::runtime::facet_members(reports, inputs)?;
    output.write_all(&bytes)?;
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn main() -> ExitCode {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    if matches!(args.as_slice(), [cmd] if cmd == "report-facet-members") {
        return match facet_members(io::stdin().lock(), io::stdout().lock()) {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("{error}");
                ExitCode::FAILURE
            }
        };
    }
    if args
        .first()
        .is_some_and(|command| command == "compiler-progress")
    {
        return progress::runtime::run(&args[1..]);
    }
    if matches!(args.first(), Some(cmd) if cmd=="run-compiler-units") {
        return assigned_units::runtime::assignment_command(&args[1..]);
    }
    if matches!(args.first(),Some(cmd) if cmd=="pack-compiler-shard" || cmd=="measure-compiler-shards" || cmd=="publish-compiler-shards")
    {
        return module_promotion::runtime::pack_shard_command(&args);
    }
    if matches!(args.first(),Some(cmd) if cmd=="pack-compiler-unit" || cmd=="publish-compiler-unit")
    {
        return module_promotion::runtime::pack_unit_command(
            &args[1..],
            args[0] == "publish-compiler-unit",
        );
    }
    if matches!(args.first(),Some(cmd) if cmd=="restore-compiler-members") {
        return module_promotion::runtime::restore_command(&args[1..]);
    }
    if matches!(args.first(),Some(cmd) if cmd=="fetch-compiler-archive") {
        return module_promotion::runtime::fetch_command(&args[1..]);
    }
    if matches!(args.first(),Some(cmd) if cmd=="compiler-archive-inventory") {
        return module_promotion::runtime::inventory_command(&args[1..], None, None);
    }
    if matches!(args.as_slice(),[cmd,_,_,_,_,_] if cmd=="select-compiler-archive") {
        return module_promotion::runtime::inventory_command(&args[1..5], Some(&args[5]), None);
    }
    if matches!(args.as_slice(),[cmd,_,_,_,_,_,_] if cmd=="stage-compiler-archive" || cmd=="restore-compiler-archive")
    {
        return module_promotion::runtime::inventory_command(
            &args[1..5],
            Some(&args[5]),
            Some((&args[6], args[0] == "restore-compiler-archive")),
        );
    }
    if matches!(args.first(),Some(cmd) if cmd=="compiler-lane-layout") {
        return compiler_pending::runtime::lane_command(&args[1..]);
    }
    if matches!(args.first(),Some(cmd) if cmd=="run-compiler-shard-lane") {
        return compiler_pending::runtime::worker_command(&args[1..]);
    }
    if matches!(args.as_slice(),[cmd,_] if cmd=="compiler-receipt-scopes") {
        return compiler_pending::runtime::scope_command(&args[1]);
    }
    if matches!(args.as_slice(),[cmd,_] if cmd=="check-compiler-schedule") {
        return compiler_pending::runtime::schedule_command(&args[1]);
    }
    if matches!(args.as_slice(),[cmd,_] if cmd=="ready-compiler-batches") {
        return compiler_ready::runtime::run(&args[1]);
    }
    if matches!(args.as_slice(), [cmd,_] if cmd=="plan-compiler-dispatch" || cmd=="recover-compiler-dispatch" || cmd=="check-compiler-release")
        || matches!(args.as_slice(), [cmd,_,_] if cmd=="encode-compiler-dispatch")
    {
        return compiler_dispatch::runtime::run(&args);
    }
    if matches!(args.as_slice(), [cmd,_] | [cmd,_,_] if cmd=="compiler-result-artifact") {
        return compiler_jobs::runtime::artifact_command(
            &args[1],
            args.get(2).map(|arg| arg.as_os_str()),
        );
    }
    if matches!(args.as_slice(),[cmd,_] if cmd=="select-compiler-runs" || cmd=="resolve-compiler-dispatch" || cmd=="compiler-job-results")
    {
        return compiler_jobs::runtime::run(&args[1], &args[0]);
    }
    if matches!(args.as_slice(),[cmd,_,_] if cmd=="compose-compiler-matrix") {
        return compiler_matrix::runtime::build(&args[1], &args[2]);
    }
    if matches!(args.as_slice(),[cmd,_,_,_] if cmd=="select-compiler-matrix") {
        return compiler_matrix::runtime::run(&args[1], &args[2], &args[3]);
    }
    if matches!(args.first(),Some(cmd) if cmd=="run-compiler-shard-batch") {
        return compiler_pending::runtime::batch_command(&args[1..]);
    }
    if matches!(args.as_slice(),[cmd,_,_,_] if cmd=="compiler-restore-inputs") {
        return compiler_receipts::runtime::check_command(&args[1], &args[3], Some(&args[2]));
    }
    if matches!(args.as_slice(),[cmd,_] if cmd=="check-compiler-results" || cmd=="check-compiler-batch")
    {
        return compiler_receipts::runtime::results_command(
            &args[1],
            args[0] == "check-compiler-batch",
        );
    }
    if matches!(args.as_slice(),[cmd,_,_] if cmd=="check-compiler-receipts") {
        return compiler_receipts::runtime::check_command(&args[1], &args[2], None);
    }
    if matches!(args.first(),Some(cmd) if cmd=="compiler-pending-shards") {
        return compiler_pending::runtime::run(&args[1..]);
    }
    if matches!(args.as_slice(),[cmd,_] if cmd=="compiler-receipts") {
        return module_promotion::runtime::receipt_command(&args[1]);
    }
    if matches!(args.as_slice(),[cmd,_] if cmd=="discover-legacy-inputs") {
        return legacy_discovery::runtime::run(&args[1]);
    }
    if matches!(args.as_slice(),[cmd,_,_] if cmd=="check-legacy-receipt") {
        return legacy_receipt::runtime::run(&args[1], &args[2]);
    }
    if args
        .first()
        .is_some_and(|cmd| cmd == "legacy-checkpoint-keys")
    {
        return legacy_keys::runtime::run(&args[1..]);
    }
    if args
        .first()
        .is_some_and(|command| command == "compiler-source-keys")
    {
        return compiler_keys::runtime::run(&args[1..]);
    }
    if args
        .first()
        .is_some_and(|command| command == "compiler-source-graph")
    {
        return source_graph::runtime::run(&args[1..]);
    }
    if args
        .first()
        .is_some_and(|cmd| cmd == "inspector-materials-stream")
    {
        return inspector_materials::runtime::run(&args[1..]);
    }
    if args.first().is_some_and(|cmd| cmd == "inspector-prepare") {
        return inspector_prepare::runtime::run(&args[1..]);
    }
    if args.first().is_some_and(|cmd| cmd == "inspector-module") {
        return inspector_module::runtime::run(&args[1..]);
    }
    if args.first().is_some_and(|cmd| cmd == "inspector-batch") {
        return inspector_batch::runtime::run(&args[1..]);
    }
    if args.first().is_some_and(|cmd| cmd == "inspector-windows") {
        return inspector_windows::runtime::run(&args[1..]);
    }
    if args.len() == 1 && args[0] == "inspector-batch-size" {
        return inspector_batch::runtime::size();
    }
    if args.first().is_some_and(|cmd| cmd == "lean-utility-input") {
        return inspector_utility::runtime::run(&args[1..]);
    }
    if matches!(args.as_slice(), [cmd, _] if cmd == "report-utility-inputs") {
        return utility_inputs::runtime::run(&args[1]);
    }
    if args
        .first()
        .is_some_and(|cmd| cmd == "report-utility-workspace")
    {
        return utility_workspace::runtime::run(&args[1..]);
    }
    if matches!(args.as_slice(), [cmd] if cmd == "select-report-modules") {
        return report_selection::runtime::run();
    }
    if matches!(args.as_slice(), [cmd, _] if cmd == "project-report-targets") {
        return compiler_keys::runtime::report(&args[1], false);
    }
    if matches!(args.as_slice(), [cmd, _] if cmd == "checkout-report-targets") {
        return compiler_keys::runtime::checkout(&args[1]);
    }
    if matches!(args.as_slice(), [cmd, _] if cmd == "report-target-scope") {
        return compiler_keys::runtime::report(&args[1], true);
    }
    if matches!(args.as_slice(), [cmd, _] if cmd == "plan-module-shards") {
        return shard_plan::runtime::run(&args[1], false);
    }
    if matches!(args.as_slice(), [cmd, _] if cmd == "schedule-compiler-units") {
        return compiler_schedule::runtime::run(&args[1]);
    }
    if matches!(args.as_slice(), [cmd, _] if cmd == "recover-compiler-candidates") {
        return compiler_recovery::runtime::run(&args[1]);
    }
    if matches!(args.as_slice(), [cmd, _] if cmd == "publish-compiler-catalog") {
        return compiler_writer::runtime::run(&args[1], false);
    }
    if matches!(args.as_slice(), [cmd, _] if cmd == "publish-compiler-plan") {
        return compiler_writer::runtime::run(&args[1], true);
    }
    if matches!(args.as_slice(), [cmd, _] if cmd == "snapshot-compiler-workers" || cmd=="read-compiler-workers")
    {
        return compiler_workers::runtime::run(&args[1], args[0] == "read-compiler-workers");
    }
    if matches!(args.as_slice(), [cmd, _] if cmd == "select-compiler-inputs") {
        return compiler_selection::runtime::run(&args[1]);
    }
    if matches!(args.as_slice(), [cmd, _] if cmd == "select-legacy-compiler-inputs") {
        return compiler_legacy::runtime::run(&args[1]);
    }
    if matches!(args.as_slice(), [cmd, _] if cmd == "read-compiler-archive") {
        return compiler_archive::runtime::run(&args[1]);
    }
    if matches!(args.as_slice(), [cmd, _] if cmd == "classify-compiler-imports") {
        return compiler_imports::runtime::run(&args[1]);
    }
    if matches!(args.as_slice(), [cmd, _] if cmd == "recover-compiler-groups") {
        return compiler_layout::runtime::run(&args[1]);
    }
    if matches!(args.as_slice(), [cmd, _] if cmd == "plan-report-shards") {
        return shard_plan::runtime::run(&args[1], true);
    }
    if matches!(args.as_slice(), [cmd, _] if cmd == "report-publication-plan") {
        return report_matrix::runtime::run(&args[1]);
    }
    if matches!(args.as_slice(), [cmd, _] if cmd == "observe-report-plan") {
        return report_matrix::runtime::observe(&args[1]);
    }
    if matches!(args.as_slice(), [cmd, _] if cmd == "publish-report-plan") {
        return report_matrix::runtime::publish(&args[1]);
    }
    if matches!(args.as_slice(), [cmd] if cmd == "plan-report-checkout") {
        return report_matrix::runtime::job();
    }
    if matches!(args.as_slice(), [cmd] if cmd == "plan-compiler-checkout") {
        return compiler_checkout::runtime::job();
    }
    if args
        .first()
        .is_some_and(|arg| arg == "recover-module-receipts")
    {
        return module_promotion::runtime::recover(&args[1..]);
    }
    if args
        .first()
        .is_some_and(|command| command == "read-published-index")
    {
        return module_promotion::runtime::read_baseline(&args[1..]);
    }
    if args
        .first()
        .is_some_and(|cmd| cmd == "select-published-compiler")
    {
        return module_promotion::runtime::select_published(&args[1..], false);
    }
    if args
        .first()
        .is_some_and(|cmd| cmd == "fetch-local-compiler")
    {
        return module_promotion::runtime::fetch_local(&args[1..]);
    }
    if args
        .first()
        .is_some_and(|cmd| cmd == "restore-published-compiler")
    {
        return module_promotion::runtime::select_published(&args[1..], true);
    }
    if matches!(args.as_slice(),[arg, _] if arg=="read-published-report-pair") {
        return module_promotion::runtime::read_report_pair(&args[1]);
    }
    if matches!(args.as_slice(),[arg, _] if arg == "recover-publication-layout") {
        return module_promotion::runtime::recover_layout(&args[1]);
    }
    if matches!(args.as_slice(),[arg] if arg == "replay-compiler-plan") {
        return module_promotion::runtime::replay_compiler_plan();
    }
    if args.first().is_some_and(|arg| arg == "stage-module-index") {
        return module_promotion::runtime::stage(&args[1..]);
    }
    if args.first().is_some_and(|arg| arg == "reuse-module-index") {
        return staged_compiler::runtime::module_index(&args[1..], true);
    }
    if args
        .first()
        .is_some_and(|arg| arg == "assemble-module-index")
    {
        return staged_compiler::runtime::module_index(&args[1..], false);
    }
    if args
        .first()
        .is_some_and(|arg| arg == "promote-module-index")
    {
        return module_promotion::runtime::run(&args[1..]);
    }
    if args
        .first()
        .is_some_and(|arg| arg == "module-request" || arg == "module-result")
    {
        return module_publication::runtime::run(&args);
    }
    if args.first().is_some_and(|arg| arg == "adopt-preparation") {
        return match preparation_adopt::runtime::run(&args[1..]) {
            Ok(true) => ExitCode::SUCCESS,
            Ok(false) => ExitCode::from(2),
            Err(error) => {
                eprintln!("PR_CACHE_ERROR {error}");
                ExitCode::from(2)
            }
        };
    }
    if args.first().is_some_and(|arg| arg == "pack-preparation") {
        return match preparation_pack::runtime::run(&args[1..]) {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("PR_CACHE_ERROR {error}");
                ExitCode::from(2)
            }
        };
    }
    if let [command, root, mode] = args.as_slice() {
        if command == "preparation-context" {
            return match pr_preparation::runtime::context(Path::new(root), mode) {
                Ok(record) => {
                    println!("{record}");
                    ExitCode::SUCCESS
                }
                Err(error) => {
                    eprintln!("PR_CACHE_ERROR {error}");
                    ExitCode::from(2)
                }
            };
        }
    }
    if args.first().is_some_and(|arg| arg == "report-index-digest") {
        return staged_compiler::runtime::report_index_digest(&args[1..]);
    }
    if let [op, requested, observed] = args.as_slice() {
        if op == "--match-approved-producer" {
            return if publication_policy::approved_producer(
                requested.as_encoded_bytes(),
                observed.as_encoded_bytes(),
            ) {
                ExitCode::SUCCESS
            } else {
                ExitCode::FAILURE
            };
        }
    }
    if args.first().is_some_and(|arg| arg == "--package-lake-seed") {
        return match lake_seed::runtime::package(&args[1..]) {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("Lake seed packaging: {error}");
                ExitCode::FAILURE
            }
        };
    }
    if args.first().is_some_and(|arg| arg == "restore-lake-seed") {
        return lake_seed::runtime::run(&args[1..]);
    }
    if args
        .first()
        .is_some_and(|arg| arg == "publish-candidate-v4")
    {
        return custom_v4::runtime::run(&args[1..], false, true);
    }
    if args
        .first()
        .is_some_and(|arg| arg == "--candidate-v4-sequence")
    {
        return custom_v4::runtime::run(&args[1..], true, true);
    }
    if args.first().is_some_and(|arg| arg == "publish-custom-v4") {
        return custom_v4::runtime::run(&args[1..], false, false);
    }
    if args
        .first()
        .is_some_and(|arg| arg == "--custom-v4-sequence")
    {
        return custom_v4::runtime::run(&args[1..], true, false);
    }
    if args
        .first()
        .is_some_and(|arg| arg == "public-production-preflight")
    {
        return public_preflight::runtime::run(&args[1..], false);
    }
    if args
        .first()
        .is_some_and(|arg| arg == "--public-preflight-policy")
    {
        return public_preflight::runtime::run(&args[1..], true);
    }
    if args
        .first()
        .is_some_and(|arg| arg == "publish-verified-indexed")
    {
        return write_snapshot::runtime::run(&args[1..], false);
    }
    if args
        .first()
        .is_some_and(|arg| arg == "--verification-write-sequence")
    {
        return write_snapshot::runtime::run(&args[1..], true);
    }
    if args.first().is_some_and(|arg| arg == "select-release-base") {
        return sparse_base::select_packaged(&args[1..]);
    }
    if args
        .first()
        .is_some_and(|arg| arg == "select-sparse-verification")
    {
        return sparse_base::main(&args[1..], true);
    }
    if args
        .first()
        .is_some_and(|arg| arg == "select-verification-base")
    {
        return sparse_base::main(&args[1..], false);
    }
    if args
        .first()
        .is_some_and(|arg| arg == "install-release-base" || arg == "install-sparse-base")
    {
        return sparse_base::install_sparse(&args[1..]);
    }
    if args.first().is_some_and(|arg| arg == "check-sparse-marker") {
        return sparse_base::check_marker(&args[1..]);
    }
    if args
        .first()
        .is_some_and(|arg| arg == "prepare-release-compiler")
    {
        return sparse_base::prepare_release(&args[1..]);
    }
    if args.first().is_some_and(|arg| arg == "prepare-sparse-base") {
        return sparse_base::prepare_sparse(&args[1..]);
    }
    if args
        .first()
        .is_some_and(|arg| arg == "install-verification-base")
    {
        return sparse_base::install(&args[1..]);
    }
    if args
        .first()
        .is_some_and(|arg| arg == "cold-compiler-support")
    {
        return cold_support::runtime::run(&args[1..]);
    }
    if args
        .first()
        .is_some_and(|arg| arg == "open-release-catalog")
    {
        return release_catalog::runtime::run(&args[1..]);
    }
    if args
        .first()
        .is_some_and(|arg| arg == "check-staged-compiler")
    {
        return staged_compiler::runtime::run(&args[1..]);
    }
    if args
        .first()
        .is_some_and(|arg| arg == "checkpoint-pack" || arg == "checkpoint-restore")
    {
        return checkpoint::runtime::run(&args);
    }
    if args.first().is_some_and(|arg| arg == "probe-producer") {
        return probe_producer(&args[1..]).unwrap_or_else(|error| {
            eprintln!("{error}");
            ExitCode::FAILURE
        });
    }
    match run(&args) {
        Ok(value) => {
            println!("{value}");
            ExitCode::SUCCESS
        }
        Err(Failure::Unsupported(reason)) => {
            eprintln!("{reason}");
            ExitCode::from(2)
        }
        Err(Failure::Refused(error)) => {
            eprintln!("{error}");
            ExitCode::FAILURE
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn member_protocol_distinguishes_empty_from_bad_input() {
        let mut out = Vec::new();
        assert!(facet_members(&br#"[[],["unused"]]"#[..], &mut out).is_ok());
        assert!(out.is_empty());
        for invalid in [r#"[["A"],[1]]"#, r#"[["A"]]"#, r#"[[],[]] false"#] {
            assert!(facet_members(invalid.as_bytes(), &mut out).is_err());
            assert!(out.is_empty());
        }
        assert!(facet_members(&br#"[["A"],[]]"#[..], &mut out).is_ok());
        assert_eq!(
            out,
            br#"{"reports": ["A"], "inputs": ["A"], "prebuilt": true}"#
        );
    }

    #[test]
    fn final_checkout_check_refuses_changed_report_selection() {
        let root = Path::new("fixture-checkout");
        let original = "0123456789abcdef0123456789abcdef01234567";
        for (head, status, clean) in [
            (original, "", true),
            (original, " M lean-report-inputs.json", false),
            (original, "?? lean-report-inputs.json", false),
            ("abcdef0123456789abcdef0123456789abcdef01", "", false),
        ] {
            let result = recheck_checkout(root, original, |directory, command, paths| {
                assert_eq!(directory, root);
                match command {
                    ["rev-parse", "--verify", "HEAD"] => {
                        assert!(paths.is_empty());
                        Ok(head.to_owned())
                    }
                    ["status", "--porcelain=v1", "--untracked-files=all", "--"] => {
                        assert_eq!(paths, INPUT_PATHS);
                        assert!(paths.contains(&"lean-report-inputs.json"));
                        Ok(status.to_owned())
                    }
                    _ => panic!("unexpected Git command: {command:?}"),
                }
            });
            if clean {
                assert!(result.is_ok());
            } else {
                match result {
                    Err(Failure::Refused(error)) => {
                        assert_eq!(
                            error.to_string(),
                            "checkout changed during compiler restore"
                        );
                    }
                    _ => panic!("a changed checkout must fail without compatibility fallback"),
                }
            }
        }
    }
}
