//! JSON interface for exact.py. Each operation reads one request from stdin and
//! returns one JSON value on success. The producer probe accepts a directory
//! and writes the physical DLL path when that bundle can be reused. Exit 2 signals a request for the rolling
//! reader, and exit 1 refuses the publication or reports an observation error.
//! The compiler operation reads the authenticated index and plan from private
//! files, retaining the fields needed by the staged compiler admission.
//! Worker selection installs the digest-pinned components from separate Mise
//! profiles and delegates to their native parent-admission or managed-path CLI.

#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

#[path = "../publication_policy.rs"]
mod publication_policy;

// This Cargo integration suite runs the publication binary with release fixtures.
#[cfg(verus_keep_ghost)]
#[path = "../../tests/publication.rs"]
mod publication_fixtures;

#[cfg(not(verus_keep_ghost))]
use publication_policy as policy;
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, Serialize, de::DeserializeOwned};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use sha2::{Digest, Sha256};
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
use std::path::{Path, PathBuf};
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
fn matches_parent(bundle: &Path, root: &Path, run: &OsStr, attempt: &OsStr) -> Result<bool> {
    #[derive(Deserialize)]
    struct ToolsLock {
        sha256: String,
    }
    let source = git(root, &["rev-parse", "--verify", "HEAD"], &[])?;
    let lock: ToolsLock = read(&root.join("Meta/tools-release.json"))?;
    let expected = policy::ParentProducer {
        source: source.as_bytes(),
        pin: lock.sha256.as_bytes(),
        run: run.as_encoded_bytes(),
        attempt: attempt.as_encoded_bytes(),
    };
    let field = |name: &str| fs::read_to_string(bundle.join(name));
    let source = field("source")?;
    let pin = field("tools-pin")?;
    let run = field("parent-run")?;
    let attempt = field("parent-attempt")?;
    let received = policy::ParentProducer {
        source: source.trim_end_matches('\n').as_bytes(),
        pin: pin.trim_end_matches('\n').as_bytes(),
        run: run.trim_end_matches('\n').as_bytes(),
        attempt: attempt.trim_end_matches('\n').as_bytes(),
    };
    Ok(policy::matching_parent(&expected, &received))
}

#[cfg(not(verus_keep_ghost))]
fn verify_parent_manifest(bundle: &Path) -> bool {
    // Use the same checksum-list semantics as the builder's sha256sum. macOS
    // also supplies the compatible Perl checker in its base installation.
    let check = |program: &str, options: &[&str]| {
        Command::new(program)
            .args(options)
            .args(["--check", "--status", "SHA256SUMS"])
            .current_dir(bundle)
            .status()
    };
    let status = check("sha256sum", &[]).or_else(|error| {
        if error.kind() == io::ErrorKind::NotFound {
            check("shasum", &["-a", "256"])
        } else {
            Err(error)
        }
    });
    status.is_ok_and(|status| status.success())
}

#[cfg(not(verus_keep_ghost))]
fn admit_parent_producer(args: &[OsString]) -> io::Result<ExitCode> {
    let [directory, repository, run, attempt] = args else {
        eprintln!("usage: admit-parent-producer BUNDLE REPOSITORY PARENT_RUN PARENT_ATTEMPT");
        return Ok(ExitCode::from(2));
    };
    let bundle = Path::new(directory);
    if bundle.is_dir()
        && matches_parent(bundle, Path::new(repository), run, attempt).unwrap_or(false)
        && verify_parent_manifest(bundle)
    {
        return probe_producer(&args[..1]);
    }
    Ok(ExitCode::SUCCESS)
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
const PRODUCER_TOOL: &str = "http:trureturing-compiler-producer";
#[cfg(not(verus_keep_ghost))]
const RUNTIME_TOOL: &str = "http:trureturing-compiled-judge-runtime";

#[cfg(not(verus_keep_ghost))]
fn current_platform() -> Result<&'static str> {
    match (std::env::consts::OS, std::env::consts::ARCH) {
        ("linux", "x86_64") => Ok("linux-x64"),
        ("linux", "aarch64") => Ok("linux-arm64"),
        ("macos", "aarch64") => Ok("macos-arm64"),
        _ => Err("unsupported worker platform".into()),
    }
}

#[cfg(not(verus_keep_ghost))]
struct WorkerProfile<'a> {
    directory: &'a Path,
    tool: &'static str,
    digest: String,
}

#[cfg(not(verus_keep_ghost))]
impl<'a> WorkerProfile<'a> {
    fn read(directory: &'a Path, tool: &'static str) -> Result<Self> {
        if !directory.is_absolute() || directory.parent().is_none() {
            return Err("worker profile must be an absolute profile directory".into());
        }
        let file = directory.join("mise.toml");
        let raw = fs::read(&file).map_err(|error| format!("{}: {error}", file.display()))?;
        let config: toml::Value = toml::from_str(std::str::from_utf8(&raw)?)
            .map_err(|error| format!("{}: {error}", file.display()))?;
        let platform = current_platform()?;
        let checksum = config
            .get("tools")
            .and_then(|tools| tools.get(tool))
            .and_then(|pin| pin.get("platforms"))
            .and_then(|platforms| platforms.get(platform))
            .and_then(|asset| asset.get("checksum"))
            .and_then(toml::Value::as_str)
            .unwrap_or_default();
        if !policy::platform_checksum(checksum.as_bytes()) {
            return Err(format!(
                "{}: pin a SHA-256 {tool} asset for {platform}",
                file.display()
            )
            .into());
        }
        Ok(Self {
            directory,
            tool,
            digest: format!("{:x}", Sha256::digest(&raw)),
        })
    }

    fn mise(&self) -> Command {
        let mut command = Command::new("mise");
        command
            .arg("-C")
            .arg(self.directory)
            .env("MISE_OVERRIDE_CONFIG_FILENAMES", "mise.toml")
            .env("MISE_CEILING_PATHS", self.directory.parent().unwrap())
            .env("MISE_TRUSTED_CONFIG_PATHS", self.directory);
        command
    }

    fn install(&self, binary: &str) -> Result<PathBuf> {
        let mut install = self.mise();
        install.args(["install", self.tool]);
        let output = install.stderr(Stdio::inherit()).output()?;
        io::stderr().write_all(&output.stdout)?;
        if !output.status.success() {
            return Err(format!("mise install {}: {}", self.tool, output.status).into());
        }
        let output = checked_output(
            self.mise().args(["which", binary, "--tool", self.tool]),
            "mise which",
        )?;
        observed_path(&output, false)
    }
}

#[cfg(not(verus_keep_ghost))]
fn checked_output(command: &mut Command, operation: &str) -> Result<Vec<u8>> {
    let output = command.stderr(Stdio::inherit()).output()?;
    if !output.status.success() {
        io::stderr().write_all(&output.stdout)?;
        return Err(format!("{operation}: {}", output.status).into());
    }
    Ok(output.stdout)
}

#[cfg(not(verus_keep_ghost))]
fn observed_path(output: &[u8], dll: bool) -> Result<PathBuf> {
    let line = std::str::from_utf8(output)?;
    let line = line.strip_suffix('\n').unwrap_or(line);
    let path = Path::new(line);
    if line.chars().any(char::is_control)
        || !path.is_absolute()
        || !path.is_file()
        || (dll && path.extension() != Some(OsStr::new("dll")))
    {
        return Err("expected one absolute path to an existing file".into());
    }
    Ok(path.to_owned())
}

#[cfg(not(verus_keep_ghost))]
fn emit_selection(output: &[u8], allow_empty: bool) -> Result<()> {
    if !(allow_empty && output.is_empty()) {
        observed_path(output, true)?;
        io::stdout().write_all(output)?;
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn select_worker_parent(args: &[OsString]) -> Result<()> {
    let [profile, bundle, repository, run, attempt] = args else {
        return Err(
            "usage: select-worker-parent PROFILE BUNDLE REPOSITORY PARENT_RUN PARENT_ATTEMPT"
                .into(),
        );
    };
    let profile = WorkerProfile::read(Path::new(profile), PRODUCER_TOOL)?;
    let cli = profile.install("trureturing-compiler-publication")?;
    if policy::predecessor_profile(profile.digest.as_bytes()) {
        return Ok(());
    }
    let output = checked_output(
        Command::new(cli)
            .arg("admit-parent-producer")
            .args([bundle, repository, run, attempt])
            .current_dir(repository),
        "admit-parent-producer",
    )?;
    emit_selection(&output, true)
}

#[cfg(not(verus_keep_ghost))]
fn select_worker_managed(args: &[OsString]) -> Result<()> {
    let [runtime, selector] = args else {
        return Err("usage: select-worker-managed RUNTIME_PROFILE SELECTOR_PROFILE".into());
    };
    let runtime = WorkerProfile::read(Path::new(runtime), RUNTIME_TOOL)?;
    let selector = WorkerProfile::read(Path::new(selector), RUNTIME_TOOL)?;
    let binary = "trureturing-compiled-judge-runtime";
    let runtime = runtime.install(binary)?;
    let selector = selector.install(binary)?;
    let output = checked_output(
        Command::new(selector)
            .arg("managed-lean-path")
            .arg("--runtime")
            .arg(runtime),
        "managed-lean-path",
    )?;
    emit_selection(&output, false)
}

#[cfg(not(verus_keep_ghost))]
fn main() -> ExitCode {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let selection = match args.split_first() {
        Some((command, rest)) if command == "select-worker-parent" => {
            Some(select_worker_parent(rest))
        }
        Some((command, rest)) if command == "select-worker-managed" => {
            Some(select_worker_managed(rest))
        }
        _ => None,
    };
    if let Some(result) = selection {
        return match result {
            Ok(()) => ExitCode::SUCCESS,
            Err(Failure::Refused(error)) => {
                eprintln!("{error}");
                ExitCode::FAILURE
            }
            Err(Failure::Unsupported(reason)) => {
                eprintln!("{reason}");
                ExitCode::from(2)
            }
        };
    }
    let producer = match args.split_first() {
        Some((command, rest)) if command == "probe-producer" => Some(probe_producer(rest)),
        Some((command, rest)) if command == "admit-parent-producer" => {
            Some(admit_parent_producer(rest))
        }
        _ => None,
    };
    if let Some(result) = producer {
        return result.unwrap_or_else(|error| {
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
