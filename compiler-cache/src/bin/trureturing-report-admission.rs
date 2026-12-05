#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]

#[path = "../report_policy.rs"]
mod report_policy;

#[cfg(not(verus_keep_ghost))]
use report_policy::{
    bind_archive, bind_archive_members, bind_fields, missing_report_release, selected,
};
#[cfg(not(verus_keep_ghost))]
use serde::{Deserialize, de::DeserializeOwned};
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use sha2::{Digest, Sha256};
#[cfg(not(verus_keep_ghost))]
use std::collections::BTreeMap;
#[cfg(not(verus_keep_ghost))]
use std::error::Error;
#[cfg(not(verus_keep_ghost))]
use std::fmt;
#[cfg(not(verus_keep_ghost))]
use std::fs::{self, File};
#[cfg(not(verus_keep_ghost))]
use std::io::{self, BufRead, BufReader, Write};
#[cfg(not(verus_keep_ghost))]
use std::path::{Component, Path, PathBuf};
#[cfg(not(verus_keep_ghost))]
use std::process::ExitCode;

#[cfg(not(verus_keep_ghost))]
type Result<T> = std::result::Result<T, Box<dyn Error>>;
#[cfg(not(verus_keep_ghost))]
const FORMAT: &str = "stratalint-raw-lean-report-v4";
#[cfg(not(verus_keep_ghost))]
const SCHEMA: &str = "lean-module-shards-v1";
#[cfg(not(verus_keep_ghost))]
const MANIFEST: &str = "shard-members.json";
#[cfg(not(verus_keep_ghost))]
const MAX_METADATA: u64 = 128 * 1024 * 1024;

#[cfg(not(verus_keep_ghost))]
#[derive(Debug)]
struct Unsupported(&'static str);

#[cfg(not(verus_keep_ghost))]
impl fmt::Display for Unsupported {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.0)
    }
}

#[cfg(not(verus_keep_ghost))]
impl Error for Unsupported {}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Index {
    schema: String,
    kind: String,
    version: String,
    source: String,
    mathlib: String,
    compiler_version: Option<String>,
    targets: BTreeMap<String, Target>,
    // A different shard can have a separate owner and need a different reader.
    #[serde(default)]
    shards: BTreeMap<String, Value>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Target {
    shard: String,
    #[serde(flatten)]
    fields: BTreeMap<String, Value>,
}

#[cfg(not(verus_keep_ghost))]
impl Target {
    fn compiler_input(&self) -> Result<&str> {
        match self.fields.get("compiler_input") {
            Some(value) => Ok(value.as_str().ok_or("invalid compiler input")?),
            None => self.text("key"),
        }
    }

    fn text(&self, name: &str) -> Result<&str> {
        Ok(self
            .fields
            .get(name)
            .and_then(Value::as_str)
            .ok_or("missing or invalid report target field")?)
    }

    fn field<T: DeserializeOwned>(&self, name: &str) -> Result<T> {
        Ok(T::deserialize(
            self.fields.get(name).ok_or("missing report target field")?,
        )?)
    }
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Shard {
    artifact_kind: String,
    key: String,
    asset: String,
    version: String,
    members: Vec<String>,
    fingerprint: String,
    #[serde(flatten)]
    archive: BTreeMap<String, Value>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct CompilerShard {
    key: String,
    members: Vec<String>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Release {
    tag_name: String,
    draft: bool,
    prerelease: bool,
    assets: Vec<Asset>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct ReleaseLookup {
    exit_code: i32,
    http_status: Option<u16>,
    body: Option<String>,
    diagnostic: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct GitHubError {
    message: String,
    #[serde(default)]
    status: Value,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct TagReference {
    #[serde(rename = "ref")]
    name: String,
    object: TagObject,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct TagObject {
    #[serde(rename = "type")]
    kind: String,
    sha: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Asset {
    name: String,
    label: Option<String>,
    #[serde(flatten)]
    upload: serde_json::Map<String, Value>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Upload {
    id: u64,
    state: String,
    size: u64,
    digest: String,
}

#[cfg(not(verus_keep_ghost))]
impl Upload {
    fn sha256(&self, max_size: u64) -> Result<&str> {
        let sha = self.digest.strip_prefix("sha256:");
        match sha {
            Some(sha)
                if self.id > 0
                    && self.state == "uploaded"
                    && self.size > 0
                    && self.size <= max_size
                    && hex(sha, 64) =>
            {
                Ok(sha)
            }
            _ => Err("invalid report release asset metadata".into()),
        }
    }
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Request {
    root: PathBuf,
    work: PathBuf,
    module: String,
    source: String,
    current: String,
    compiler: Index,
    release_lookup: ReleaseLookup,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct ManifestRow {
    report: bool,
    paths: [String; 3],
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Unpacked {
    members: u64,
    inspector_available: bool,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(rename_all = "snake_case", tag = "inspector")]
enum Observations {
    Valid {
        document_sha256: String,
        lake_hashes: [String; 1],
    },
    Invalid {
        error: String,
    },
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct ReportDocument {
    schema: String,
    modules: [ReportRow; 1],
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct ReportRow {
    module: String,
    source_path: String,
    source_sha256: String,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct ReportSelection {
    report_modules: PathSet,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct PathSet {
    include: Vec<Include>,
    exclude: Vec<String>,
}

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Include {
    pattern: String,
    #[serde(rename = "optional")]
    _optional: bool,
}

#[cfg(not(verus_keep_ghost))]
fn bound(expected: &[&str], actual: &[&str]) -> bool {
    let expected: Vec<_> = expected.iter().map(|s| s.as_bytes()).collect();
    let actual: Vec<_> = actual.iter().map(|s| s.as_bytes()).collect();
    bind_fields(&expected, &actual)
}

#[cfg(not(verus_keep_ghost))]
fn hex(value: &str, digits: usize) -> bool {
    value.len() == digits
        && value
            .bytes()
            .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

#[cfg(not(verus_keep_ghost))]
fn module_name(value: &str) -> bool {
    value.split('.').all(|part| {
        !part.is_empty() && part.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
    })
}

#[cfg(not(verus_keep_ghost))]
fn regular(root: &Path, relative: &Path) -> Result<File> {
    let mut path = root.to_path_buf();
    let mut parts = relative.components().peekable();
    while let Some(Component::Normal(part)) = parts.next() {
        path.push(part);
        let kind = fs::symlink_metadata(&path)?.file_type();
        if parts.peek().is_some() {
            if !kind.is_dir() {
                return Err("report path traverses a non-directory or link".into());
            }
        } else if kind.is_file() {
            return Ok(File::open(path)?);
        }
    }
    Err("report path does not identify a regular file".into())
}

#[cfg(not(verus_keep_ghost))]
fn read<T: DeserializeOwned>(root: &Path, path: impl AsRef<Path>) -> Result<T> {
    Ok(serde_json::from_reader(BufReader::new(regular(
        root,
        path.as_ref(),
    )?))?)
}

#[cfg(not(verus_keep_ghost))]
fn sha256(file: &mut File) -> io::Result<(u64, String)> {
    let mut sha = Sha256::new();
    let length = io::copy(file, &mut sha)?;
    Ok((length, format!("{:x}", sha.finalize())))
}

#[cfg(not(verus_keep_ghost))]
fn key(value: Value) -> Result<String> {
    Ok(format!("{:x}", Sha256::digest(serde_json::to_vec(&value)?)))
}

#[cfg(not(verus_keep_ghost))]
fn authenticate(file: &mut File, bytes: u64, sha: &str) -> Result<()> {
    if file.metadata()?.len() != bytes {
        return Err("report asset length differs from the publication".into());
    }
    let (length, digest) = sha256(file)?;
    if !bind_archive(bytes, sha.as_bytes(), length, digest.as_bytes()) {
        return Err("report asset length or digest differs from the publication".into());
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn validate_compiler(request: &Request) -> Result<()> {
    let compiler = &request.compiler;
    if !module_name(&request.module)
        || request
            .module
            .split('.')
            .any(|part| part.as_bytes()[0].is_ascii_digit())
        || !hex(&compiler.source, 40)
        || !hex(&compiler.mathlib, 40)
        || !hex(&request.current, 64)
        || !bound(
            &[
                SCHEMA,
                "compiler",
                &format!("lean-modules-{}", compiler.source),
                &format!("{}.lean", request.module.replace('.', "/")),
            ],
            &[
                &compiler.schema,
                &compiler.kind,
                &compiler.version,
                &request.source,
            ],
        )
    {
        return Err("invalid prerequisite compiler identity or source path".into());
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn companion_release(lookup: &ReleaseLookup) -> Result<Release> {
    let body = lookup.body.as_deref().unwrap_or_default();
    if lookup.exit_code == 0 && lookup.http_status == Some(200) {
        return Ok(serde_json::from_str(body)?);
    }
    let error = serde_json::from_str::<GitHubError>(body).ok();
    if let Some(error) = &error {
        let github_status = error
            .status
            .as_u64()
            .and_then(|status| u16::try_from(status).ok())
            .or_else(|| {
                let text = error.status.as_str()?;
                let status: u16 = text.parse().ok()?;
                (text == status.to_string()).then_some(status)
            });
        if missing_report_release(
            lookup.exit_code,
            lookup.http_status,
            github_status,
            error.message.as_bytes(),
        ) {
            return Err(Unsupported("companion report release is missing").into());
        }
    }
    let diagnostic = if lookup.diagnostic.is_empty() {
        error
            .as_ref()
            .map_or("missing or invalid GitHub response", |error| {
                error.message.as_str()
            })
    } else {
        &lookup.diagnostic
    };
    let status = lookup
        .http_status
        .map_or("unavailable".to_owned(), |status| status.to_string());
    Err(format!(
        "companion report release lookup failed (gh exit {}, HTTP {status}): {diagnostic}",
        lookup.exit_code
    )
    .into())
}

#[cfg(not(verus_keep_ghost))]
fn release_assets<'a>(
    release: &'a Release,
    reference: &TagReference,
    version: &str,
    source: &str,
) -> Result<BTreeMap<&'a str, &'a Asset>> {
    if release.draft
        || release.prerelease
        || !bound(
            &[version, &format!("refs/tags/{version}"), "commit", source],
            &[
                &release.tag_name,
                &reference.name,
                &reference.object.kind,
                &reference.object.sha,
            ],
        )
    {
        return Err("release does not identify the published source".into());
    }
    let mut assets = BTreeMap::new();
    for asset in &release.assets {
        if assets.insert(asset.name.as_str(), asset).is_some() {
            return Err("duplicate release asset".into());
        }
    }
    Ok(assets)
}

#[cfg(not(verus_keep_ghost))]
fn paired_shard(request: &Request, report: &Index, version: &str) -> Result<Shard> {
    let compiler = &request.compiler;
    let module = &request.module;
    if !bound(
        &[
            &compiler.schema,
            "report",
            version,
            &compiler.version,
            &compiler.source,
            &compiler.mathlib,
        ],
        &[
            &report.schema,
            &report.kind,
            &report.version,
            report.compiler_version.as_deref().unwrap_or_default(),
            &report.source,
            &report.mathlib,
        ],
    ) {
        return Err("unpaired report publication".into());
    }
    let target = report
        .targets
        .get(module)
        .ok_or(Unsupported("module needs the report selection reader"))?;
    let inputs: Vec<String> = target.field("report_inputs")?;
    let inputs: Vec<_> = inputs.iter().map(String::as_str).collect();
    let expected_key = key(json!([
        "report-v1",
        module,
        FORMAT,
        null,
        [[module, request.current]]
    ]))?;
    if !bound(&[module], &inputs) || !bound(&[&expected_key], &[target.text("key")?]) {
        return Err(Unsupported("module has additional report inputs").into());
    }
    let compiler_target = compiler
        .targets
        .get(module)
        .ok_or("missing compiler target")?;
    let physical = &compiler_target.shard;
    let target_input: &str = target.text("compiler_input")?;
    if !bound(
        &[physical, &request.current, &request.current],
        &[
            &target.shard,
            target_input,
            compiler_target.compiler_input()?,
        ],
    ) {
        return Err("report differs from the admitted compiler target".into());
    }
    let compiler_shard = CompilerShard::deserialize(
        compiler
            .shards
            .get(physical)
            .ok_or("missing paired compiler shard")?,
    )?;
    let shard = Shard::deserialize(report.shards.get(physical).ok_or("missing report shard")?)?;
    let members: Vec<_> = report
        .targets
        .iter()
        .filter(|(_, target)| &target.shard == physical)
        .collect();
    let member_keys: Vec<_> = members
        .iter()
        .map(|(name, target)| Ok([name.as_str(), target.text("key")?]))
        .collect::<Result<_>>()?;
    let fingerprint = key(json!([
        [compiler.schema, "report"],
        compiler.mathlib,
        member_keys
    ]))?;
    let names: Vec<_> = members.iter().map(|(name, _)| name.as_str()).collect();
    let indexed_names: Vec<_> = shard.members.iter().map(String::as_str).collect();
    let expected_key = format!("{}-report", compiler_shard.key);
    if !bound(&names, &indexed_names)
        || !bound(
            &[&fingerprint, "report", &expected_key, &expected_key],
            &[
                &shard.fingerprint,
                &shard.artifact_kind,
                &shard.key,
                &shard.asset,
            ],
        )
    {
        return Err("report shard differs from compiler membership or fingerprint".into());
    }
    for (name, target) in members {
        let compiler_target = compiler
            .targets
            .get(name)
            .ok_or("missing paired compiler member")?;
        if !module_name(name)
            || !hex(target.text("key")?, 64)
            || !compiler_shard.members.contains(name)
            || !bound(
                &[physical, compiler_target.compiler_input()?],
                &[&compiler_target.shard, target.text("compiler_input")?],
            )
        {
            return Err("report shard member differs from the paired compiler".into());
        }
    }
    Ok(shard)
}

#[cfg(not(verus_keep_ghost))]
fn paths(module: &str) -> [String; 3] {
    let zip = format!("lean-inspector/modules/{module}.zip");
    let hash = format!("{zip}.hash");
    let trace = format!("{zip}.trace");
    [zip, hash, trace]
}

#[cfg(not(verus_keep_ghost))]
fn archive_paths(work: &Path, module: &str, shard: &Shard, count: u64) -> Result<[String; 3]> {
    let manifest: BTreeMap<String, ManifestRow> = read(work, "report/shard-members.json")?;
    if !bind_archive_members(shard.members.len(), manifest.len(), count) {
        return Err("report archive members differ from the index".into());
    }
    for name in &shard.members {
        let row = manifest
            .get(name)
            .ok_or("report archive members differ from the index")?;
        let expected = paths(name);
        let mut actual = row.paths.each_ref().map(String::as_str);
        actual.sort_unstable();
        if !row.report || !bound(&expected.each_ref().map(String::as_str), &actual) {
            return Err("report archive paths differ from module ownership".into());
        }
        for path in expected {
            regular(work, &Path::new("report").join(path))?;
        }
    }
    Ok(manifest
        .get(module)
        .ok_or("requested module absent from report archive")?
        .paths
        .clone())
}

#[cfg(not(verus_keep_ghost))]
fn matches_glob(pattern: &str, source: &str) -> Result<bool> {
    if pattern.is_empty()
        || pattern != pattern.trim()
        || pattern
            .bytes()
            .any(|b| !matches!(b, b' '..=b'~') || matches!(b, b'\\' | b'?'))
        || pattern
            .split('/')
            .any(|part| matches!(part, "" | "." | ".."))
    {
        return Err(format!("unsafe report_modules pattern {pattern:?}").into());
    }
    // Each row records the source prefixes consumed by the glob so far.
    let source = source.as_bytes();
    let mut ends = vec![false; source.len() + 1];
    let mut next = ends.clone();
    ends[0] = true;
    let mut pattern = pattern.as_bytes();
    while let Some((&literal, rest)) = pattern.split_first() {
        match pattern {
            [b'*', b'*', b'/', rest @ ..] => {
                let mut prefix = false;
                next[0] = ends[0];
                for (i, &b) in source.iter().enumerate() {
                    prefix |= ends[i];
                    next[i + 1] = ends[i + 1] || (prefix && b == b'/');
                }
                pattern = rest;
            }
            [b'*', rest @ ..] => {
                let across_dirs = rest.first() == Some(&b'*');
                next[0] = ends[0];
                for (i, &b) in source.iter().enumerate() {
                    next[i + 1] = ends[i + 1] || (next[i] && (across_dirs || b != b'/'));
                }
                pattern = if across_dirs { &rest[1..] } else { rest };
            }
            _ => {
                next[0] = false;
                for (i, &b) in source.iter().enumerate() {
                    next[i + 1] = ends[i] && literal == b;
                }
                pattern = rest;
            }
        }
        std::mem::swap(&mut ends, &mut next);
    }
    Ok(ends[source.len()])
}

#[cfg(not(verus_keep_ghost))]
fn select_module(root: &Path, source: &str) -> Result<()> {
    let selection: ReportSelection = read(root, "lean-report-inputs.json")?;
    let includes = selection
        .report_modules
        .include
        .iter()
        .map(|row| matches_glob(&row.pattern, source))
        .collect::<Result<Vec<_>>>()?;
    let excludes = selection
        .report_modules
        .exclude
        .iter()
        .map(|pattern| matches_glob(pattern, source))
        .collect::<Result<Vec<_>>>()?;
    if !selected(&includes, &excludes) {
        return Err(Unsupported("module is outside the checkout report selection").into());
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
fn receive<T: DeserializeOwned>(input: &mut impl BufRead) -> Result<T> {
    let mut line = String::new();
    input.read_line(&mut line)?;
    Ok(serde_json::from_str(&line)?)
}

#[cfg(not(verus_keep_ghost))]
fn send(output: &mut impl Write, record: Value) -> Result<()> {
    writeln!(output, "{record}")?;
    Ok(output.flush()?)
}

#[cfg(not(verus_keep_ghost))]
fn run(input: &mut impl BufRead, output: &mut impl Write) -> Result<()> {
    let request: Request = receive(input)?;
    validate_compiler(&request)?;
    let version = format!("{}-report", request.compiler.version);
    let release = companion_release(&request.release_lookup)?;
    send(output, json!({"tag": version}))?;
    let reference = receive(input)?;
    let assets = release_assets(&release, &reference, &version, &request.compiler.source)?;
    let index = assets
        .get("index.json")
        .filter(|asset| asset.label.as_deref() == Some("verified-report-index"))
        .ok_or(Unsupported(
            "promotion requires the rolling publication reader",
        ))?;
    let index = Upload::deserialize(Value::Object(index.upload.clone()))?;
    let index_sha = index.sha256(MAX_METADATA)?;
    send(output, json!({"index_asset": index.id}))?;

    // The next observation is sent after the index download has completed.
    receive::<()>(input)?;
    let mut index_file = regular(&request.work, Path::new("report-index.json"))?;
    authenticate(&mut index_file, index.size, index_sha)?;
    io::Seek::rewind(&mut index_file)?;
    let report: Index = serde_json::from_reader(BufReader::new(index_file))?;
    let shard = paired_shard(&request, &report, &version)?;
    let asset = assets
        .get(shard.asset.as_str())
        .filter(|_| shard.version == version)
        .ok_or(Unsupported(
            "report shard uses a separate publication owner",
        ))?;
    let bytes = shard
        .archive
        .get("bytes")
        .and_then(Value::as_u64)
        .ok_or("invalid report shard length")?;
    let sha = shard
        .archive
        .get("sha256")
        .and_then(Value::as_str)
        .ok_or("invalid report shard digest")?;
    let asset = Upload::deserialize(Value::Object(asset.upload.clone()))?;
    let asset_sha = asset.sha256(bytes)?;
    if !hex(sha, 64) || !bind_archive(bytes, sha.as_bytes(), asset.size, asset_sha.as_bytes()) {
        return Err("report shard length or digest differs from release asset metadata".into());
    }
    send(
        output,
        json!({"archive_asset": asset.id, "unpack": {
            "sha256": sha, "bytes": bytes, "manifest_path": MANIFEST,
            "manifest_max_bytes": MAX_METADATA,
        }}),
    )?;

    let unpacked: Unpacked = receive(input)?;
    // Chrono verifies this descriptor when unpacking. Measure the staged archive
    // here as well so native admission checks the digest against actual bytes.
    authenticate(
        &mut regular(&request.work, Path::new("report.tar.gz"))?,
        bytes,
        sha,
    )?;
    let owned = archive_paths(&request.work, &request.module, &shard, unpacked.members)?;
    if !unpacked.inspector_available {
        return Err(Unsupported("the independent Inspector is required for paired reports").into());
    }
    select_module(&request.root, &request.source)?;
    let [zip, hash, trace] = paths(&request.module).map(|path| Path::new("report").join(path));
    let zip_sha = sha256(&mut regular(&request.work, &zip)?)?.1;
    let trace_sha = sha256(&mut regular(&request.work, &trace)?)?.1;
    send(output, json!({"artifact": zip, "trace": trace}))?;

    let (inspected_sha, [lake_hash]) = match receive(input)? {
        Observations::Valid {
            document_sha256,
            lake_hashes,
        } => (document_sha256, lake_hashes),
        Observations::Invalid { error } => {
            return Err(format!("Inspector rejected the report: {error}").into());
        }
    };
    let document_path = Path::new("inspection/raw-lean-report.json");
    let mut document_file = regular(&request.work, document_path)?;
    let document_sha = sha256(&mut document_file)?.1;
    io::Seek::rewind(&mut document_file)?;
    let document: ReportDocument = serde_json::from_reader(BufReader::new(document_file))?;
    let [row] = document.modules;
    let source_sha = sha256(&mut regular(&request.root, Path::new(&request.source))?)?.1;
    if !bound(
        &[
            FORMAT,
            &request.module,
            &request.source,
            &format!("sha256:{source_sha}"),
            &document_sha,
        ],
        &[
            &document.schema,
            &row.module,
            &row.source_path,
            &row.source_sha256,
            &inspected_sha,
        ],
    ) {
        return Err(
            "report does not identify the inspected document, current module and source".into(),
        );
    }
    let lake_trace: Value = read(&request.work, &trace)?;
    let mut sidecar = String::new();
    std::io::Read::read_to_string(&mut regular(&request.work, &hash)?, &mut sidecar)?;
    if !hex(&lake_hash, 16)
        || !bound(
            &[
                &format!("{lake_hash}.zip"),
                &lake_hash,
                &zip_sha,
                &trace_sha,
            ],
            &[
                lake_trace["outputs"]
                    .as_str()
                    .ok_or("missing report Lake output")?,
                &sidecar,
                &sha256(&mut regular(&request.work, &zip)?)?.1,
                &sha256(&mut regular(&request.work, &trace)?)?.1,
            ],
        )
    {
        return Err("report differs from its Lake output or sidecar".into());
    }
    send(output, json!({"paths": owned}))
}

#[cfg(not(verus_keep_ghost))]
fn main() -> ExitCode {
    let mut output = io::stdout().lock();
    match run(&mut io::stdin().lock(), &mut output) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            let unsupported = error.is::<Unsupported>();
            let _ = send(
                &mut output,
                json!({"error": error.to_string(), "unsupported": unsupported}),
            );
            ExitCode::from(if unsupported { 2 } else { 1 })
        }
    }
}

#[cfg(any(test, verus_keep_ghost))]
#[path = "../../tests/report_admission/mod.rs"]
mod tests;
