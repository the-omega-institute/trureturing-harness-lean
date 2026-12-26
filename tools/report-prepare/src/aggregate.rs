//! Assemble checked module archives in a private work area. Publication is a
//! separate consumer and must independently verify the completed bundle.
#![cfg(not(verus_keep_ghost))]

use crate::receipt::{Result, Snapshot};
use crate::{discovery, lake, materials::Spool, policy, scope, writer};
use serde_json::{json, Value};
use std::collections::BTreeSet;
use std::fs::File;
use std::io::{self, Read, Seek, Write};
use std::os::unix::fs::{FileExt, MetadataExt};
use std::path::Path;
use std::process::Command;
use zip::{write::SimpleFileOptions, CompressionMethod, ZipArchive, ZipWriter};

pub(super) const RAW: &str = "raw-lean-report.json";
pub(super) const ORIGIN: &str = "raw-lean-report.json.provenance.json";
pub(super) const MATERIALS: &str = "raw-lean-report.json.materials.zip";
pub(super) const BUNDLE: [&str; 5] = [
    RAW,
    "raw-lean-report.json.sha256",
    "raw-lean-report.json.input.attestation",
    ORIGIN,
    MATERIALS,
];

pub(super) fn local_name(file: &File, offset: u64, name: &str) -> Result<bool> {
    let mut header = [0; 30];
    file.read_exact_at(&mut header, offset)?;
    let len = u16::from_le_bytes([header[26], header[27]]) as usize;
    let mut local = vec![0; len];
    file.read_exact_at(
        &mut local,
        offset.checked_add(30).ok_or("bad local offset")?,
    )?;
    Ok(local == name.as_bytes())
}

pub(super) fn member(
    file: &File,
    archive: &mut ZipArchive<&File>,
    name: &str,
    expected: usize,
    mut output: impl Write,
) -> Result<()> {
    let count = archive.len();
    let duplicates = archive.has_duplicate_names();
    let mut entry = archive.by_name(name)?;
    let kind = (entry.external_attributes() >> 16) & 0o170000;
    if !policy::archive_member(
        count,
        expected,
        duplicates,
        !entry.is_dir() && matches!(kind, 0 | 0o100000),
        entry.encrypted(),
        local_name(file, entry.header_start(), name)?,
    ) {
        return Err("invalid native artifact members".into());
    }
    if io::copy(&mut entry, &mut output)? != entry.size() {
        return Err("incomplete module entry".into());
    }
    Ok(())
}

fn digest(value: &Value) -> bool {
    value
        .as_str()
        .is_some_and(|s| policy::lower_hex(s.as_bytes(), 64))
}

// A producer origin describes the build that created the cached row. As in
// the Inspector, its report digest is independently checked at publication.
pub(super) fn origin(row: &Value, name: &str) -> Result<()> {
    if row.as_object().is_none_or(|o| o.len() != 5)
        || row["module"] != name
        || ![
            "report_sha256",
            "producer_sources_sha256",
            "inspector_executable_sha256",
        ]
        .iter()
        .all(|k| digest(&row[*k]))
    {
        return Err("invalid module production origin".into());
    }
    validate_projection(&row["input_projection"], name)
}

pub(super) fn validate_projection(projection: &Value, name: &str) -> Result<()> {
    if projection.as_object().is_none_or(|o| o.len() != 3)
        || projection["schema"] != "stratalint-judge-input-projection-v1"
        || projection["module"] != name
    {
        return Err("invalid module production origin".into());
    }
    let mut seen = BTreeSet::new();
    for input in projection["inputs"]
        .as_array()
        .ok_or("invalid input projection")?
    {
        if input.as_object().is_none_or(|o| o.len() != 3)
            || input["owner"] != name
            || !matches!(
                input["type"]
                    .as_str()
                    .and_then(|s| s.strip_prefix("LeanInformationAudit.Contract.")),
                Some("Registration" | "TemplateEnrollment" | "RootCatalog" | "Seal")
            )
            || !input["name"]
                .as_str()
                .is_some_and(|s| !s.is_empty() && seen.insert(s))
        {
            return Err("invalid judge input projection entry".into());
        }
    }
    Ok(())
}

fn needs_original_number(value: &Value) -> bool {
    match value {
        Value::Array(items) => items.iter().any(needs_original_number),
        Value::Object(fields) => fields.values().any(needs_original_number),
        _ => value.is_f64(),
    }
}

fn module(
    path: &Path,
    name: &str,
    dir: &Path,
    rows: &mut File,
    spool: &mut Spool,
) -> Result<(Value, usize)> {
    let file = writer::read_scope(path)?;
    let mut zip = ZipArchive::new(&file)?;
    let mut raw = Vec::new();
    let mut provenance = Vec::new();
    member(&file, &mut zip, RAW, 3, &mut raw)?;
    member(&file, &mut zip, ORIGIN, 3, &mut provenance)?;
    let provenance = lake::parse(&provenance)?;
    origin(&provenance, name)?;
    let report = lake::parse(&raw)?;
    let row = &report["modules"][0];
    let required = [
        "module",
        "source_path",
        "source_sha256",
        "imports",
        "declarations",
    ];
    let optional = [
        "information_registration_errors",
        "information_templates",
        "utility_refutation",
    ];
    if report.as_object().is_none_or(|o| o.len() != 2)
        || report["schema"] != "stratalint-raw-lean-report-v4"
        || report["modules"].as_array().is_none_or(|a| a.len() != 1)
        || row["module"] != name
        || row.as_object().is_none_or(|o| {
            !required.iter().all(|k| o.contains_key(*k))
                || o.keys()
                    .any(|k| !required.contains(&k.as_str()) && !optional.contains(&k.as_str()))
        })
    {
        return Err("native aggregate membership mismatch".into());
    }
    let count = row["declarations"]
        .as_array()
        .ok_or("invalid module declarations")?
        .len();
    // The Inspector compactor has already canonicalized the row. Keep that
    // spelling for opaque template numbers outside serde_json's integer range.
    let original = raw
        .strip_prefix(b"{\"modules\": [")
        .and_then(|s| s.strip_suffix(b"], \"schema\": \"stratalint-raw-lean-report-v4\"}\n"))
        .filter(|s| {
            s.starts_with(b"{") && s.ends_with(b"}") && !s.contains(&b'\n') && !s.contains(&b'\r')
        });
    if needs_original_number(&row["information_templates"]) {
        let bytes =
            original.ok_or("cannot preserve template numbers without a canonical module row")?;
        rows.write_all(bytes)?;
        rows.write_all(b"\n")?;
    } else {
        discovery::line(rows, row)?;
    }
    drop(raw);
    drop(report);
    let mut nested = tempfile::tempfile_in(dir)?;
    member(&file, &mut zip, MATERIALS, 3, &mut nested)?;
    spool.add(nested)?;
    Ok((provenance, count))
}

pub(super) fn identities(capture: &Value) -> Result<Vec<Value>> {
    if capture["schema"] != "stratalint-scoped-lean-report-v2"
        || capture["report_format"] != "stratalint-raw-lean-report-v4"
        || !capture["execution"].is_object()
        || !capture["utilities"].is_array()
    {
        return Err("invalid captured inputs".into());
    }
    let mut ids = Vec::new();
    let mut previous = "";
    for row in capture["scope"]["modules"]
        .as_array()
        .ok_or("missing captured scope")?
    {
        let name = row["module"].as_str().ok_or("invalid module")?;
        let source = row["source_path"].as_str().ok_or("missing module path")?;
        let hash = capture["files"][source]
            .as_str()
            .ok_or("missing module digest")?;
        let imports: Vec<String> = serde_json::from_value(row["imports"].clone())?;
        if !scope::module_name(name)
            || name <= previous
            || !policy::lower_hex(hash.as_bytes(), 64)
            || !scope::ordered(&imports)
        {
            return Err("invalid captured module order or digest".into());
        }
        ids.push(json!({
            "module": name, "source_path": source, "source_sha256": format!("sha256:{hash}"),
            "imports": imports
        }));
        previous = name;
    }
    if ids.is_empty() {
        return Err("empty captured scope".into());
    }
    Ok(ids)
}

fn pack(dir: &Path, file: &mut File) -> Result<()> {
    let mut zip = ZipWriter::new(file);
    for name in BUNDLE {
        let mut src = writer::read_scope(&dir.join(name))?;
        let len = src.metadata()?.len();
        let options = SimpleFileOptions::default()
            .compression_method(CompressionMethod::Stored)
            .last_modified_time(zip::DateTime::default())
            .unix_permissions(0o644)
            .large_file(len >= i32::MAX as u64);
        zip.start_file(name, options)?;
        if io::copy(&mut src, &mut zip)? != len {
            return Err("incomplete report file".into());
        }
    }
    zip.finish()?.flush()?;
    Ok(())
}

pub(super) fn activity_path() -> Option<std::path::PathBuf> {
    std::env::var_os("STRATALINT_INSPECTOR_ACTIVITY")
        .filter(|s| !s.is_empty())
        .map(Into::into)
}

pub(super) fn run(work: &Path, output: &Path) -> Result<i32> {
    assemble(work, output, activity_path().as_deref()).map(|_| 0)
}

pub(super) fn assemble(work: &Path, output: &Path, activity: Option<&Path>) -> Result<usize> {
    if !work.is_absolute()
        || work.canonicalize()? != work
        || !output.is_absolute()
        || output.try_exists()?
        || output.is_symlink()
    {
        return Err("expected physical work directory and a new private archive path".into());
    }
    let host = std::env::current_dir()?.canonicalize()?;
    let selector = discovery::selector()?;
    let input = work.join("captured-inputs.json");
    let mut snapshot = Snapshot::default();
    snapshot.track(&selector)?;
    snapshot.track(&input)?;
    let mut data = Vec::new();
    writer::read_scope(&input)?.read_to_end(&mut data)?;
    let capture = lake::parse(&data)?;
    drop(data);
    let ids = identities(&capture)?;
    let parent = output.parent().ok_or("missing aggregate parent")?;
    let temporary = tempfile::Builder::new()
        .prefix(".aggregate-")
        .tempdir_in(parent)?;
    let dir = temporary.path().canonicalize()?;
    let request = dir.join("request.json");
    let report = dir.join(RAW);
    discovery::save(&request, &json!(ids))?;

    // A file bounds memory and leaves no live reader to reap on a bad
    // later module. Children start only after all input records exist.
    let mut rows = tempfile::tempfile_in(&dir)?;
    let mut spool = Spool::new(&dir)?;
    let mut origins = serde_json::Map::new();
    let mut declarations = 0usize;
    for identity in &ids {
        let name = identity["module"].as_str().ok_or("invalid identity")?;
        let path = host
            .join(".lake/build/lean-inspector/modules")
            .join(format!("{name}.zip"));
        snapshot.track(&path)?;
        let (source, count) = module(&path, name, &dir, &mut rows, &mut spool)?;
        origins.insert(name.to_owned(), source);
        declarations = declarations
            .checked_add(count)
            .ok_or("declaration count overflow")?;
    }
    rows.rewind()?;
    let assembler = Command::new(&selector)
        .env_remove("STRATALINT_LEAN_PRODUCER_DLL")
        .arg(request)
        .arg(&report)
        .stdin(rows)
        .status()?;
    if !assembler.success() {
        return Err("incomplete or mismatched scoped report membership".into());
    }
    spool.finish(File::create_new(dir.join(MATERIALS))?)?;
    let mut transport = tempfile::tempfile_in(&dir)?;
    serde_json::to_writer(
        &mut transport,
        &json!({"inputs":capture,"module_origins":origins}),
    )?;
    transport.write_all(b"\n")?;
    transport.rewind()?;
    let result = Command::new(&selector)
        .env_remove("STRATALINT_LEAN_PRODUCER_DLL")
        .args(["--write-scoped-sidecars", "--"])
        .arg(&report)
        .stdin(transport)
        .output()?;
    if !policy::assembled_bundle(
        ids.len(),
        origins.len(),
        result.stdout == b"written\n",
        assembler.success(),
        result.status.success(),
        snapshot.unchanged().is_ok(),
    ) {
        io::stderr().write_all(&result.stderr)?;
        return Err("scoped sidecar generation or stable input check failed".into());
    }
    let mut zip = tempfile::NamedTempFile::new_in(parent)?;
    pack(&dir, zip.as_file_mut())?;
    snapshot.unchanged()?;
    let bundle = zip.persist_noclobber(output)?.metadata()?;
    if let Some(path) = activity {
        use rustix::fs::{open, Mode, OFlags};
        let mut log = File::from(open(
            path,
            OFlags::WRONLY | OFlags::APPEND | OFlags::CREATE | OFlags::CLOEXEC | OFlags::NONBLOCK,
            Mode::from_raw_mode(0o666),
        )?);
        let target = log.metadata()?;
        if !target.is_file()
            || snapshot.includes(&target)
            || (target.dev(), target.ino()) == (bundle.dev(), bundle.ino())
        {
            return Err("expected a separate regular activity log".into());
        }
        log.write_all(b"{\"kind\": \"aggregate\", \"count\": 1}\n")?;
    }
    writeln!(
        io::stdout(),
        "LEAN_INSPECTOR_AGGREGATE modules={} declarations={declarations}",
        ids.len()
    )?;
    Ok(ids.len())
}
