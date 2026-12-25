//! Restore Omega records published by authorized producers from prior runs.
use crate::{audit_io::AuditIo, policy, upload, Result};
use serde::{de::DeserializeOwned, Deserialize};
use serde_json::{json, Value};
use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Output, Stdio},
};

const MIB: u64 = 1024 * 1024;
const RECORD_BYTES: u64 = 32 * MIB;
const RESTORE_BYTES: u64 = 128 * MIB;
const RECORDS: usize = 2048;

fn decode<T: DeserializeOwned>(program: &str, out: Output) -> Result<T> {
    if !out.status.success() {
        return Err(format!("{program} exited {}", out.status).into());
    }
    Ok(serde_json::from_slice(&out.stdout)?)
}

fn component<T: DeserializeOwned>(
    io: &mut impl AuditIo,
    program: &str,
    args: &[&std::ffi::OsStr],
    request: &Value,
) -> Result<T> {
    decode(
        program,
        io.invoke(Command::new(program).args(args), request)?,
    )
}

fn acquire(io: &mut impl AuditIo, root: &Path, mut request: Value) -> Result<Acquired> {
    let args = &[
        "protected-artifacts".as_ref(),
        "--stage-parent".as_ref(),
        root.as_os_str(),
    ];
    let output = io.invoke(
        Command::new("chrono-ci").args(args).stderr(Stdio::piped()),
        &request,
    )?;
    if policy::legacy_audit_window(
        output.status.code(),
        output
            .stderr
            .starts_with(b"E_CI: unknown field `provenance_workers`, expected "),
    ) {
        request
            .as_object_mut()
            .ok_or("invalid artifact request")?
            .remove("provenance_workers");
        request["max_candidates"] = json!(12);
        return component(io, "chrono-ci", args, &request);
    }
    io.forward_error(&output.stderr)?;
    decode("chrono-ci", output)
}

#[derive(Deserialize)]
struct Source {
    id: u64,
    name: String,
    producer: Value,
}
#[derive(Deserialize)]
struct Acquired {
    path: PathBuf,
    archives: Vec<Source>,
    transferred: u64,
}
#[derive(Deserialize)]
struct Unpacked {
    path: PathBuf,
    names: Vec<String>,
}
#[derive(Deserialize)]
struct Name {
    name: String,
    kept: bool,
}
#[derive(Deserialize)]
struct Combined {
    path: PathBuf,
    records: usize,
    conflicts: usize,
    first_seen: Vec<Name>,
    rejected: Vec<Value>,
}

fn child_path(path: &Path, parent: &Path, prefix: &str) -> Result<()> {
    if path.parent() != Some(parent)
        || !path
            .file_name()
            .is_some_and(|n| n.as_encoded_bytes().starts_with(prefix.as_bytes()))
    {
        return Err("unexpected staged directory from component".into());
    }
    Ok(())
}

fn batch(
    io: &mut impl AuditIo,
    root: &Path,
    owner: &Acquired,
    entry: &Source,
) -> Result<Vec<upload::Record>> {
    if Path::new(&entry.name).file_name().and_then(|n| n.to_str()) != Some(entry.name.as_str()) {
        return Err("invalid archive file name".into());
    }
    let file = owner.path.join(&entry.name);
    let unzip: Unpacked = component(
        io,
        "chrono-cache",
        &[
            "unpack-zip-records".as_ref(),
            "--archive".as_ref(),
            file.as_os_str(),
            "--stage-parent".as_ref(),
            root.as_os_str(),
        ],
        &json!({"max_archive_bytes":64*MIB,"max_records":RECORDS+1,"max_record_bytes":RECORD_BYTES,"max_bytes":RESTORE_BYTES+1024}),
    )?;
    child_path(&unzip.path, root, "records-")?;
    let manifest = unzip.path.join("producer.json");
    let size = fs::metadata(&manifest)?.len();
    if !policy::audit_producer_manifest(size) {
        return Err("invalid Omega audit producer manifest length".into());
    }
    let observed: Value = serde_json::from_slice(&fs::read(manifest)?)?;
    if observed != entry.producer {
        return Err("Omega audit producer differs from the protected workflow".into());
    }
    let prefix = unzip.path.strip_prefix(root)?;
    let mut records = Vec::new();
    for name in unzip.names {
        if name == "producer.json" {
            continue;
        }
        if Path::new(&name).file_name().and_then(|n| n.to_str()) != Some(name.as_str()) {
            return Err("invalid unpacked record name".into());
        }
        records.push(upload::record(prefix.join(name))?);
    }
    Ok(records)
}

pub(super) fn restore(io: &mut impl AuditIo) -> Result<()> {
    let directory = PathBuf::from(
        io.var_os("OMEGA_AUDIT_CACHE")
            .ok_or("missing OMEGA_AUDIT_CACHE")?,
    );
    let base = io
        .var("GITHUB_BASE_REF")
        .ok()
        .filter(|s| !s.is_empty())
        .map_or_else(|| io.var("GITHUB_REF_NAME"), Ok)?;
    let mut branches = vec!["dev".to_owned()];
    if base.starts_with("integration-") {
        branches.push(base);
    }
    let request = json!({"repository":io.var("GITHUB_REPOSITORY")?,
       "repository_id":io.var("GITHUB_REPOSITORY_ID")?.parse::<u64>()?,
       "artifact":"omega-audit-results-v1","branches":branches,"workflow":".github/workflows/ci-current.yml",
       "job":"omega-consumer","step":"Upload fresh Omega audit records","max_candidates":100,"provenance_workers":4,"timeout_ms":90000,
       "request_timeout_ms":15000,"metadata_bytes":2*MIB,"archive_bytes":64*MIB,"total_bytes":RESTORE_BYTES});
    let temp = tempfile::tempdir_in(&directory)?;
    let root = temp.path();
    let acquired = acquire(io, root, request)?;
    child_path(&acquired.path, root, "artifacts-")?;
    let mut batches = Vec::new();
    let mut ids = Vec::new();
    for archive in &acquired.archives {
        match batch(io, root, &acquired, archive) {
            Ok(records) => {
                batches.push(records);
                ids.push(archive.id);
            }
            Err(e) => io.report(format_args!("Skipped Omega artifact {}: {e}", archive.id)),
        }
    }
    let combined: Combined = component(
        io,
        "chrono-cache",
        &[
            "combine-record-batches".as_ref(),
            "--host-root".as_ref(),
            root.as_os_str(),
            "--stage-parent".as_ref(),
            root.as_os_str(),
        ],
        &json!({"batches":batches,"max_records":RECORDS,"max_record_bytes":RECORD_BYTES,"max_bytes":RESTORE_BYTES}),
    )?;
    child_path(&combined.path, root, "records-")?;
    for rejected in combined.rejected {
        let id = rejected["batch"]
            .as_u64()
            .and_then(|i| usize::try_from(i).ok())
            .and_then(|i| ids.get(i))
            .ok_or("invalid rejected batch index")?;
        io.report(format_args!(
            "Skipped Omega artifact {id}: {}",
            rejected["error"]
        ));
    }
    let overlays = temp.path().join("overlays");
    fs::create_dir(&overlays)?;
    for (index, entry) in combined
        .first_seen
        .iter()
        .filter(|row| row.name.starts_with("compiler-"))
        .enumerate()
    {
        if entry.kept {
            upload::record(PathBuf::from(&entry.name))?;
            fs::rename(
                combined.path.join(&entry.name),
                overlays.join(format!("{index:06}-{}", entry.name)),
            )?;
        }
    }
    let destination = directory.join("overlay-indexes");
    fs::create_dir(&destination)?;
    let publish = || -> Result<()> {
        fs::rename(&overlays, &destination)?;
        fs::rename(&combined.path, directory.join("restored"))?;
        Ok(())
    };
    if let Err(e) = publish() {
        fs::remove_dir_all(&destination)?;
        return Err(e);
    }
    io.report(format_args!(
        "Omega audit restore: {} records, {} conflicting keys, {} bytes",
        combined.records, combined.conflicts, acquired.transferred
    ));
    Ok(())
}
