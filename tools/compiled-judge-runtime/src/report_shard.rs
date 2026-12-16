use crate::{inputs, policy};
use flate2::read::GzDecoder;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::fs::{self, File, OpenOptions, Permissions};
use std::io::{self, Read, Seek, Write};
use std::os::unix::fs::{OpenOptionsExt, PermissionsExt};
use std::path::PathBuf;

type Result<T> = std::result::Result<T, Box<dyn Error>>;
type Names = BTreeSet<String>;
type Request = (PathBuf, u64, String, String, Names, Names, PathBuf);

// Decode exactly the bytes that were hashed, even if the download is replaced.
fn snapshot(path: &PathBuf, length: u64, digest: &str, fingerprint: &str) -> Result<File> {
    let mut source = OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
        .open(path)?;
    let stat = source.metadata()?;
    if !stat.is_file()
        || length < 75
        || stat.len() != length
        || !policy::report_digest(digest.as_bytes())
    {
        return Err("invalid report address".into());
    }
    let mut data = tempfile::tempfile()?;
    let mut header = [0; 75];
    source.read_exact(&mut header)?;
    if !policy::report_header(&header, fingerprint.as_bytes()) {
        return Err("wrong report fingerprint".into());
    }
    let mut hash = Sha256::new();
    hash.update(header);
    data.write_all(&header)?;
    let mut buf = [0; 65536];
    let mut remaining = length - 75;
    while remaining > 0 {
        let chunk = remaining.min(buf.len() as u64) as usize;
        source.read_exact(&mut buf[..chunk])?;
        hash.update(&buf[..chunk]);
        data.write_all(&buf[..chunk])?;
        remaining -= chunk as u64;
    }
    if source.read(&mut buf)? != 0 || format!("{:x}", hash.finalize()) != digest {
        return Err("wrong report length or digest".into());
    }
    data.rewind()?;
    Ok(data)
}

fn paths(name: &str, row: &Value) -> Result<Names> {
    if !inputs::report_name(name)
        || row.get("report") != Some(&json!(true))
        || !row["build"].is_string()
        || row.get("plugin_input").is_some_and(|v| v != false)
        || row.get("extra_builds").is_some_and(|v| v != &json!([]))
    {
        return Err("invalid report member".into());
    }
    let mut paths: Names = [".zip", ".zip.hash", ".zip.trace"]
        .iter()
        .map(|s| format!("lean-inspector/modules/{name}{s}"))
        .collect();
    if let Some(facts) = row.get("report_facts") {
        if facts != true {
            return Err("invalid report facts".into());
        }
        paths.insert(format!("lean-inspector/report-facts/{name}.json.gz"));
    }
    let listed: Vec<String> = serde_json::from_value(row["paths"].clone())?;
    if listed.len() != paths.len() || listed.into_iter().collect::<Names>() != paths {
        return Err("report paths differ from manifest".into());
    }
    Ok(paths)
}

pub fn verify(request: Value) -> Result<Value> {
    let (path, length, digest, key, indexed, wanted, stage): Request =
        serde_json::from_value(request)?;
    if wanted.is_empty() || !wanted.is_subset(&indexed) {
        return Err("invalid requested reports".into());
    }
    let data = snapshot(&path, length, &digest, &key)?;
    let mut archive = tar::Archive::new(GzDecoder::new(data));
    let mut entries = archive.entries()?;
    let header = entries.next().ok_or("missing report manifest")??;
    if header.path_bytes().as_ref() != b"shard-members.json"
        || !policy::report_manifest(header.header().entry_type().is_file(), header.size())
    {
        return Err("invalid report manifest".into());
    }
    let manifest: BTreeMap<String, Value> = serde_json::from_reader(io::BufReader::new(header))?;
    if !manifest.keys().eq(indexed.iter()) {
        return Err("manifest differs from index".into());
    }
    let mut all = BTreeMap::new();
    let mut selected = BTreeMap::new();
    let mut proofs = BTreeMap::new();
    for (name, row) in manifest {
        let keep = wanted.contains(&name);
        let files = paths(&name, &row)?;
        for file in &files {
            if all.insert(file.clone(), keep).is_some() {
                return Err("duplicate report file".into());
            }
        }
        if keep {
            if let Some(classification) = row.get("classification") {
                proofs.insert(name.clone(), classification.clone());
            }
            selected.insert(name, files);
        }
    }
    // This fresh directory belongs to the caller's private staging area.
    // Member paths are matched against generated paths before any write.
    fs::create_dir(&stage)?;
    for entry in entries {
        let mut entry = entry?;
        let relative = String::from_utf8(entry.path_bytes().into_owned())?;
        let keep = all.remove(&relative).ok_or("unlisted report member")?;
        if !entry.header().entry_type().is_file() {
            return Err("invalid report member type".into());
        }
        if keep {
            let target = stage.join(relative);
            fs::create_dir_all(target.parent().unwrap())?;
            let mut file = File::create_new(target)?;
            if io::copy(&mut entry, &mut file)? != entry.size() {
                return Err("truncated report member".into());
            }
            file.set_permissions(Permissions::from_mode(entry.header().mode()? & 0o777))?;
        }
    }
    if !all.is_empty() {
        return Err("missing report files".into());
    }
    io::copy(&mut archive.into_inner(), &mut io::sink())?;
    Ok(json!({"members":selected,"proofs":proofs}))
}
