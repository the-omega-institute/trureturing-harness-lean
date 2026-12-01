use crate::{policy, Result};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::io;

fn text<'a>(record: &'a Value, key: &str) -> Result<&'a str> {
    record[key]
        .as_str()
        .ok_or_else(|| format!("invalid publication field {key}").into())
}

pub(super) enum Evidence {
    Published,
    Unpublished,
    CheckMarker,
}

// The legacy catalog indexes assets by name, keeping the last row of each name.
pub(super) fn evidence(version: &str, release: &Value) -> Result<Evidence> {
    let source = version.strip_prefix("lean-modules-").unwrap_or_default();
    if !policy::compiler_cache_version(b"lean-modules-", source.as_bytes()) {
        return Err("invalid compiler publication tag".into());
    }
    if release.is_null() {
        return Ok(Evidence::Unpublished);
    }
    if text(release, "tag_name")? != version {
        return Err("unexpected module release tag".into());
    }
    let draft = release["draft"]
        .as_bool()
        .ok_or("invalid release draft flag")?;
    if draft || release["prerelease"] == true {
        return Ok(Evidence::Unpublished);
    }
    release.get("id").ok_or("missing release id")?;
    let mut index = None;
    let mut promotion = None;
    for asset in release["assets"]
        .as_array()
        .ok_or("missing release assets")?
    {
        match text(asset, "name")? {
            "index.json" => index = Some(asset),
            "published.json" => promotion = Some(asset),
            _ => (),
        }
    }
    let Some(index) = index else {
        return Ok(Evidence::Unpublished);
    };
    if text(index, "state")? != "uploaded" {
        return Ok(Evidence::Unpublished);
    }
    let digest = text(index, "digest")?;
    let hex = digest.strip_prefix("sha256:").unwrap_or(digest);
    if !policy::compiler_index_metadata(index["size"].as_u64().unwrap_or(0), hex.as_bytes()) {
        return Err("invalid module index metadata".into());
    }
    let verified = index["label"] == "verified-compiler-index";
    // A verified compiler index wins even if the optional promotion is malformed.
    let uploaded = match promotion {
        Some(row) if !verified && text(row, "state")? == "uploaded" => Some(row),
        _ => None,
    };
    let expected = serde_json::to_vec(&json!({"index_digest": digest, "version": version}))?;
    let expected = format!("sha256:{:x}", Sha256::digest(expected));
    let observed = uploaded
        .and_then(|row| row["digest"].as_str())
        .unwrap_or("");
    match policy::compiler_evidence(
        verified,
        uploaded.is_some(),
        expected.as_bytes(),
        observed.as_bytes(),
    ) {
        policy::CompilerEvidence::Published => Ok(Evidence::Published),
        policy::CompilerEvidence::CheckMarker => Ok(Evidence::CheckMarker),
        policy::CompilerEvidence::InvalidPromotion => {
            Err("module promotion differs from release index".into())
        }
    }
}

pub(super) fn run(version: &str) -> Result<()> {
    let release = serde_json::from_reader(io::stdin().lock())?;
    let label = match evidence(version, &release)? {
        Evidence::Published => "published",
        Evidence::Unpublished => "unpublished",
        Evidence::CheckMarker => "check-marker",
    };
    println!("{label}");
    Ok(())
}
