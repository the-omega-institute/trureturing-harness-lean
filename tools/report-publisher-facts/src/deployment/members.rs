//! Observe a Release from its layouts and the first manifest of each physical Report shard.
use crate::inspector_rows::equal_bytes;
use std::collections::BTreeMap;
#[cfg(verus_keep_ghost)]
use vstd::{laws_cmp::obeys_cmp, prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> (!draft && actual@ == tag@),
))]
fn release_matches(draft: bool, actual: &[u8], tag: &[u8]) -> bool {
    !draft && equal_bytes(actual, tag)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> (schema@ == "report-progress-v1".spec_bytes() && actual@ == source@),
))]
fn layout_matches(schema: &[u8], actual: &[u8], source: &[u8]) -> bool {
    equal_bytes(schema, "report-progress-v1".as_bytes()) && equal_bytes(actual, source)
}

// TarInfo.isfile() includes contiguous and GNU sparse files. The observer
// reads the first physical header, without following extended headers.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> (name@ == "shard-members.json".spec_bytes()
        && (kind == 0 || kind == 48 || kind == 55 || kind == 83)
        && 0 < size <= 16777216),
))]
fn manifest(name: &[u8], kind: u8, size: u64) -> bool {
    equal_bytes(name, "shard-members.json".as_bytes())
        && (kind == 0 || kind == 48 || kind == 55 || kind == 83)
        && size > 0
        && size <= 16_777_216
}

enum Lookup {
    Cached,
    Fetch,
    Pending,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == Lookup::Cached) <==> cached,
    (result == Lookup::Fetch) <==> (!cached && elapsed_ns < 75000000000),
    (result == Lookup::Pending) <==> (!cached && elapsed_ns >= 75000000000),
))]
fn lookup(cached: bool, elapsed_ns: u128) -> Lookup {
    if cached {
        Lookup::Cached
    } else if elapsed_ns < 75_000_000_000 {
        Lookup::Fetch
    } else {
        Lookup::Pending
    }
}

// A stale cache entry must not contribute even its still-known members.
#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    requires obeys_cmp::<K>(),
    ensures ok <==> (forall|j: int| 0 <= j < names.len() ==>
        keys@.dom().contains(#[trigger] names@[j])),
))]
fn known_members<K: Ord, V>(keys: &BTreeMap<K, V>, names: &[K]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            obeys_cmp::<K>(),
            i <= names.len(),
            forall|j: int| 0 <= j < i ==> keys@.dom().contains(#[trigger] names@[j]),
        decreases names.len() - i,
    ))]
    while i < names.len() {
        if !keys.contains_key(&names[i]) {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg(all(test, not(verus_keep_ghost)))]
pub(super) use runtime::observe;

#[cfg(not(verus_keep_ghost))]
pub(super) use runtime::{count_members, read_layout, release_assets};

#[cfg(not(verus_keep_ghost))]
mod runtime {
    use super::super::{Api, Result};
    use super::{
        equal_bytes, known_members, layout_matches, lookup, manifest, release_matches, Lookup,
    };
    use crate::{inputs, policy};
    use flate2::bufread::DeflateDecoder;
    use serde::de::IgnoredAny;
    use serde_json::Value;
    use sha2::{Digest, Sha256};
    use std::collections::{BTreeMap, BTreeSet};
    use std::env;
    use std::fmt::Write as _;
    use std::fs;
    use std::io::{self, Read, Write as _};
    use std::path::{Path, PathBuf};
    use std::time::Instant;

    pub(crate) fn release_assets(api: &mut dyn Api, tag: &str) -> Result<Vec<Value>> {
        let mut release = api.api(&format!("releases/tags/{tag}"), None, false)?;
        let invalid = "unexpected report release";
        if !release_matches(
            release["draft"].as_bool().ok_or(invalid)?,
            release["tag_name"].as_str().ok_or(invalid)?.as_bytes(),
            tag.as_bytes(),
        ) {
            return Err(invalid.into());
        }
        let assets = release
            .get_mut("assets")
            .and_then(Value::as_array_mut)
            .ok_or(invalid)?;
        Ok(std::mem::take(assets))
    }

    pub(crate) fn read_layout(
        api: &mut dyn Api,
        assets: &[Value],
        filename: &str,
        source: &str,
    ) -> Result<Option<Value>> {
        for asset in assets {
            if asset.get("name").ok_or("missing report asset name")? != filename
                || asset.get("state").ok_or("missing report asset state")? != "uploaded"
            {
                continue;
            }
            let id = match &asset["id"] {
                Value::Number(id) => id.to_string(),
                Value::String(id) if !id.is_empty() && id.bytes().all(|b| b.is_ascii_digit()) => {
                    id.clone()
                }
                _ => return Err("invalid report layout id".into()),
            };
            let raw = api.download(&format!("releases/assets/{id}"), true)?;
            let digest = format!("sha256:{:x}", Sha256::digest(&raw));
            let expected = asset["digest"]
                .as_str()
                .ok_or("report layout digest mismatch")?;
            if !equal_bytes(expected.as_bytes(), digest.as_bytes()) {
                return Err("report layout digest mismatch".into());
            }
            let layout: Value =
                if crate::publication_policy::is_report_owners_asset(filename.as_bytes()) {
                    crate::unique_json::owner_document(&raw)
                        .map_err(|_| "invalid report layout")?
                        .0
                } else {
                    serde_json::from_slice(&raw).map_err(|_| "invalid report layout")?
                };
            let invalid = "report layout identity mismatch";
            if !layout_matches(
                layout["schema"].as_str().ok_or(invalid)?.as_bytes(),
                layout["source"].as_str().ok_or(invalid)?.as_bytes(),
                source.as_bytes(),
            ) {
                return Err(invalid.into());
            }
            return Ok(Some(layout));
        }
        Ok(None)
    }

    fn report_members(
        api: &mut dyn Api,
        asset: &Value,
        mathlib: &str,
        keys: &BTreeMap<String, String>,
    ) -> Result<Vec<String>> {
        let url = asset["browser_download_url"]
            .as_str()
            .ok_or("missing report download URL")?;
        let prefix = api.prefix(url).map_err(|_| "report prefix unavailable")?;
        let mut prefix = io::BufReader::with_capacity(32 * 1024, prefix.take(8 * 1024 * 1024));
        let missing = "missing embedded report fingerprint";
        let mut header = [0; 75];
        prefix.read_exact(&mut header).map_err(|_| missing)?;
        if !header.starts_with(b"\x1f\x8b\x08\x08") || header[74] != 0 {
            return Err(missing.into());
        }

        // The range can end inside the next file, before tar padding or the gzip trailer.
        let mut archive = tar::Archive::new(DeflateDecoder::new(prefix));
        let invalid = "invalid report membership manifest";
        let incomplete = "incomplete report membership manifest";
        let mut entry = archive
            .entries()
            .map_err(|_| invalid)?
            .raw(true)
            .next()
            .ok_or(incomplete)?
            .map_err(|_| invalid)?;
        if !manifest(
            &entry.path_bytes(),
            entry.header().entry_type().as_byte(),
            entry.size(),
        ) {
            return Err(invalid.into());
        }
        let size = entry.size() as usize;
        let mut body = String::with_capacity(size);
        if entry.read_to_string(&mut body).map_err(|_| incomplete)? != size {
            return Err(incomplete.into());
        }
        let rows: BTreeMap<String, IgnoredAny> =
            serde_json::from_str(&body).map_err(|_| invalid)?;
        let mismatch = "report members differ from the source input keys";
        if rows.is_empty() {
            return Err(mismatch.into());
        }
        // Bind all names in lexical order, including siblings outside the current plan.
        let mut members = Vec::with_capacity(rows.len());
        for name in rows.into_keys() {
            let key = keys
                .get(&name)
                .ok_or("unknown module in report observation")?;
            members.push((name, key.clone()));
        }
        let fingerprint = inputs::member_digest(mathlib, &members).map_err(|_| mismatch)?;
        if !policy::report_header(&header, fingerprint.as_bytes()) {
            return Err(mismatch.into());
        }
        Ok(members.into_iter().map(|(name, _)| name).collect())
    }

    // Match json.dumps(names), including separators and lowercase UTF-16 escapes.
    fn cache_json(names: &[String]) -> Result<String> {
        let mut text = String::from("[");
        for (index, name) in names.iter().enumerate() {
            if index != 0 {
                text.push_str(", ");
            }
            for unit in serde_json::to_string(name)?.encode_utf16() {
                if unit >= 127 {
                    write!(text, "\\u{unit:04x}")?;
                } else {
                    text.push(unit as u8 as char);
                }
            }
        }
        text.push(']');
        Ok(text)
    }

    fn observe_asset(
        api: &mut dyn Api,
        row: &Value,
        mathlib: &str,
        keys: &BTreeMap<String, String>,
        cache: Option<&Path>,
        start: Instant,
    ) -> Result<Option<(Vec<String>, bool)>> {
        let entry = if let Some(directory) = cache {
            let digest = row["digest"]
                .as_str()
                .and_then(|s| s.strip_prefix("sha256:"))
                .filter(|s| policy::report_digest(s.as_bytes()))
                .ok_or("invalid report asset digest")?;
            Some(directory.join(digest))
        } else {
            None
        };
        match lookup(
            entry.as_deref().is_some_and(Path::is_file),
            start.elapsed().as_nanos(),
        ) {
            Lookup::Cached => {
                let raw = fs::read(entry.ok_or("missing report cache entry")?)?;
                let names: Vec<String> =
                    serde_json::from_slice(&raw).map_err(|_| "invalid report membership cache")?;
                if !known_members(keys, &names) {
                    return Err("unknown module in report observation".into());
                }
                Ok(Some((names, false)))
            }
            Lookup::Fetch => {
                let names = report_members(api, row, mathlib, keys)?;
                if let Some(path) = &entry {
                    fs::write(path, cache_json(&names)?)?;
                }
                Ok(Some((names, entry.is_some())))
            }
            Lookup::Pending => Ok(None),
        }
    }

    pub(crate) fn count_members(
        api: &mut dyn Api,
        source: &str,
        mathlib: &str,
        keys: &BTreeMap<String, String>,
        seen: &mut BTreeSet<String>,
        assets: &[Value],
    ) -> Result<bool> {
        let cache = env::var_os("REPORT_OBSERVER_CACHE")
            .filter(|v| !v.is_empty())
            .map(|root| PathBuf::from(root).join(source));
        if let Some(directory) = &cache {
            fs::create_dir_all(directory)?;
        }
        let (pending, updated) = observe(api, mathlib, keys, seen, assets, cache.as_deref())?;
        if updated {
            super::super::mark_updated()?;
        }
        Ok(pending)
    }

    pub(crate) fn observe(
        api: &mut dyn Api,
        mathlib: &str,
        keys: &BTreeMap<String, String>,
        seen: &mut BTreeSet<String>,
        assets: &[Value],
        cache: Option<&Path>,
    ) -> Result<(bool, bool)> {
        let start = Instant::now();
        let mut ordered = Vec::with_capacity(assets.len());
        for row in assets {
            let created = row["created_at"]
                .as_str()
                .ok_or("missing report asset timestamp")?;
            ordered.push((created, row));
        }
        ordered.sort_by_key(|&(created, _)| created);
        let mut pending = false;
        let mut updated = false;
        for (_, row) in ordered {
            match observe_asset(api, row, mathlib, keys, cache, start) {
                Ok(Some((names, saved))) => {
                    seen.extend(names);
                    updated |= saved;
                }
                Ok(None) => pending = true,
                Err(error) => {
                    pending = true;
                    if let Some(name) = row["name"].as_str() {
                        let _ = writeln!(
                            io::stderr().lock(),
                            "Report membership unavailable for {name}: {error}"
                        );
                    }
                }
            }
        }
        Ok((pending, updated))
    }
}
