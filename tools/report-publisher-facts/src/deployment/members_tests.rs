#![cfg(not(verus_keep_ghost))]
use super::members::{observe, read_layout, release_assets};
use super::{Api, Result};
use flate2::{Compression, GzBuilder};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs;
use std::io::{self, Cursor, Read, Write};

const MATHLIB: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
const MANIFEST: &str = "shard-members.json";
const CHILD: &str = "https://example.invalid/v4-D5.A.Child.tar.gz-report";
const GROUP: &str = "https://example.invalid/v4-D5.B.tar.gz-report";
const CHILD_JSON: &[u8] = br#"{"D5.A.Child":{}}"#;
const CHILD_PAIRS: &str =
    r#"[["D5.A.Child","2222222222222222222222222222222222222222222222222222222222222222"]]"#;

#[derive(Default)]
struct Fixture {
    release: Option<Value>,
    layout: Option<Vec<u8>>,
    ranges: VecDeque<(&'static str, Option<Box<dyn Read>>)>,
}

impl Api for Fixture {
    fn api(&mut self, path: &str, body: Option<Value>, pages: bool) -> Result<Value> {
        assert_eq!(path, "releases/tags/lean-modules-source-report");
        assert!(body.is_none() && !pages);
        Ok(self.release.take().expect("unexpected release request"))
    }

    fn download(&mut self, path: &str, release_asset: bool) -> Result<Vec<u8>> {
        assert_eq!(path, "releases/assets/7");
        assert!(release_asset);
        Ok(self.layout.take().expect("unexpected layout download"))
    }

    fn prefix(&mut self, url: &str) -> Result<Box<dyn Read>> {
        let (expected, reply) = self.ranges.pop_front().expect("unexpected range request");
        assert_eq!(url, expected);
        reply.ok_or_else(|| "unavailable prefix".into())
    }

    fn sleep(&mut self, _: u64) {
        panic!("unexpected sleep");
    }

    fn quota(&mut self) -> Result<Value> {
        panic!("unexpected quota request");
    }
}

// Expose a flushed prefix in short reads. A request for the next tar member
// or the gzip trailer fails the test even if the observer catches I/O errors.
struct FirstMember(Cursor<Vec<u8>>);

impl Read for FirstMember {
    fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
        let limit = buf.len().min(7);
        let n = self.0.read(&mut buf[..limit])?;
        assert!(limit == 0 || n != 0, "read beyond the first tar member");
        Ok(n)
    }
}

struct Shard {
    bytes: Vec<u8>,
    end: usize,
}

impl Shard {
    fn stream(&self) -> Box<dyn Read> {
        Box::new(FirstMember(Cursor::new(self.bytes[..self.end].to_vec())))
    }

    fn asset(&self, url: &str, created: &str) -> Value {
        json!({
            "name":url.rsplit('/').next(), "created_at":created, "browser_download_url":url,
            "state":"uploaded", "size":self.bytes.len(),
            "digest":format!("sha256:{:x}", Sha256::digest(&self.bytes)),
        })
    }
}

fn shard(path: &str, body: &[u8], pairs: &str) -> Result<Shard> {
    encode(path, tar::EntryType::Regular, body, pairs)
}

// The input pairs are literal, sorted Python JSON, independent of the
// publisher's key checks, member ordering and string encoder.
fn encode(path: &str, kind: tar::EntryType, body: &[u8], pairs: &str) -> Result<Shard> {
    let input = format!(r#"[["lean-module-shards-v1","report"],"{MATHLIB}",{pairs}]"#);
    let fingerprint = format!("{:x}", Sha256::digest(input.as_bytes()));
    let gzip = GzBuilder::new()
        .filename(fingerprint.into_bytes())
        .write(Vec::new(), Compression::fast());
    let mut archive = tar::Builder::new(gzip);
    let mut header = tar::Header::new_ustar();
    header.set_entry_type(kind);
    header.set_mode(0o644);
    header.set_size(body.len() as u64);
    archive.append_data(&mut header, path, body)?;
    archive.get_mut().flush()?;
    let end = archive.get_ref().get_ref().len();
    header.set_entry_type(tar::EntryType::Regular);
    header.set_size(6);
    archive.append_data(&mut header, "report.bin", &b"report"[..])?;
    Ok(Shard {
        bytes: archive.into_inner()?.finish()?,
        end,
    })
}

fn keys() -> BTreeMap<String, String> {
    BTreeMap::from([
        ("D5.A".into(), "1".repeat(64)),
        ("D5.A.Child".into(), "2".repeat(64)),
        ("D5.B".into(), "key".into()),
        ("D5.B.Ω".into(), "old-🚀".into()),
    ])
}

#[test]
fn split_shards_resume_in_upload_order_and_reuse_only_complete_memberships() -> Result<()> {
    let child = shard(MANIFEST, CHILD_JSON, CHILD_PAIRS)?;
    let group = shard(
        MANIFEST,
        r#"{"D5.B.Ω":null,"D5.B":{}}"#.as_bytes(),
        r#"[["D5.B","key"],["D5.B.\u03a9","old-\ud83d\ude80"]]"#,
    )?;
    let assets = [
        group.asset(GROUP, "2026-11-29T00:01:00Z"),
        child.asset(CHILD, "2026-11-29T00:00:00Z"),
    ];
    let directory = tempfile::tempdir()?;
    let cache = Some(directory.path());
    let child_file = directory
        .path()
        .join(format!("{:x}", Sha256::digest(&child.bytes)));
    let group_file = directory
        .path()
        .join(format!("{:x}", Sha256::digest(&group.bytes)));
    let mut api = Fixture::default();
    let mut keys = keys();
    let mut seen = BTreeSet::from(["D5.A".to_owned()]);
    api.ranges
        .extend([(CHILD, None), (GROUP, Some(group.stream()))]);
    assert_eq!(
        observe(&mut api, MATHLIB, &keys, &mut seen, &assets, cache)?,
        (true, true)
    );
    assert!(api.ranges.is_empty() && !child_file.exists());
    assert_eq!(
        seen,
        BTreeSet::from(["D5.A".into(), "D5.B".into(), "D5.B.Ω".into()])
    );
    assert_eq!(
        fs::read_to_string(&group_file)?,
        r#"["D5.B", "D5.B.\u03a9"]"#
    );

    api.ranges.push_back((CHILD, Some(child.stream())));
    assert_eq!(
        observe(&mut api, MATHLIB, &keys, &mut seen, &assets, cache)?,
        (false, true)
    );
    assert_eq!(seen, keys.keys().cloned().collect::<BTreeSet<_>>());
    assert_eq!(fs::read_to_string(&child_file)?, r#"["D5.A.Child"]"#);
    seen.clear();
    assert_eq!(
        observe(&mut api, MATHLIB, &keys, &mut seen, &assets, cache)?,
        (false, false)
    );
    let physical = BTreeSet::from(["D5.A.Child", "D5.B", "D5.B.Ω"].map(str::to_owned));
    assert_eq!(seen, physical);

    for invalid in ["[", r#"["D5.B", "unknown"]"#] {
        fs::write(&group_file, invalid)?;
        seen.clear();
        assert_eq!(
            observe(&mut api, MATHLIB, &keys, &mut seen, &assets, cache)?,
            (true, false)
        );
        assert_eq!(seen, BTreeSet::from(["D5.A.Child".into()]));
    }
    fs::remove_file(&group_file)?;
    for key in [None, Some("wrong"), Some("old-🚀")] {
        keys.remove("D5.B.Ω");
        if let Some(value) = key {
            keys.insert("D5.B.Ω".into(), value.into());
        }
        seen.clear();
        api.ranges.push_back((GROUP, Some(group.stream())));
        let result = observe(&mut api, MATHLIB, &keys, &mut seen, &assets, cache)?;
        assert!(api.ranges.is_empty());
        if key == Some("old-🚀") {
            assert_eq!(result, (false, true));
            assert_eq!(seen, physical);
            assert_eq!(
                fs::read_to_string(&group_file)?,
                r#"["D5.B", "D5.B.\u03a9"]"#
            );
        } else {
            assert_eq!(result, (true, false));
            assert_eq!(seen, BTreeSet::from(["D5.A.Child".into()]));
            assert!(!group_file.exists());
        }
    }
    Ok(())
}

#[test]
fn damaged_prefixes_and_invalid_first_entries_leave_no_partial_members() -> Result<()> {
    let good = shard(MANIFEST, CHILD_JSON, CHILD_PAIRS)?;
    let assets = [good.asset(CHILD, "2026-11-29T00:00:00Z")];
    let mut api = Fixture::default();
    let mut seen = BTreeSet::new();
    let mut damaged = vec![
        ("short header", good.bytes[..74].to_vec()),
        ("short deflate", good.bytes[..77].to_vec()),
        (
            "wrong name",
            shard("other.json", CHILD_JSON, CHILD_PAIRS)?.bytes,
        ),
        (
            "non-file",
            encode(MANIFEST, tar::EntryType::Symlink, CHILD_JSON, CHILD_PAIRS)?.bytes,
        ),
        ("invalid JSON", shard(MANIFEST, b"{", CHILD_PAIRS)?.bytes),
        ("not an object", shard(MANIFEST, b"[]", "[]")?.bytes),
        ("empty object", shard(MANIFEST, b"{}", "[]")?.bytes),
    ];
    for (case, offset, byte) in [
        ("magic", 0, 0),
        ("flags", 3, 0),
        (
            "wrong fingerprint",
            10,
            if good.bytes[10] == b'0' { b'1' } else { b'0' },
        ),
        ("unterminated name", 74, 1),
        ("reserved deflate block", 75, 7),
    ] {
        let mut bytes = good.bytes.clone();
        bytes[offset] = byte;
        damaged.push((case, bytes));
    }
    for (case, bytes) in damaged {
        api.ranges
            .push_back((CHILD, Some(Box::new(Cursor::new(bytes)))));
        assert_eq!(
            observe(&mut api, MATHLIB, &keys(), &mut seen, &assets, None)?,
            (true, false),
            "{case}"
        );
        assert!(api.ranges.is_empty() && seen.is_empty(), "{case}");
    }
    api.ranges.push_back((CHILD, Some(good.stream())));
    assert_eq!(
        observe(&mut api, MATHLIB, &keys(), &mut seen, &assets, None)?,
        (false, false)
    );
    assert_eq!(seen, BTreeSet::from(["D5.A.Child".into()]));
    Ok(())
}

#[test]
fn observer_manifest_limit_includes_exactly_sixteen_mib() -> Result<()> {
    let mut body = vec![b' '; 16 * 1024 * 1024 + 1];
    body[..CHILD_JSON.len()].copy_from_slice(CHILD_JSON);
    let mut api = Fixture::default();
    for (size, pending, count) in [(16_777_216, false, 1), (16_777_217, true, 0)] {
        let member = shard(MANIFEST, &body[..size], CHILD_PAIRS)?;
        let assets = [member.asset(CHILD, "2026-11-29T00:00:00Z")];
        let mut seen = BTreeSet::new();
        api.ranges.push_back((CHILD, Some(member.stream())));
        assert_eq!(
            observe(&mut api, MATHLIB, &keys(), &mut seen, &assets, None)?,
            (pending, false)
        );
        assert_eq!(seen.len(), count);
        assert!(api.ranges.is_empty());
    }
    Ok(())
}

#[test]
fn release_and_first_uploaded_layout_bind_the_raw_digest_schema_and_source() -> Result<()> {
    let tag = "lean-modules-source-report";
    let name = "report-progress-v1.json";
    let raw = br#"{ "schema":"report-progress-v1", "source":"source", "groups":{} }"#;
    let digest = format!("sha256:{:x}", Sha256::digest(raw));
    let metadata = json!({"name":name,"state":"uploaded","id":7,"digest":digest});
    let mut api = Fixture::default();
    for (draft, actual) in [(true, tag), (false, "other")] {
        api.release = Some(json!({"draft":draft,"tag_name":actual,"assets":[]}));
        assert!(release_assets(&mut api, tag).is_err());
    }
    api.release = Some(json!({"draft":false, "tag_name":tag, "assets":[
        {"name":name,"state":"starter","id":6},
        metadata, {"name":name,"state":"uploaded","id":8}
    ]}));
    let mut assets = release_assets(&mut api, tag)?;
    assert_eq!(
        read_layout(&mut api, &assets, "other.json", "source")?,
        None
    );
    let compact = br#"{"schema":"report-progress-v1","source":"source","groups":{}}"#;
    for (bytes, source) in [(raw.as_slice(), "other"), (compact.as_slice(), "source")] {
        api.layout = Some(bytes.to_vec());
        assert!(read_layout(&mut api, &assets, name, source).is_err());
        assert!(api.layout.is_none());
    }
    let invalid = br#"{"schema":"other","source":"source"}"#;
    assets[1]["digest"] = json!(format!("sha256:{:x}", Sha256::digest(invalid)));
    api.layout = Some(invalid.to_vec());
    assert!(read_layout(&mut api, &assets, name, "source").is_err());

    assets[1]["digest"] = json!(digest);
    api.layout = Some(raw.to_vec());
    assert_eq!(
        read_layout(&mut api, &assets, name, "source")?,
        Some(serde_json::from_slice::<Value>(raw)?)
    );
    Ok(())
}
