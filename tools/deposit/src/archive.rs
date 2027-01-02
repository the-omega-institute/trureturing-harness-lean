//! Read a Golden scoped report and its sidecar before planning any writes.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (present || (protected && !target))
))]
fn available(protected: bool, target: bool, present: bool) -> bool {
    present || protected && !target
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use reader::verified;

#[cfg(not(verus_keep_ghost))]
mod reader {
    use crate::material::{verify, Header};
    use rawzip::{CompressionMethod, ZipArchive};
    use serde::Deserialize;
    use serde_json::value::RawValue;
    use sha2::{Digest, Sha256};
    use std::collections::{HashMap, HashSet};
    use std::fs::{self, File};
    use std::io::Read;
    use std::path::Path;

    #[derive(Deserialize)]
    struct Selection {
        schema: String,
        #[serde(deserialize_with = "unique_rows")]
        rows: HashMap<String, String>,
    }

    fn unique_rows<'de, D: serde::Deserializer<'de>>(
        d: D,
    ) -> Result<HashMap<String, String>, D::Error> {
        struct Rows;
        impl<'de> serde::de::Visitor<'de> for Rows {
            type Value = HashMap<String, String>;
            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str("a map of protected modules to digests")
            }
            fn visit_map<A: serde::de::MapAccess<'de>>(
                self,
                mut map: A,
            ) -> Result<Self::Value, A::Error> {
                let mut rows = HashMap::new();
                while let Some((key, value)) = map.next_entry()? {
                    if rows.insert(key, value).is_some() {
                        return Err(serde::de::Error::custom("duplicate protected module"));
                    }
                }
                Ok(rows)
            }
        }
        d.deserialize_map(Rows)
    }

    #[derive(Deserialize)]
    struct RawReport<'a> {
        #[serde(borrow)]
        modules: Vec<&'a RawValue>,
    }

    fn protected(bytes: &[u8]) -> Result<HashSet<String>, Box<dyn std::error::Error>> {
        let path = std::env::var_os("STRATALINT_REPORT_FACT_SELECTION")
            .filter(|s| !s.is_empty())
            .ok_or("missing protected report selection")?;
        protected_rows(bytes, &fs::read(path)?)
    }

    fn protected_rows(
        bytes: &[u8],
        contents: &[u8],
    ) -> Result<HashSet<String>, Box<dyn std::error::Error>> {
        let selection: Selection = serde_json::from_slice(contents)?;
        if selection.schema != "lean-report-fact-selection-v1" {
            return Err("Invalid protected report selection.".into());
        }
        let raw: RawReport = serde_json::from_slice(bytes)?;
        let mut verified = HashSet::new();
        for module in raw.modules {
            #[derive(Deserialize)]
            struct Name {
                module: String,
            }
            let name = serde_json::from_str::<Name>(module.get())?.module;
            if let Some(digest) = selection.rows.get(&name) {
                let mut h = Sha256::new_with_prefix(br#"{"modules": ["#);
                h.update(module.get().as_bytes());
                h.update(b"], \"schema\": \"stratalint-raw-lean-report-v4\"}\n");
                if &format!("{:x}", h.finalize()) != digest {
                    return Err(
                        format!("Scoped report differs from protected module: {name}").into(),
                    );
                }
                verified.insert(name);
            }
        }
        Ok(verified)
    }

    pub fn verified(
        path: &Path,
        targets: &HashSet<String>,
    ) -> Result<crate::closure::Report, Box<dyn std::error::Error>> {
        let bytes = fs::read(path)?;
        let report = crate::closure::parse(&bytes)?;
        let verified = if report.schema == "stratalint-scoped-lean-report-facts-v1" {
            protected(&bytes)?
        } else {
            HashSet::new()
        };

        verify_materials(path, &report, targets, &verified)?;
        Ok(report)
    }

    fn verify_materials(
        path: &Path,
        report: &crate::closure::Report,
        targets: &HashSet<String>,
        verified: &HashSet<String>,
    ) -> Result<(), Box<dyn std::error::Error>> {
        let mut sidecar = path.as_os_str().to_owned();
        sidecar.push(".materials.zip");
        let mut directory = vec![0; rawzip::MAX_CENTRAL_DIRECTORY_RECORD_SIZE];
        let archive = ZipArchive::from_file(File::open(sidecar)?, &mut directory)?;
        let mut entries = archive.entries(&mut directory);
        let mut index = HashMap::new();
        while let Some(row) = entries.next_entry()? {
            let path = std::str::from_utf8(row.file_path().as_bytes())?;
            let address = path
                .strip_prefix("sha256/")
                .map(|s| format!("sha256:{s}"))
                .filter(|s| crate::state::address(s))
                .ok_or("malformed material entry")?;
            if row.flags().is_encrypted()
                || index
                    .insert(
                        address,
                        (
                            row.wayfinder(),
                            row.compression_method(),
                            row.uncompressed_size_hint(),
                        ),
                    )
                    .is_some()
            {
                return Err("encrypted or duplicate material entry".into());
            }
        }
        if index.len() as u64 != archive.entries_hint() {
            return Err("incomplete statement material directory".into());
        }
        let mut buffer = vec![0; 64 * 1024];
        let mut seen = HashSet::new();
        for row in &report.modules {
            let protected = verified.contains(&row.module);
            let target = targets.contains(&row.source_path);
            for d in &row.declarations {
                let entry = index.get(&d.type_sha256);
                if !super::available(protected, target, entry.is_some()) {
                    return Err(format!("missing statement material {}", d.type_sha256).into());
                }
                let Some(&(location, method, size)) = entry else {
                    continue;
                };
                seen.insert(d.type_sha256.clone());
                if protected {
                    continue;
                }
                let member = archive.get_entry(location)?;
                let local = member.local_header(&mut directory)?;
                if local.file_path().as_bytes() != d.type_sha256.replacen(':', "/", 1).as_bytes()
                    || local.compression_method() != method
                    || local.flags().is_encrypted()
                {
                    return Err("inconsistent local statement material header".into());
                }
                let stream: Box<dyn Read + '_> = match method {
                    CompressionMethod::STORE => Box::new(member.reader()),
                    CompressionMethod::DEFLATE => {
                        Box::new(flate2::read::DeflateDecoder::new(member.reader()))
                    }
                    _ => return Err("unsupported statement material compression".into()),
                };
                let mut checked = member.verifying_reader(stream);
                verify(
                    &mut checked,
                    Header {
                        path: row.source_path.clone(),
                        kind: d.kind.clone(),
                        name_key: d.name_key.clone(),
                        address: d.type_sha256.clone(),
                        statement_id: d.statement_id.clone(),
                        length: size.try_into()?,
                    },
                    &mut buffer,
                )?;
                if checked.read(&mut buffer[..1])? != 0 {
                    return Err("unexpected trailing statement material".into());
                }
            }
        }
        if index.len() != seen.len() {
            return Err("unreferenced statement material".into());
        }
        Ok(())
    }

    #[test]
    fn checked_materials_bind_both_hashes_and_the_protected_target_set() {
        use rawzip::{DataDescriptorOutput, ZipArchiveWriter};
        use std::io::Write;

        let tmp = tempfile::tempdir().unwrap();
        let path = tmp.path().join("scoped.json");
        let text = "a".repeat(65535) + "α\n\"\\";
        let data = text.as_bytes();
        let digest = |bytes: &[u8]| {
            let mut h = Sha256::new_with_prefix(b"trureturing:statement:v1\0");
            h.update(bytes);
            format!("sha256:{:x}", h.finalize())
        };
        let address = digest(data);
        let source = "D5/A.lean";
        let statement = format!("{{\"declaration_name_key\": \"x\", \"kind\": \"theorem\", \"module_path\": \"{source}\", \"schema\": \"declaration-statement-v1\", \"statement_material\": {}}}\n",serde_json::to_string(&text).unwrap());
        let id = digest(statement.as_bytes());
        let row = format!(
            r#"{{"declarations": [{{"axioms": [], "include_in_statement": true, "kind": "theorem", "name": "x", "name_key": "x", "statement_id": "{id}", "type_sha256": "{address}"}}], "imports": [], "module": "D5.A", "source_path": "{source}", "source_sha256": "{address}"}}"#
        );
        let doc = |schema: &str| format!("{{\"modules\": [{row}], \"schema\": \"{schema}\"}}\n");
        let ordinary = doc("stratalint-scoped-lean-report-v2");
        fs::write(&path, &ordinary).unwrap();
        let targets = HashSet::from([source.to_owned()]);
        let key = address.replace(':', "/");
        let write = |entries: &[(&str, &[u8])], method| {
            let file = File::create(tmp.path().join("scoped.json.materials.zip")).unwrap();
            let mut zip = ZipArchiveWriter::new(file);
            for &(name, bytes) in entries {
                let (mut entry, _) = zip
                    .new_file(name)
                    .compression_method(method)
                    .start()
                    .unwrap();
                let mut crc = flate2::Crc::new();
                crc.update(bytes);
                if method == CompressionMethod::DEFLATE {
                    let mut stream =
                        flate2::write::DeflateEncoder::new(&mut entry, flate2::Compression::fast());
                    stream.write_all(bytes).unwrap();
                    stream.finish().unwrap();
                } else {
                    entry.write_all(bytes).unwrap();
                }
                entry
                    .finish(DataDescriptorOutput::new(crc.sum(), bytes.len() as u64))
                    .unwrap();
            }
            zip.finish().unwrap();
        };
        let good = (key.as_str(), data);
        for method in [CompressionMethod::STORE, CompressionMethod::DEFLATE] {
            write(&[good], method);
            verified(&path, &targets).unwrap();
        }
        fs::write(&path, ordinary.replace(&id, &address)).unwrap();
        assert!(verified(&path, &targets)
            .err()
            .unwrap()
            .to_string()
            .contains("statement identity"));
        fs::write(&path, &ordinary).unwrap();
        let extra = digest(b"").replace(':', "/");
        for invalid in [
            vec![good, good],
            vec![good, (&extra, b"")],
            vec![("other", b"")],
            vec![(&key, b"wrong")],
            vec![(&key, b"\xff")],
            vec![(&key, b"\xf0")],
            vec![],
        ] {
            write(&invalid, CompressionMethod::DEFLATE);
            assert!(verified(&path, &targets).is_err());
        }
        let facts = doc("stratalint-scoped-lean-report-facts-v1");
        let hash = format!("{:x}", Sha256::digest(doc("stratalint-raw-lean-report-v4")));
        let selection =
            format!(r#"{{"rows":{{"D5.A":"{hash}"}},"schema":"lean-report-fact-selection-v1"}}"#);
        let checked = |s: &str| protected_rows(facts.as_bytes(), s.as_bytes());
        assert!(checked(&selection.replace(&hash, &"0".repeat(64))).is_err());
        assert!(checked(&selection.replace(r#""D5.A":"#, r#""D5.A":"","D5.A":"#)).is_err());
        let protected = checked(&selection).unwrap();
        let report = crate::closure::parse(facts.as_bytes()).unwrap();
        assert!(verify_materials(&path, &report, &targets, &protected).is_err());
        verify_materials(&path, &report, &HashSet::new(), &protected).unwrap();
        write(&[good], CompressionMethod::DEFLATE);
        verify_materials(&path, &report, &targets, &protected).unwrap();
    }
}
