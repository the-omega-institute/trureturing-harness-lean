//! Read a Golden scoped report and its sidecar before returning the checked bytes.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (present || (protected && !target))
))]
fn available(protected: bool, target: bool, present: bool) -> bool {
    present || protected && !target
}

#[cfg(not(verus_keep_ghost))]
pub use reader::{read, verified};

#[cfg(not(verus_keep_ghost))]
mod reader {
    use crate::material::{verify, Header};
    use rawzip::{CompressionMethod, ZipArchive};
    use serde::Deserialize;
    use serde_json::value::RawValue;
    use sha2::{Digest, Sha256};
    use std::collections::{HashMap, HashSet};
    use std::fs::{self, File};
    use std::io::{Read, Write};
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
        let contents = fs::read(path)?;
        let selection: Selection = serde_json::from_slice(&contents)?;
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

    pub fn read(
        path: &Path,
        input: impl Read,
        mut output: impl Write,
    ) -> Result<(), Box<dyn std::error::Error>> {
        let targets: HashSet<String> = serde_json::from_reader(input)?;
        let (report, bytes) = verified(path, &targets)?;
        let count: usize = report
            .modules
            .iter()
            .map(|row| row.declarations.len())
            .sum();
        writeln!(
            output,
            "accepted {}\naccepted {count}",
            report.modules.len()
        )?;
        output.write_all(&bytes)?;
        Ok(())
    }

    pub fn verified(
        path: &Path,
        targets: &HashSet<String>,
    ) -> Result<(crate::closure::Report, Vec<u8>), Box<dyn std::error::Error>> {
        let bytes = fs::read(path)?;
        let report = crate::closure::parse(&bytes)?;
        let verified = if report.schema == "stratalint-scoped-lean-report-facts-v1" {
            protected(&bytes)?
        } else {
            HashSet::new()
        };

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
        Ok((report, bytes))
    }
}
