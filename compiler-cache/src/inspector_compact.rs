//! Compact Inspector statement spools into a report and its material archive.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (index.len() > 0 && forall|j: int| 0 <= j < index.len() ==>
        48 <= #[trigger] index@[j] <= 57),
))]
fn decimal_index(index: &[u8]) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= index.len(),
            forall|j: int| 0 <= j < i ==> 48 <= #[trigger] index@[j] <= 57,
        decreases index.len() - i,
    ))]
    while i < index.len() {
        if index[i] < 48 || index[i] > 57 {
            return false;
        }
        i += 1;
    }
    i > 0
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::decimal_index;
    use crate::inspector_material::identities;
    use crate::inspector_rows::{canonical_bytes, equal_bytes};
    use crate::inspector_zip::Writer;
    use crate::report_shard_verify::runtime::{MATERIALS, RAW, io_message};
    use flate2::bufread::GzDecoder;
    use serde_json::Value;
    use std::collections::{BTreeMap, BTreeSet, btree_map::Entry};
    use std::ffi::OsString;
    use std::fs::{self, File};
    use std::io::{self, BufRead, BufReader, Read, Write};
    use std::path::{Path, PathBuf};
    use std::time::Instant;

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    const REPORT: &str = "stratalint-raw-lean-report-v4";
    const BLOCK: usize = 64 * 1024;

    fn keys(value: &Value, required: &[&str], optional: &[&str], context: &str) -> Result<()> {
        if value.as_object().is_some_and(|object| {
            required.iter().all(|k| object.contains_key(*k))
                && object
                    .keys()
                    .all(|k| required.contains(&k.as_str()) || optional.contains(&k.as_str()))
        }) {
            return Ok(());
        }
        Err(format!("{context} has unexpected fields").into())
    }

    fn sorted(value: &Value) -> bool {
        value.as_array().is_some_and(|a| {
            a.iter().all(Value::is_string) && a.windows(2).all(|w| w[0].as_str() < w[1].as_str())
        })
    }

    fn nonempty(value: &Value) -> bool {
        value.as_str().is_some_and(|s| !s.is_empty())
    }

    fn evidence(module: &Value) -> Result<()> {
        let errors = &module["information_registration_errors"];
        if !errors.is_null() && !sorted(errors) {
            return Err("Inspector registration evidence is malformed".into());
        }
        let templates = &module["information_templates"];
        if !templates.is_null() {
            keys(
                templates,
                &["schema_version", "inventory", "registered", "records"],
                &[],
                "Inspector declared-template evidence",
            )?;
            if templates["schema_version"].as_u64() != Some(1)
                || !["inventory", "registered", "records"]
                    .iter()
                    .all(|k| templates[*k].is_array())
            {
                return Err("Inspector declared-template evidence is malformed".into());
            }
        }
        let claim = &module["utility_refutation"];
        if !claim.is_null() {
            keys(
                claim,
                &[
                    "claim_gid",
                    "claim_source_path",
                    "claim_source_sha256",
                    "result_gid",
                    "is_closed_negation",
                ],
                &[],
                "Inspector refutation",
            )?;
            let digest = claim["claim_source_sha256"]
                .as_str()
                .and_then(|s| s.strip_prefix("sha256:"));
            if !["claim_gid", "claim_source_path", "result_gid"]
                .iter()
                .all(|k| nonempty(&claim[*k]))
                || !digest.is_some_and(|s| {
                    s.len() == 64 && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
                })
                || !claim["is_closed_negation"].is_boolean()
            {
                return Err("Inspector refutation is malformed".into());
            }
        }
        Ok(())
    }

    pub(crate) fn regular(spool: &Path, name: &str) -> Result<PathBuf> {
        let plain = name.strip_suffix(".gz").unwrap_or(name);
        if !plain
            .strip_suffix(".statement")
            .is_some_and(|s| decimal_index(s.as_bytes()))
        {
            return Err("statement material spool name is malformed".into());
        }
        let path = spool.join(name);
        match path.symlink_metadata() {
            Ok(m) if m.is_file() => Ok(path),
            Ok(_) => Err(format!("statement material spool is not a regular file: {name}").into()),
            Err(e) if e.kind() == io::ErrorKind::NotFound => {
                Err(format!("statement material spool is missing: {name}").into())
            }
            Err(e) => Err(io_message(&e, &path).into()),
        }
    }

    // gzip.open allows empty files and zero padding between members. Keep the
    // buffered reader across member boundaries so no prefetched bytes are lost.
    struct Gzip(Option<GzDecoder<BufReader<File>>>);

    impl Gzip {
        fn member(mut input: BufReader<File>, padding: bool) -> io::Result<Self> {
            loop {
                let bytes = input.fill_buf()?;
                if bytes.is_empty() {
                    return Ok(Self(None));
                }
                if !padding || bytes[0] != 0 {
                    break;
                }
                let zeros = bytes.iter().take_while(|b| **b == 0).count();
                input.consume(zeros);
            }
            let bytes = input.fill_buf()?;
            if !(bytes.starts_with(&[0x1f, 0x8b]) || padding && bytes == [0x1f]) {
                let mut prefix = Vec::new();
                input.take(2).read_to_end(&mut prefix)?;
                let repr = prefix.escape_ascii().to_string().replace("\\\"", "\"");
                return Err(io::Error::other(format!("Not a gzipped file (b'{repr}')")));
            }
            Ok(Self(Some(GzDecoder::new(input))))
        }
    }

    impl Read for Gzip {
        fn read(&mut self, out: &mut [u8]) -> io::Result<usize> {
            if out.is_empty() {
                return Ok(0);
            }
            while let Some(decoder) = &mut self.0 {
                match decoder.read(out) {
                    Ok(0) => {
                        let input = self.0.take().expect("active gzip member").into_inner();
                        *self = Self::member(input, true)?;
                    }
                    Err(e) if e.kind() == io::ErrorKind::UnexpectedEof => {
                        return Err(io::Error::other(
                            "Compressed file ended before the end-of-stream marker was reached",
                        ));
                    }
                    other => return other,
                }
            }
            Ok(0)
        }
    }

    fn open(path: &Path) -> Result<Box<dyn Read>> {
        let file = File::open(path).map_err(|e| io_message(&e, path))?;
        if path.extension().is_some_and(|s| s == "gz") {
            Ok(Box::new(Gzip::member(
                BufReader::with_capacity(BLOCK, file),
                false,
            )?))
        } else {
            Ok(Box::new(file))
        }
    }

    fn streams_equal(left: &Path, right: &Path) -> Result<bool> {
        let mut left = BufReader::with_capacity(BLOCK, open(left)?);
        let mut right = BufReader::with_capacity(BLOCK, open(right)?);
        loop {
            let a = left.fill_buf()?;
            let b = right.fill_buf()?;
            let n = a.len().min(b.len());
            if n == 0 {
                return Ok(a.len() == b.len());
            }
            if a[..n] != b[..n] {
                return Ok(false);
            }
            left.consume(n);
            right.consume(n);
        }
    }

    #[derive(Default)]
    struct Materials {
        files: BTreeSet<OsString>,
        sources: BTreeMap<String, (PathBuf, u64)>,
        declarations: usize,
        unique_bytes: u64,
    }

    impl Materials {
        fn declaration(
            &mut self,
            spool: &Path,
            source: &str,
            row: &mut Value,
            previous: &str,
        ) -> Result<()> {
            keys(
                row,
                &[
                    "axioms",
                    "include_in_statement",
                    "kind",
                    "material_file",
                    "name",
                    "name_key",
                ],
                &[],
                "Inspector spool declaration",
            )?;
            let name = row["material_file"].as_str();
            if !nonempty(&row["name"])
                || !nonempty(&row["kind"])
                || row["name_key"].as_str().is_none_or(|key| key <= previous)
                || !row["include_in_statement"].is_boolean()
                || name.is_none()
            {
                return Err("Inspector spool declaration is malformed or unordered".into());
            }
            let name = name.expect("checked material name");
            if !self.files.insert(name.into()) {
                return Err(format!("statement material spool is reused: {name}").into());
            }
            let path = regular(spool, name)?;
            let (digest, statement, size) =
                identities(&mut open(&path)?, source, row).map_err(|e| {
                    if e.is::<std::str::Utf8Error>() {
                        format!("statement material spool is not strict UTF-8: {name}").into()
                    } else {
                        e
                    }
                })?;
            let address = digest
                .strip_prefix("sha256:")
                .ok_or("invalid material identity")?;
            match self.sources.entry(address.to_owned()) {
                Entry::Occupied(entry) => {
                    if !streams_equal(&entry.get().0, &path)? {
                        return Err(
                            format!("statement material address collision: {digest}").into()
                        );
                    }
                }
                Entry::Vacant(entry) => {
                    entry.insert((path, size));
                    self.unique_bytes += size;
                }
            }
            if !sorted(&row["axioms"]) {
                return Err(
                    "Inspector spool declaration axioms must be sorted and unique strings".into(),
                );
            }
            row.as_object_mut()
                .expect("declaration object")
                .remove("material_file");
            row["statement_id"] = statement.into();
            row["type_sha256"] = digest.into();
            self.declarations += 1;
            Ok(())
        }

        fn modules(spool: &Path, modules: &mut [Value]) -> Result<Self> {
            let mut materials = Self::default();
            let mut previous = "";
            for module in modules {
                const OPTIONAL: &[&str] = &[
                    "information_registration_errors",
                    "information_templates",
                    "utility_refutation",
                ];
                keys(
                    module,
                    &[
                        "declarations",
                        "imports",
                        "module",
                        "source_path",
                        "source_sha256",
                    ],
                    OPTIONAL,
                    "Inspector spool module",
                )?;
                if module["module"].as_str().is_none_or(|s| s <= previous)
                    || !nonempty(&module["source_path"])
                    || !module["source_sha256"].is_string()
                {
                    return Err("Inspector spool module binding is malformed or unordered".into());
                }
                if !sorted(&module["imports"]) {
                    return Err("Inspector spool imports must be sorted and unique strings".into());
                }
                evidence(module)?;
                let source = module["source_path"]
                    .as_str()
                    .expect("checked source")
                    .to_owned();
                let rows = module["declarations"]
                    .as_array_mut()
                    .ok_or("Inspector spool declarations must be an array")?;
                let mut key = "";
                for row in rows {
                    materials.declaration(spool, &source, row, key)?;
                    key = row["name_key"].as_str().expect("checked key");
                }
                module
                    .as_object_mut()
                    .expect("module object")
                    .retain(|_, v| !v.is_null());
                previous = module["module"].as_str().expect("checked module");
            }
            let mut actual = BTreeSet::new();
            for entry in fs::read_dir(spool).map_err(|e| io_message(&e, spool))? {
                let entry = entry?;
                let kind = entry.file_type()?;
                if kind.is_file() || kind.is_symlink() {
                    actual.insert(entry.file_name());
                }
            }
            if actual != materials.files {
                let names = actual
                    .symmetric_difference(&materials.files)
                    .map(|s| s.to_string_lossy())
                    .collect::<Vec<_>>()
                    .join(", ");
                return Err(
                    format!("Inspector material spool has unreferenced files: {names}").into(),
                );
            }
            Ok(materials)
        }

        fn archive(&self, path: &Path) -> Result<()> {
            let mut writer = Writer::new(path)?;
            for (address, (source, size)) in &self.sources {
                let actual =
                    writer.deflate(&format!("sha256/{address}"), *size, &mut open(source)?)?;
                if !equal_bytes(address.as_bytes(), actual.as_bytes()) {
                    return Err("statement material changed during compaction".into());
                }
            }
            writer.finish()
        }
    }

    fn max_rss_bytes() -> io::Result<u64> {
        let mut usage = std::mem::MaybeUninit::<libc::rusage>::uninit();
        // SAFETY: getrusage writes the whole struct on success. Only read it then.
        if unsafe { libc::getrusage(libc::RUSAGE_SELF, usage.as_mut_ptr()) } != 0 {
            return Err(io::Error::last_os_error());
        }
        // SAFETY: the preceding call succeeded.
        let rss = unsafe { usage.assume_init() }.ru_maxrss as u64;
        Ok(if cfg!(target_os = "macos") {
            rss
        } else {
            rss * 1024
        })
    }

    // The batch already owns a private per-row directory. Only the completed
    // outer ZIP will be renamed into the caller's pending path.
    pub(crate) fn compact(row: Value, spool: &Path, dir: &Path) -> Result<()> {
        let started = Instant::now();
        let mut modules = [row];
        let materials = Materials::modules(spool, &mut modules)?;
        let [row] = modules;
        let bytes = canonical_bytes(
            &mut serde_json::json!({"schema":REPORT,"modules":[row]}),
            &[],
        )?;
        let mut file = File::create(dir.join(RAW))?;
        file.write_all(&bytes)?;
        crate::observer_io::close_file(file)?;
        materials.archive(&dir.join(MATERIALS))?;
        let mut out = io::stdout().lock();
        writeln!(
            out,
            "LEAN_REPORT_MATERIALS declarations={} unique_bytes={} report_bytes={}",
            materials.declarations,
            materials.unique_bytes,
            bytes.len()
        )?;
        if std::env::var_os("STRATALINT_INSPECTOR_PROFILE").as_deref()
            == Some(std::ffi::OsStr::new("1"))
        {
            writeln!(
                out,
                "LEAN_INSPECTOR_PROFILE compact_ns={} max_process_rss_bytes={}",
                started.elapsed().as_nanos(),
                max_rss_bytes()?
            )?;
        }
        Ok(())
    }
}
