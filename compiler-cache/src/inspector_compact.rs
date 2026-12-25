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

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (expected@ == actual@)))]
fn unchanged(expected: &[u8], actual: &[u8]) -> bool {
    if expected.len() != actual.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= expected.len(), expected.len() == actual.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] expected@[j]) == actual@[j],
        decreases expected.len() - i,
    ))]
    while i < expected.len() {
        if expected[i] != actual[i] {
            return false;
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(expected@ =~= actual@); }
    true
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::{decimal_index, unchanged};
    use crate::inspector_material::identities;
    use crate::inspector_prepare::runtime::{canonical, io_message, read_json};
    use crate::inspector_zip::Writer;
    use flate2::bufread::GzDecoder;
    use serde_json::Value;
    use std::collections::{BTreeMap, BTreeSet, btree_map::Entry};
    use std::ffi::OsString;
    use std::fs::{self, File};
    use std::io::{self, BufRead, BufReader, Read, Write};
    use std::os::unix::fs::DirBuilderExt;
    use std::path::{Path, PathBuf};
    use std::time::Instant;

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    const SPOOL: &str = "stratalint-lean-inspector-spool-v1";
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
                if !unchanged(address.as_bytes(), actual.as_bytes()) {
                    return Err("statement material changed during compaction".into());
                }
            }
            writer.finish()
        }
    }

    struct Stage(PathBuf);

    impl Stage {
        fn new(parent: &Path) -> Result<Self> {
            let path = parent.join(format!(".lean-materials.{}", uuid::Uuid::new_v4()));
            fs::DirBuilder::new()
                .mode(0o700)
                .create(&path)
                .map_err(|e| io_message(&e, &path))?;
            Ok(Self(path))
        }
    }

    impl Drop for Stage {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn suffix(path: &Path, extension: &str) -> PathBuf {
        let mut name = path.as_os_str().to_owned();
        name.push(extension);
        name.into()
    }

    fn replace(from: &Path, to: &Path) -> Result<()> {
        fs::rename(from, to)
            .map_err(|e| format!("{} -> '{}'", io_message(&e, from), to.display()).into())
    }

    fn publish(stage: &Path, spool: &Path, report: &Path, materials: &Materials) -> Result<()> {
        let legacy = suffix(report, ".materials");
        let live = suffix(report, ".materials.zip");
        // The spool may be the legacy directory or one of its children. Match
        // the old publication order, including partial effects on late failure.
        for name in &materials.files {
            let path = spool.join(name);
            fs::remove_file(&path).map_err(|e| io_message(&e, &path))?;
        }
        if legacy.exists() {
            if legacy.is_symlink() {
                return Err("Cannot call rmtree on a symbolic link".into());
            }
            fs::remove_dir_all(&legacy).map_err(|e| io_message(&e, &legacy))?;
        }
        match fs::remove_file(&live) {
            Ok(()) => {}
            Err(e) if e.kind() == io::ErrorKind::NotFound => {}
            Err(e) => return Err(io_message(&e, &live).into()),
        }
        replace(&stage.join("materials.zip"), &live)?;
        replace(&stage.join("report.json"), report)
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

    fn run(
        spool_report: &Path,
        spool: &Path,
        report: &Path,
        profile: bool,
        out: &mut impl Write,
    ) -> Result<()> {
        let started = Instant::now();
        let data = fs::read_to_string(spool_report).map_err(|e| io_message(&e, spool_report))?;
        // read_text(encoding="utf-8") supplies text, not json.loads' auto-detected bytes.
        if data.starts_with('\u{feff}') {
            return Err(
                "Unexpected UTF-8 BOM (decode using utf-8-sig): line 1 column 1 (char 0)".into(),
            );
        }
        let mut root = read_json(data.as_bytes())
            .map_err(|err| crate::report_selection::runtime::spool_error(&data, err))?;
        keys(&root, &["modules", "schema"], &[], "Inspector spool")?;
        if root["schema"] != SPOOL {
            return Err("Inspector spool schema is invalid".into());
        }
        let modules = root["modules"]
            .as_array_mut()
            .ok_or("Inspector spool schema is invalid")?;
        let parent = report
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        fs::create_dir_all(parent).map_err(|e| io_message(&e, parent))?;
        let stage = Stage::new(parent)?;
        let materials = Materials::modules(spool, modules)?;
        root["schema"] = REPORT.into();
        let bytes = canonical(&root);
        let staged = stage.0.join("report.json");
        let mut file = File::create(&staged).map_err(|e| io_message(&e, &staged))?;
        file.write_all(bytes.as_bytes())?;
        crate::inspector_materials::runtime::close_file(file)?;
        materials.archive(&stage.0.join("materials.zip"))?;
        publish(&stage.0, spool, report, &materials)?;
        writeln!(
            out,
            "LEAN_REPORT_MATERIALS declarations={} unique_bytes={} report_bytes={}",
            materials.declarations,
            materials.unique_bytes,
            bytes.len()
        )?;
        if profile {
            let rss = max_rss_bytes()?;
            writeln!(
                out,
                "LEAN_INSPECTOR_PROFILE compact_ns={} max_process_rss_bytes={rss}",
                started.elapsed().as_nanos()
            )?;
        }
        Ok(())
    }

    pub(crate) fn compact(spool_report: &Path, spool: &Path, report: &Path) -> Result<()> {
        run(
            spool_report,
            spool,
            report,
            std::env::var_os("STRATALINT_INSPECTOR_PROFILE").as_deref()
                == Some(std::ffi::OsStr::new("1")),
            &mut io::stdout(),
        )
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use flate2::{Compression, write::GzEncoder};
        use serde_json::json;
        use std::os::unix::fs::symlink;

        fn module(name: &str, files: &[&str]) -> Value {
            let rows: Vec<_> = files.iter().enumerate().map(|(i, file)| json!({
                "axioms": [], "include_in_statement": false, "kind": "def",
                "name": "display", "name_key": format!("k{}", "z".repeat(i)), "material_file": file
            })).collect();
            json!({"module":name, "source_path":"A/B.lean", "source_sha256":"",
                "declarations":rows, "imports":[], "information_registration_errors":null})
        }

        fn gzip(bytes: &[u8]) -> Result<Vec<u8>> {
            let mut encoder = GzEncoder::new(Vec::new(), Compression::default());
            encoder.write_all(bytes)?;
            Ok(encoder.finish()?)
        }

        #[test]
        fn malformed_spool_preserves_the_first_text_error_and_previous_output() -> Result<()> {
            let dir = Stage::new(&std::env::temp_dir())?;
            let report = dir.0.join("report");
            let input = dir.0.join("input");
            let spool = suffix(&report, ".materials");
            let zip = suffix(&report, ".materials.zip");
            fs::create_dir(&spool)?;
            fs::write(&report, b"old")?;
            fs::write(&zip, b"old zip")?;
            for (text, expected) in [
                ("invalid\n", "Expecting value: line 1 column 1 (char 0)"),
                ("", "Expecting value: line 1 column 1 (char 0)"),
                ("{\"雪\": tru", "Expecting value: line 1 column 7 (char 6)"),
                (
                    "{\r\n\"名\":\r  !}",
                    "Expecting value: line 3 column 3 (char 9)",
                ),
                (
                    "{\"名\":1",
                    "Expecting ',' delimiter: line 1 column 7 (char 6)",
                ),
                (
                    "{\"名\":1,",
                    "Expecting property name enclosed in double quotes: line 1 column 8 (char 7)",
                ),
                ("[1,", "Expecting value: line 1 column 4 (char 3)"),
                ("{\"a\":0,\"a\":1}", "duplicate JSON field: a"),
                (
                    "{\"a\":0,\"a\":!}",
                    "Expecting value: line 1 column 12 (char 11)",
                ),
            ] {
                fs::write(&input, text)?;
                let mut out = Vec::new();
                let err = run(&input, &spool, &report, false, &mut out).unwrap_err();
                assert_eq!(err.to_string(), expected, "{text:?}");
                assert!(out.is_empty() && spool.is_dir());
                assert_eq!(fs::read(&report)?, b"old");
                assert_eq!(fs::read(&zip)?, b"old zip");
            }
            Ok(())
        }

        #[test]
        fn legacy_spool_consumed_after_deduplication_and_profile_counts_decoded_bytes() -> Result<()>
        {
            let dir = Stage::new(&std::env::temp_dir())?;
            let report = dir.0.join("report");
            let input = dir.0.join("input");
            let spool = suffix(&report, ".materials");
            fs::create_dir_all(spool.join("ignored"))?;
            fs::write(spool.join("00.statement"), b"Nat")?;
            let mut compressed = gzip(b"N")?;
            compressed.extend_from_slice(&[0; 5]);
            compressed.extend(gzip(b"at")?);
            fs::write(spool.join("1.statement.gz"), compressed)?;
            let mut row = module("A", &["00.statement", "1.statement.gz"]);
            row["information_templates"] =
                json!({"schema_version":1, "records":[{}], "inventory":[], "registered":[]});
            fs::write(
                &input,
                serde_json::to_vec(&json!({"schema":SPOOL,"modules":[row]}))?,
            )?;
            let mut out = Vec::new();
            run(&input, &spool, &report, true, &mut out)?;
            assert!(input.is_file());
            assert!(!spool.exists());
            assert!(suffix(&report, ".materials.zip").is_file());
            let bytes = fs::read(&report)?;
            let value = read_json(&bytes)?;
            assert_eq!(value["schema"], REPORT);
            let row = &value["modules"][0];
            assert!(row.get("information_registration_errors").is_none());
            assert_eq!(row["information_templates"]["records"], json!([{}]));
            let decl = &row["declarations"];
            assert!(decl[0].get("material_file").is_none());
            assert_eq!(
                decl[0]["type_sha256"],
                "sha256:e55faed5b4486ab2dd4cab41cdc938f428d284ca381ece5737538605ac805b34"
            );
            assert_eq!(
                decl[0]["statement_id"],
                "sha256:7726aa0b538aedd8f0b9c6f3a3a5bec7ffaa9efecd979fe92faf7c31db3b55b3"
            );
            assert_eq!(decl[0]["type_sha256"], decl[1]["type_sha256"]);
            assert_ne!(decl[0]["statement_id"], decl[1]["statement_id"]);
            let messages = String::from_utf8(out)?;
            let mut lines = messages.lines();
            assert_eq!(
                lines.next().unwrap(),
                format!(
                    "LEAN_REPORT_MATERIALS declarations=2 unique_bytes=3 report_bytes={}",
                    bytes.len()
                )
            );
            let timing = lines
                .next()
                .unwrap()
                .strip_prefix("LEAN_INSPECTOR_PROFILE compact_ns=")
                .unwrap();
            let (ns, rss) = timing.split_once(" max_process_rss_bytes=").unwrap();
            assert!(ns.parse::<u128>()? > 0 && rss.parse::<u64>()? > 0);
            assert!(lines.next().is_none());
            Ok(())
        }

        #[test]
        fn empty_report_has_no_profile_by_default() -> Result<()> {
            let dir = Stage::new(&std::env::temp_dir())?;
            let report = dir.0.join("nested/report");
            let input = dir.0.join("input");
            let spool = dir.0.join("spool");
            fs::create_dir(&spool)?;
            fs::write(
                &input,
                serde_json::to_vec(&json!({"schema":SPOOL,"modules":[]}))?,
            )?;
            let mut out = Vec::new();
            run(&input, &spool, &report, false, &mut out)?;
            assert_eq!(
                out,
                b"LEAN_REPORT_MATERIALS declarations=0 unique_bytes=0 report_bytes=59\n"
            );
            assert_eq!(
                fs::read(&report)?,
                b"{\"modules\": [], \"schema\": \"stratalint-raw-lean-report-v4\"}\n"
            );
            Ok(())
        }

        #[test]
        fn malformed_materials_leave_live_pair_and_spool_intact() -> Result<()> {
            let dir = Stage::new(&std::env::temp_dir())?;
            let input = dir.0.join("input");
            let spool = dir.0.join("spool");
            fs::create_dir(&spool)?;
            let report = dir.0.join("report");
            let zip = suffix(&report, ".materials.zip");
            fs::write(&report, b"old")?;
            fs::write(&zip, b"old zip")?;
            let name = "1.statement.gz";
            let row = module("A", &[name]);
            fs::write(
                &input,
                serde_json::to_vec(&json!({"schema":SPOOL,"modules":[row]}))?,
            )?;
            let mut truncated = gzip(b"test")?;
            truncated.pop();
            for (bytes, reason) in [
                (
                    gzip(&[0xf0, 0x9f])?,
                    "statement material spool is not strict UTF-8: 1.statement.gz",
                ),
                (b"bad".to_vec(), "Not a gzipped file (b'ba')"),
                (
                    truncated,
                    "Compressed file ended before the end-of-stream marker was reached",
                ),
            ] {
                fs::write(spool.join(name), &bytes)?;
                let mut out = Vec::new();
                let err = run(&input, &spool, &report, false, &mut out).unwrap_err();
                assert_eq!(err.to_string(), reason);
                assert!(out.is_empty());
                assert_eq!(fs::read(&report)?, b"old");
                assert_eq!(fs::read(&zip)?, b"old zip");
                assert_eq!(fs::read(spool.join(name))?, bytes);
                assert_eq!(fs::read_dir(&dir.0)?.count(), 4);
            }
            Ok(())
        }

        #[test]
        fn only_declared_regular_files_can_be_consumed_once() -> Result<()> {
            let root = Stage::new(&std::env::temp_dir())?;
            let spool = &root.0;
            let reason = |mut modules: Vec<Value>| {
                Materials::modules(spool, &mut modules)
                    .err()
                    .unwrap()
                    .to_string()
            };
            for name in [
                ".statement",
                "../0.statement",
                "1.statement.gz.gz",
                "00.statement\n",
            ] {
                assert_eq!(
                    reason(vec![module("A", &[name])]),
                    "statement material spool name is malformed"
                );
            }
            let name = "0.statement.gz";
            let a = module("A", &[name]);
            let b = module("B", &[name]);
            assert_eq!(
                reason(vec![a.clone()]),
                "statement material spool is missing: 0.statement.gz"
            );
            fs::write(spool.join(name), [])?;
            assert_eq!(
                reason(vec![a.clone(), b]),
                "statement material spool is reused: 0.statement.gz"
            );
            let mut rows = [a.clone()];
            assert_eq!(Materials::modules(spool, &mut rows)?.unique_bytes, 0);
            symlink(name, spool.join("1.statement"))?;
            symlink("missing", spool.join("2.statement"))?;
            assert_eq!(
                reason(vec![module("C", &["1.statement"])]),
                "statement material spool is not a regular file: 1.statement"
            );
            assert_eq!(
                reason(vec![a]),
                "Inspector material spool has unreferenced files: 1.statement, 2.statement"
            );
            Ok(())
        }

        #[test]
        fn module_order_and_evidence_checked_before_materials() -> Result<()> {
            let root = Stage::new(&std::env::temp_dir())?;
            let mut a = module("A", &[]);
            let mut b = module("B", &[]);
            a["utility_refutation"] = json!({"claim_gid":"a", "claim_source_path":"p",
                "claim_source_sha256":format!("sha256:{}", "a".repeat(64)),
                "result_gid":"b", "is_closed_negation":false});
            Materials::modules(&root.0, &mut [a.clone(), b.clone()])?;
            assert!(Materials::modules(&root.0, &mut [b.clone(), a.clone()]).is_err());
            a["utility_refutation"]["is_closed_negation"] = json!(0);
            assert!(Materials::modules(&root.0, &mut [a]).is_err());
            b["imports"] = json!(["A", "A"]);
            assert!(Materials::modules(&root.0, &mut [b]).is_err());
            Ok(())
        }

        #[test]
        fn second_pass_detects_same_length_replacement() -> Result<()> {
            let dir = Stage::new(&std::env::temp_dir())?;
            let name = "0.statement";
            let input = dir.0.join(name);
            fs::write(&input, "Nat")?;
            let materials = Materials::modules(&dir.0, &mut [module("A", &[name])])?;
            fs::write(&input, "Int")?;
            let err = materials.archive(&dir.0.join("materials.zip")).unwrap_err();
            assert_eq!(
                err.to_string(),
                "statement material changed during compaction"
            );
            assert_eq!(fs::read(&input)?, b"Int");
            Ok(())
        }

        #[test]
        fn failed_report_rename_leaves_published_zip() -> Result<()> {
            let dir = Stage::new(&std::env::temp_dir())?;
            let input = dir.0.join("input");
            let spool = dir.0.join("spool");
            fs::create_dir(&spool)?;
            let name = "0.statement";
            fs::write(spool.join(name), b"Nat")?;
            let report = dir.0.join("report");
            fs::create_dir(&report)?;
            let zip = suffix(&report, ".materials.zip");
            fs::write(&zip, b"prior")?;
            let row = module("A", &[name]);
            fs::write(
                &input,
                serde_json::to_vec(&json!({"schema":SPOOL,"modules":[row]}))?,
            )?;
            let mut out = Vec::new();
            assert!(run(&input, &spool, &report, false, &mut out).is_err());
            assert!(report.is_dir() && !spool.join(name).exists());
            assert_ne!(fs::read(&zip)?, b"prior");
            assert!(out.is_empty());
            Ok(())
        }
    }
}
