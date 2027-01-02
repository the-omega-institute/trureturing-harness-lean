//! Read and compose the Inspector's lean-report-root-facts-v1 bundles.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// Fact filenames use Lean identifiers. A physical shard name can also
// contain hyphens and leading digits, so its validator is not sufficient.
#[cfg(verus_keep_ghost)]
verus! {
    spec fn valid_at(name: Seq<u8>, i: int) -> bool {
        65 <= name[i] <= 90 || 97 <= name[i] <= 122 || name[i] == 95
            || (i > 0 && name[i - 1] != 46 &&
                (name[i] == 46 || name[i] == 39 || 48 <= name[i] <= 57))
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (name.len() > 0 && name@[name.len() as int - 1] != 46 &&
        forall|j:int| 0 <= j < name.len() ==> #[trigger] valid_at(name@, j)),
))]
fn fact_name(name: &[u8]) -> bool {
    if name.is_empty() || name[name.len() - 1] == ('.' as u8) {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= name.len(), name.len() > 0, name@[name.len() as int - 1] != 46,
            forall|j:int| 0 <= j < i ==> #[trigger] valid_at(name@, j),
        decreases name.len() - i,
    ))]
    while i < name.len() {
        let b = name[i];
        if !((('A' as u8) <= b && b <= ('Z' as u8))
            || (('a' as u8) <= b && b <= ('z' as u8))
            || b == ('_' as u8)
            || (i > 0
                && name[i - 1] != ('.' as u8)
                && (b == ('.' as u8)
                    || b == ('\'' as u8)
                    || (('0' as u8) <= b && b <= ('9' as u8)))))
        {
            #[cfg(verus_keep_ghost)]
            proof! { assert(!valid_at(name@, i as int)); }
            return false;
        }
        i += 1;
    }
    true
}

#[cfg(not(verus_keep_ghost))]
pub(super) use native::compose;
#[cfg(all(test, not(verus_keep_ghost)))]
use native::prepare;
#[cfg(not(verus_keep_ghost))]
pub(in crate::report_cache) use native::{fatal, read_fact};

#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::{
        composition, inspector_rows, observer_io,
        policy::report_digest,
        report_cache::reuse::{Names, Result},
        report_shard::InstallMask,
        unique_json,
    };
    use flate2::bufread::GzDecoder;
    use rustix::{
        fs::{self, AtFlags, FileType, Mode, OFlags},
        io::Errno,
    };
    use serde::{Deserialize, Serialize};
    use serde_json::{
        value::{to_raw_value, RawValue},
        Value,
    };
    use std::{
        collections::BTreeMap,
        fs::File,
        io::{self, BufRead, BufReader, BufWriter, Read},
        path::Path,
    };

    const SCHEMA: &str = "lean-report-root-facts-v1";
    const RAW: &str = "raw-lean-report.json";
    type Keys = BTreeMap<String, String>;
    type Graph = BTreeMap<String, Names>;
    type Rows = BTreeMap<String, Box<RawValue>>;

    // BadZipFile and a raw DEFLATE failure escape the local Inspector
    // read. A missing member or a packer's worker error allows setup.
    #[derive(Debug)]
    struct DamagedArchive(String);

    impl std::fmt::Display for DamagedArchive {
        fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            out.write_str(&self.0)
        }
    }

    impl std::error::Error for DamagedArchive {}

    pub(in crate::report_cache) fn fatal(error: &(dyn std::error::Error + 'static)) -> bool {
        error.is::<DamagedArchive>()
    }

    // flate2 reports both bad DEFLATE blocks and malformed gzip wrappers
    // as InvalidInput. Only a block error corresponds to a Python zlib.error.
    fn compressed_error(error: io::Error) -> Box<dyn std::error::Error> {
        if error.kind() == io::ErrorKind::InvalidInput
            && error.to_string() == "corrupt deflate stream"
        {
            return DamagedArchive(error.to_string()).into();
        }
        error.into()
    }

    fn zip_error(error: zip::result::ZipError) -> Box<dyn std::error::Error> {
        use zip::result::ZipError;
        match error {
            ZipError::FileNotFound => error.into(),
            ZipError::Io(ref cause) if cause.kind() != io::ErrorKind::UnexpectedEof => error.into(),
            _ => DamagedArchive(error.to_string()).into(),
        }
    }

    fn read_member(zip: &mut zip::ZipArchive<BufReader<File>>, name: &str) -> Result<Vec<u8>> {
        let mut content = Vec::new();
        if let Err(error) = zip
            .by_name(name)
            .map_err(zip_error)?
            .read_to_end(&mut content)
        {
            if error.kind() == io::ErrorKind::InvalidData {
                return Err(
                    DamagedArchive(format!("invalid Report ZIP member {name}: {error}")).into(),
                );
            }
            return Err(compressed_error(error));
        }
        Ok(content)
    }

    const FACTS: &str = "report-facts";
    const DIRECTORY: OFlags = OFlags::RDONLY
        .union(OFlags::DIRECTORY)
        .union(OFlags::NOFOLLOW)
        .union(OFlags::CLOEXEC);

    // Inspect each component relative to its open parent. Even a dangling
    // link is an error. Every subsequent open independently refuses links.
    fn kind(parent: &File, name: &str) -> Result<Option<FileType>> {
        let info = match fs::statat(parent, name, AtFlags::SYMLINK_NOFOLLOW) {
            Err(Errno::NOENT) => return Ok(None),
            other => other?,
        };
        match FileType::from_raw_mode(info.st_mode) {
            FileType::Symlink => Err(format!("unsafe Inspector link: {name}").into()),
            kind => Ok(Some(kind)),
        }
    }

    fn directory(parent: &File, name: &str) -> Result<Option<File>> {
        match fs::openat(parent, name, DIRECTORY, Mode::empty()) {
            Err(Errno::NOENT) => Ok(None),
            other => Ok(Some(other?.into())),
        }
    }

    fn inspector(root: &Path) -> Result<Option<File>> {
        let mut dir = File::from(fs::open(root, DIRECTORY, Mode::empty())?);
        for part in [".lake", "build", "lean-inspector"] {
            let Some(child) = directory(&dir, part)? else {
                return Ok(None);
            };
            dir = child;
        }
        Ok(Some(dir))
    }

    struct Store {
        inspector: Option<File>,
        keys: Keys,
        parents: Graph,
    }

    pub(in crate::report_cache) fn read_fact(
        root: &Path,
        name: &str,
        key: &str,
    ) -> Result<Option<Value>> {
        let store = Store {
            inspector: inspector(root)?,
            keys: Keys::from([(name.into(), key.into())]),
            parents: Graph::new(),
        };
        Ok(store.read(name)?.map(|bundle| bundle.decoded))
    }

    struct Bundle {
        decoded: Value,
        // Inspector template records may contain integers wider than u64.
        // Keep their original tokens when carrying facts across generations.
        exact: Option<Box<RawValue>>,
    }

    #[derive(Deserialize)]
    struct ExactRows {
        facts: Rows,
    }

    impl Bundle {
        fn merge(self, rows: &mut Rows, hashes: &mut Keys) -> Result<()> {
            let mut exact = self
                .exact
                .as_ref()
                .map(|raw| serde_json::from_str::<ExactRows>(raw.get()))
                .transpose()?;
            let entries = self.decoded["facts"]
                .as_object()
                .ok_or("missing Report facts")?;
            for (name, row) in entries {
                let sha = row["origin"]["report_sha256"]
                    .as_str()
                    .ok_or("missing Report origin")?;
                if let Some(previous) = hashes.get(name) {
                    if previous != sha {
                        return Err(format!("cached report inputs disagree on {name}").into());
                    }
                    continue;
                }
                let wire = match &mut exact {
                    None => to_raw_value(row)?,
                    Some(bundle) => bundle
                        .facts
                        .remove(name)
                        .ok_or("missing exact Report fact")?,
                };
                hashes.insert(name.clone(), sha.to_owned());
                rows.insert(name.clone(), wire);
            }
            Ok(())
        }
    }

    #[derive(Serialize)]
    struct Compact {
        axioms: Vec<Value>,
        declarations: Vec<[Value; 7]>,
        header: Rows,
        origin: Value,
    }

    // The publisher supplies a sorted, compact document with exact number
    // tokens. Inspector provenance uses spaces and UTF-16 surrogate escapes.
    fn canonical_exact(row: &RawValue) -> Result<Vec<u8>> {
        let mut out = br#"{"modules": ["#.to_vec();
        let mut rest = row.get().as_bytes();
        while let Some((&first, tail)) = rest.split_first() {
            match first {
                b'"' => {
                    let mut strings =
                        serde_json::Deserializer::from_slice(rest).into_iter::<String>();
                    let text = strings.next().ok_or("missing Report string")??;
                    inspector_rows::encode(&Value::String(text), &[], &mut out)?;
                    rest = &rest[strings.byte_offset()..];
                }
                b'-' | b'0'..=b'9' => {
                    let mut tokens =
                        serde_json::Deserializer::from_slice(rest).into_iter::<&RawValue>();
                    let token = tokens.next().ok_or("missing Report number")??.get();
                    if token.contains(['.', 'e', 'E']) {
                        let number: f64 = token.parse()?;
                        if !number.is_finite() {
                            return Err("nonfinite Report number".into());
                        }
                        inspector_rows::encode(&Value::from(number), &[], &mut out)?;
                    } else if token.trim_start_matches('-').len() > 4300 {
                        return Err("Report integer exceeds digit limit".into());
                    } else {
                        out.extend_from_slice(if token == "-0" {
                            b"0"
                        } else {
                            token.as_bytes()
                        });
                    }
                    rest = &rest[tokens.byte_offset()..];
                }
                _ => {
                    out.push(first);
                    if first == b',' || first == b':' {
                        out.push(b' ');
                    }
                    rest = tail;
                }
            }
        }
        out.extend_from_slice(b"], \"schema\": \"stratalint-raw-lean-report-v4\"}\n");
        Ok(out)
    }

    // Local composition checks the module keys and origin. The stricter
    // publication checks on declaration order belong to the archive reader.
    fn local_row(raw: &[u8]) -> Result<(Vec<u8>, Value, Rows)> {
        let (mut report, exact) = unique_json::owner_document(raw)?;
        if report["schema"] != "stratalint-raw-lean-report-v4"
            || !report["modules"]
                .as_array()
                .is_some_and(|items| items.len() == 1)
        {
            return Err("invalid module report".into());
        }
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
        let count = optional
            .iter()
            .filter(|name| row.get(**name).is_some())
            .count();
        if !row.as_object().is_some_and(|fields| {
            fields.len() == required.len() + count
                && required.iter().all(|name| fields.contains_key(*name))
        }) {
            return Err("module has unexpected fields".into());
        }
        let (canonical, mut header) = if let Some(exact) = exact {
            #[derive(Deserialize)]
            struct Report {
                modules: [Box<RawValue>; 1],
            }
            let [module] = serde_json::from_str::<Report>(exact.get())?.modules;
            (
                canonical_exact(&module)?,
                serde_json::from_str::<Rows>(module.get())?,
            )
        } else {
            report
                .as_object_mut()
                .ok_or("invalid module report")?
                .retain(|key, _| key == "modules" || key == "schema");
            (
                inspector_rows::canonical_bytes(&mut report, &[])?,
                Rows::new(),
            )
        };
        header.remove("declarations");
        Ok((canonical, report["modules"][0].take(), header))
    }

    fn own_fact(file: File, name: &str) -> Result<Box<RawValue>> {
        let mut zip = zip::ZipArchive::new(BufReader::new(file)).map_err(zip_error)?;
        let raw = read_member(&mut zip, RAW)?;
        let provenance = read_member(&mut zip, "raw-lean-report.json.provenance.json")?;
        let origin = unique_json::decode(&provenance)?;
        // The Inspector binds canonical JSON, not ZIP member formatting.
        // Its reader keeps arbitrary-width canonical template numbers exact.
        let normalized;
        let (canonical, mut row, mut header) = match inspector_rows::validated_row(&raw) {
            Ok((row, template)) => {
                let mut header = Rows::new();
                if let Some(bytes) = template {
                    let (decoded, exact) = unique_json::owner_document(bytes)?;
                    header.insert(
                        "information_templates".into(),
                        match exact {
                            Some(value) => value,
                            None => to_raw_value(&decoded)?,
                        },
                    );
                }
                (&raw, row, header)
            }
            Err(_) => {
                let (canonical, row, header) = local_row(&raw)?;
                normalized = canonical;
                (&normalized, row, header)
            }
        };
        if row["module"] != name {
            return Err(format!("module report differs from requested facts: {name}").into());
        }
        inspector_rows::check_origin(&origin, &row["module"], canonical)
            .map_err(|_| "invalid or incompatible module production origin")?;
        let Value::Array(items) = row["declarations"].take() else {
            return Err("missing Report declarations".into());
        };
        for (key, value) in row.as_object().ok_or("missing Report module")? {
            if key != "declarations" && !header.contains_key(key) {
                header.insert(key.clone(), to_raw_value(value)?);
            }
        }
        // Assign an axiom index on first use, in declaration order.
        let mut indices = BTreeMap::new();
        let mut axioms = Vec::new();
        let mut declarations = Vec::with_capacity(items.len());
        for mut item in items {
            for field in [
                "name",
                "name_key",
                "kind",
                "include_in_statement",
                "axioms",
                "statement_id",
                "type_sha256",
            ] {
                if item.get(field).is_none() {
                    return Err("missing Report declaration field".into());
                }
            }
            let values = item["axioms"].take();
            let strings = Vec::<String>::deserialize(&values)?;
            let index = indices.entry(strings).or_insert_with(|| {
                axioms.push(values);
                axioms.len() - 1
            });
            declarations.push([
                item["name"].take(),
                item["name_key"].take(),
                item["kind"].take(),
                item["include_in_statement"].take(),
                Value::from(*index),
                item["statement_id"].take(),
                item["type_sha256"].take(),
            ]);
        }
        Ok(to_raw_value(&Compact {
            axioms,
            declarations,
            header,
            origin,
        })?)
    }

    #[derive(Serialize)]
    struct Output<'a> {
        facts: Rows,
        input: &'a str,
        module: &'a str,
        schema: &'static str,
    }

    impl Store {
        fn input(&self, area: &str, name: &str) -> Result<Option<File>> {
            let Some(inspector) = &self.inspector else {
                return Ok(None);
            };
            // ZIP selection skips non-files and tries report-candidates.
            // An existing fact must always be a readable regular file.
            if area != FACTS && kind(inspector, area)? != Some(FileType::Directory) {
                return Ok(None);
            }
            let Some(dir) = directory(inspector, area)? else {
                return Ok(None);
            };
            match kind(&dir, name)? {
                Some(FileType::RegularFile) => {}
                None => return Ok(None),
                _ if area != FACTS => return Ok(None),
                _ => return Err(format!("invalid Report facts file: {name}").into()),
            }
            let flags = OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::CLOEXEC | OFlags::NONBLOCK;
            let file = match fs::openat(&dir, name, flags, Mode::empty()) {
                Err(Errno::NOENT) => return Ok(None),
                other => File::from(other?),
            };
            if !file.metadata()?.is_file() {
                return Err(format!("expected a regular Inspector input: {area}/{name}").into());
            }
            Ok(Some(file))
        }

        fn archive(&self, name: &str) -> Result<Option<File>> {
            let zip = format!("{name}.zip");
            for area in ["modules", "report-candidates"] {
                if let Some(file) = self.input(area, &zip)? {
                    return Ok(Some(file));
                }
            }
            Ok(None)
        }

        fn address(&self, name: &str) -> Result<(String, &str)> {
            if !super::fact_name(name.as_bytes()) {
                return Err("invalid report fact module".into());
            }
            let key = self
                .keys
                .get(name)
                .filter(|k| report_digest(k.as_bytes()))
                .ok_or("invalid report fact input")?;
            Ok((format!("{name}.json.gz"), key))
        }

        fn read(&self, name: &str) -> Result<Option<Bundle>> {
            let (path, key) = self.address(name)?;
            let Some(file) = self.input(FACTS, &path)? else {
                return Ok(None);
            };
            // gzip.open accepts padding between members and after the
            // final trailer. Check every member including its CRC and size.
            let mut input = BufReader::new(file);
            let mut data = Vec::new();
            loop {
                GzDecoder::new(&mut input)
                    .read_to_end(&mut data)
                    .map_err(compressed_error)?;
                while input.fill_buf()?.first() == Some(&0) {
                    let padding = input.fill_buf()?.iter().take_while(|b| **b == 0).count();
                    input.consume(padding);
                }
                if input.fill_buf()?.is_empty() {
                    break;
                }
            }
            // Fact bundles are UTF-8 text. The ZIP reader's byte-order
            // detection is reserved for the JSON byte strings in a Report.
            let text = std::str::from_utf8(&data)?;
            if text.starts_with('\u{feff}') || text.contains('\0') {
                return Err("expected UTF-8 Report fact text".into());
            }
            let (decoded, exact) = unique_json::owner_document(text.as_bytes())?;
            for (field, value) in [("schema", SCHEMA), ("input", key), ("module", name)] {
                if decoded.get(field).ok_or("missing Report fact metadata")? != value {
                    return Ok(None);
                }
            }
            if decoded["facts"].get(name).is_none() {
                return Err(format!("missing report root facts: {name}").into());
            }
            Ok(Some(Bundle { decoded, exact }))
        }

        // Keep creation, replacement and cleanup on the same directory
        // descriptor. A renamed parent must never redirect a pending write.
        fn publish(&self, name: &str, output: &Output<'_>) -> Result<()> {
            let base = self
                .inspector
                .as_ref()
                .ok_or("missing Inspector directory")?;
            match fs::mkdirat(base, FACTS, Mode::from_raw_mode(0o777)) {
                Ok(()) | Err(Errno::EXIST) => {}
                Err(error) => return Err(error.into()),
            }
            let parent = directory(base, FACTS)?.ok_or("missing Report facts directory")?;
            let mask = InstallMask::block()?;
            let temp = format!(".facts-{}", uuid::Uuid::new_v4());
            let flags = OFlags::WRONLY | OFlags::CREATE | OFlags::EXCL | OFlags::CLOEXEC;
            let mut pending = File::from(fs::openat(
                &parent,
                temp.as_str(),
                flags,
                Mode::from_raw_mode(0o600),
            )?);
            let result = (|| -> Result<()> {
                let mut gzip = crate::gzip::Encoder::new(BufWriter::new(&mut pending), 1)?;
                serde_json::to_writer(&mut gzip, output)?;
                gzip.finish()?;
                observer_io::close_file(pending)?;
                if !matches!(kind(&parent, name)?, None | Some(FileType::RegularFile)) {
                    return Err("unsafe Report facts destination".into());
                }
                mask.check()?;
                fs::renameat(&parent, temp.as_str(), &parent, name)?;
                Ok(())
            })();
            if result.is_err() {
                match fs::unlinkat(&parent, temp.as_str(), AtFlags::empty()) {
                    Ok(()) | Err(Errno::NOENT) => {}
                    Err(error) => return Err(error.into()),
                }
            }
            result
        }

        fn compose(&self, name: &str) -> Result<bool> {
            let (path, input) = self.address(name)?;
            let deps = self
                .parents
                .get(name)
                .ok_or("missing Report fact parents")?;
            let mut facts = Rows::new();
            let mut hashes = Keys::new();
            for dep in deps {
                let Some(bundle) = self.read(dep)? else {
                    return Ok(false);
                };
                bundle.merge(&mut facts, &mut hashes)?;
            }
            if facts.contains_key(name) {
                return Err(format!("cycle in report facts: {name}").into());
            }
            let Some(archive) = self.archive(name)? else {
                return Ok(false);
            };
            facts.insert(name.to_owned(), own_fact(archive, name)?);
            let output = Output {
                facts,
                input,
                module: name,
                schema: SCHEMA,
            };
            self.publish(&path, &output)?;
            Ok(true)
        }
    }

    #[cfg(test)]
    pub(in crate::report_cache::reuse_units) fn prepare(
        root: &Path,
        pending: &Names,
        graph: &Value,
        restored: &Names,
    ) -> Result<Names> {
        compose(root, pending, graph, &mut restored.clone(), None)
    }

    pub(in crate::report_cache::reuse_units) fn compose(
        root: &Path,
        pending: &Names,
        graph: &Value,
        restored: &mut Names,
        mut recover: Option<&mut super::super::Restore<'_>>,
    ) -> Result<Names> {
        let (keys, parents) = <(Keys, Graph)>::deserialize(graph)?;
        let store = Store {
            inspector: inspector(root)?,
            keys,
            parents,
        };
        composition::compose(
            pending,
            &store.parents,
            restored.clone(),
            recover.is_some(),
            recover.is_some(),
            |op, names| {
                if matches!(op, "parents" | "raw") {
                    let found = recover.as_mut().ok_or("unexpected parent Report request")?(
                        op == "parents",
                        names,
                    )?;
                    restored.extend(found.iter().cloned());
                    return Ok(found);
                }
                let mut ready = Names::new();
                for name in names {
                    let hit = match op {
                        "available" => store.read(name)?.is_some(),
                        "compose" => store.compose(name)?,
                        _ => return Err("non-local Report fact operation".into()),
                    };
                    if hit {
                        ready.insert(name.clone());
                    }
                }
                Ok(ready)
            },
        )
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::{fact_name, fatal, prepare};
    use crate::{
        inspector_rows,
        report_cache::reuse::{Names, Result},
    };
    use flate2::{read::GzDecoder, Compression, GzBuilder};
    use serde_json::{json, Value};
    use sha2::{Digest, Sha256};
    use std::{
        fs::{self, File},
        io::{Read, Write},
        path::{Path, PathBuf},
    };
    use zip::{write::SimpleFileOptions, ZipWriter};

    const BASE: &str = ".lake/build/lean-inspector";
    const WIDE: &str = "18446744073709551616987654321";

    fn file(root: &Path, name: &str) -> PathBuf {
        root.join(BASE).join(format!("report-facts/{name}.json.gz"))
    }

    fn bundle(root: &Path, name: &str, key: &str, rows: Value) -> Result<()> {
        let path = file(root, name);
        fs::create_dir_all(path.parent().unwrap())?;
        let mut out = GzBuilder::new().write(File::create(path)?, Compression::fast());
        serde_json::to_writer(
            &mut out,
            &json!({
                "schema":"lean-report-root-facts-v1","module":name,"input":key,"facts":rows
            }),
        )?;
        out.finish()?;
        Ok(())
    }

    enum Encoding {
        Canonical,
        BadOrigin,
        Compact,
        CompactWide,
        Unsorted,
        MissingIdentity,
    }

    fn archive(root: &Path, folder: &str, name: &str, encoding: Encoding) -> Result<PathBuf> {
        let directory = root.join(BASE).join(folder);
        fs::create_dir_all(&directory)?;
        let path = directory.join(format!("{name}.zip"));
        let sha = format!("sha256:{}", "e".repeat(64));
        let declarations = ["alpha","bar","baz"].map(|n| json!({
            "name":n, "name_key":format!("{name}.{n}"),"kind":"theorem","include_in_statement":true,
            "axioms":if n == "bar" {vec![]} else {vec!["propext"]},
            "statement_id":sha,"type_sha256":sha
        }));
        let mut report = json!({
            "schema":"stratalint-raw-lean-report-v4",
            "modules":[{"module":name,"imports":[],"declarations":declarations,
                "source_path":format!("{name}.lean"),"source_sha256":sha,
                "information_templates":{"schema_version":1,"records":[42],"inventory":[],"registered":[]}
            }]
        });
        if matches!(encoding, Encoding::Unsorted) {
            report["modules"][0]["imports"] = json!(["Z", "A"]);
        }
        if matches!(encoding, Encoding::MissingIdentity) {
            report["modules"][0]["declarations"][0]
                .as_object_mut()
                .unwrap()
                .remove("name_key");
        }
        let mut raw = String::from_utf8(inspector_rows::canonical_bytes(&mut report, &[])?)?;
        if !matches!(encoding, Encoding::Compact) {
            raw = raw.replace("[42]", &format!("[{WIDE}]"));
        }
        let digest = if matches!(encoding, Encoding::BadOrigin) {
            "1".repeat(64)
        } else {
            format!("{:x}", Sha256::digest(raw.as_bytes()))
        };
        let origin = json!({
            "module":name,"report_sha256":digest,
            "producer_sources_sha256":"a".repeat(64),"inspector_executable_sha256":"b".repeat(64),
            "input_projection":{"module":name,"schema":"stratalint-judge-input-projection-v1","inputs":[]}
        });
        if matches!(encoding, Encoding::Compact) {
            raw = report.to_string();
        } else if matches!(encoding, Encoding::CompactWide) {
            raw = report.to_string().replace("[42]", &format!("[{WIDE}]"));
        }
        let mut zip = ZipWriter::new(File::create(&path)?);
        for (suffix, bytes) in [
            ("", raw.as_bytes()),
            (".provenance.json", origin.to_string().as_bytes()),
        ] {
            zip.start_file(
                format!("raw-lean-report.json{suffix}"),
                SimpleFileOptions::default().compression_method(zip::CompressionMethod::Stored),
            )?;
            zip.write_all(bytes)?;
        }
        zip.finish()?;
        Ok(path)
    }

    #[test]
    fn cold_external_parent_preserves_local_facts_until_recovery_and_warm_root_stops_descent(
    ) -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = dir.path();
        let (a, b, c) = ("a".repeat(64), "b".repeat(64), "c".repeat(64));
        let plan = json!([{"A":a,"B":b,"Other":c},{"A":["B","Other"],"B":[]}]);
        let raw = Names::from(["A".into(), "B".into()]);
        let parent = archive(root, "report-candidates", "B", Encoding::Canonical)?;
        archive(root, "modules", "A", Encoding::Canonical)?;
        archive(root, "report-candidates", "A", Encoding::BadOrigin)?;
        // A stale address is a miss, even if its files are complete.
        bundle(
            root,
            "Other",
            &a,
            json!({"Other":{"origin":{"report_sha256":c}}}),
        )?;
        assert_eq!(prepare(root, &raw, &plan, &raw)?, Names::from(["B".into()]));
        let warmed = fs::read(file(root, "B"))?;
        assert!(!file(root, "A").exists());
        fs::remove_file(parent)?;
        bundle(
            root,
            "Other",
            &c,
            json!({"Other":{"origin":{"report_sha256":c}}}),
        )?;
        assert_eq!(
            prepare(root, &raw, &plan, &raw)?,
            Names::from(["A".into(), "B".into(), "Other".into()])
        );
        assert_eq!(fs::read(file(root, "B"))?, warmed);
        let mut text = String::new();
        GzDecoder::new(File::open(file(root, "A"))?).read_to_string(&mut text)?;
        assert_eq!(text.matches(WIDE).count(), 2);
        let output: Value = serde_json::from_str(&text)?;
        assert_eq!(output["input"], a);
        assert_eq!(output["module"], "A");
        assert_eq!(output["schema"], "lean-report-root-facts-v1");
        assert_eq!(output["facts"]["Other"]["origin"]["report_sha256"], c);
        let inherited = &output["facts"]["B"];
        assert_eq!(inherited["header"]["module"], "B");
        assert!(inherited["header"].get("declarations").is_none());
        assert_eq!(inherited["axioms"], json!([["propext"], []]));
        assert_eq!(inherited["declarations"][0][0], "alpha");
        assert_eq!(inherited["declarations"][0][4], 0);
        assert_eq!(inherited["declarations"][1][4], 1);
        assert_eq!(inherited["declarations"][2][4], 0);
        fs::write(file(root, "Other"), b"bad gzip")?;
        let roots = Names::from(["A".into()]);
        assert_eq!(prepare(root, &roots, &plan, &raw)?, roots);
        Ok(())
    }

    #[test]
    fn conflicting_parent_origins_cycles_and_missing_roots_never_replace_an_existing_fact(
    ) -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = dir.path();
        let (a, b, c) = ("a".repeat(64), "b".repeat(64), "c".repeat(64));
        let graph = json!([{"A":a,"B":b,"C":c},{"A":["B","C"]}]);
        let roots = Names::from(["A".into()]);
        bundle(root, "A", &b, json!({}))?;
        let before = fs::read(file(root, "A"))?;
        let row = |sha: &str| json!({"origin":{"report_sha256":sha}});
        bundle(root, "B", &b, json!({"B":row(&b),"Z":row(&b)}))?;
        for (rows, error) in [
            (
                json!({"C":row(&c),"Z":row(&c)}),
                "cached report inputs disagree on Z",
            ),
            (json!({"C":row(&c),"A":row(&a)}), "cycle in report facts: A"),
            (json!({}), "missing report root facts: C"),
        ] {
            bundle(root, "C", &c, rows)?;
            assert_eq!(
                prepare(root, &roots, &graph, &roots)
                    .unwrap_err()
                    .to_string(),
                error
            );
            assert_eq!(fs::read(file(root, "A"))?, before);
        }
        let cycle = json!([{"A":a,"B":a},{"A":["B"],"B":["A"]}]);
        assert_eq!(
            prepare(root, &roots, &cycle, &roots)
                .unwrap_err()
                .to_string(),
            "cycle in report composition"
        );
        Ok(())
    }

    #[test]
    fn distinguishes_missing_bad_origin_corrupt_zip_and_successful_repair() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = dir.path();
        let graph = json!([{"A":"a".repeat(64)},{"A":[]}]);
        let roots = Names::from(["A".into()]);
        let run = || prepare(root, &roots, &graph, &roots);
        assert!(run()?.is_empty());
        let path = archive(root, "modules", "A", Encoding::BadOrigin)?;
        let bad = run().unwrap_err();
        assert!(!fatal(&*bad));
        assert_eq!(
            bad.to_string(),
            "invalid or incompatible module production origin"
        );
        fs::write(&path, b"bad zip")?;
        let damaged = run().unwrap_err();
        assert!(fatal(&*damaged), "{damaged}");
        ZipWriter::new(File::create(&path)?).finish()?;
        assert!(!fatal(&*run().unwrap_err()));
        assert!(!file(root, "A").exists());
        archive(root, "modules", "A", Encoding::Canonical)?;
        assert_eq!(run()?, roots);
        let mut data = fs::read(file(root, "A"))?;
        data.pop();
        fs::write(file(root, "A"), data)?;
        let truncated = run().unwrap_err();
        assert!(!fatal(&*truncated));
        Ok(())
    }

    #[test]
    fn equivalent_json_uses_the_inspectors_canonical_hash() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = dir.path();
        let graph = json!([{"Reformatted":"c".repeat(64)},{"Reformatted":[]}]);
        let roots = Names::from(["Reformatted".into()]);
        archive(root, "modules", "Reformatted", Encoding::Compact)?;
        assert_eq!(prepare(root, &roots, &graph, &roots)?, roots);
        Ok(())
    }

    #[test]
    fn compact_wide_templates_keep_the_original_number_and_canonical_digest() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = dir.path();
        let graph = json!([{"A":"a".repeat(64)},{"A":[]}]);
        let names = Names::from(["A".into()]);
        let compose = |encoding| -> Result<Vec<u8>> {
            archive(root, "modules", "A", encoding)?;
            assert_eq!(prepare(root, &names, &graph, &names)?, names);
            let bytes = fs::read(file(root, "A"))?;
            fs::remove_file(file(root, "A"))?;
            Ok(bytes)
        };
        let canonical = compose(Encoding::Canonical)?;
        assert_eq!(compose(Encoding::CompactWide)?, canonical);
        let mut text = String::new();
        GzDecoder::new(canonical.as_slice()).read_to_string(&mut text)?;
        assert!(text.contains(WIDE));
        Ok(())
    }

    #[test]
    fn local_composition_keeps_bound_import_order_but_requires_declaration_fields() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = dir.path();
        let graph = json!([{"A":"a".repeat(64)},{"A":[]}]);
        let names = Names::from(["A".into()]);
        archive(root, "modules", "A", Encoding::MissingIdentity)?;
        assert!(prepare(root, &names, &graph, &names).is_err());
        assert!(!file(root, "A").exists());
        archive(root, "modules", "A", Encoding::Unsorted)?;
        assert_eq!(prepare(root, &names, &graph, &names)?, names);
        let input = GzDecoder::new(File::open(file(root, "A"))?);
        let result: Value = serde_json::from_reader(input)?;
        assert_eq!(result["facts"]["A"]["header"]["imports"], json!(["Z", "A"]));
        Ok(())
    }

    #[test]
    fn padding_between_or_after_gzip_members_does_not_mask_trailer_damage() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = dir.path();
        let graph = json!([{"A":"a".repeat(64)},{"A":[]}]);
        let names = Names::from(["A".into()]);
        let load = || prepare(root, &names, &graph, &Names::new());
        let original = json!({"module":"A","schema":"lean-report-root-facts-v1",
            "input":"a".repeat(64),"facts":{"A":{"header":"Ω"}}})
        .to_string();
        let cut = original.find('Ω').unwrap() + 1;
        let mut data = Vec::new();
        for part in [&original.as_bytes()[..cut], &original.as_bytes()[cut..]] {
            let mut member = GzBuilder::new().write(&mut data, Compression::fast());
            member.write_all(part)?;
            member.finish()?;
            data.extend([0; 27]);
        }
        let path = file(root, "A");
        fs::create_dir_all(path.parent().unwrap())?;
        fs::write(&path, &data)?;
        assert_eq!(load()?, names);
        assert_eq!(fs::read(&path)?, data);
        data.push(1);
        fs::write(&path, &data)?;
        assert!(load().is_err());
        data.pop();
        let crc = data.len() - 27 - 8;
        data[crc] ^= 1;
        fs::write(&path, &data)?;
        assert!(load().is_err());
        Ok(())
    }

    #[test]
    fn reject_non_text_encodings_and_distinguish_gzip_wrappers_from_deflate_errors() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let root = dir.path();
        let names = Names::from(["A".into()]);
        let graph = json!([{"A":"a".repeat(64)},{"A":[]}]);
        let bad = || prepare(root, &names, &graph, &Names::new()).unwrap_err();
        let path = file(root, "A");
        fs::create_dir_all(path.parent().unwrap())?;
        let text = json!({"module":"A","schema":"lean-report-root-facts-v1",
            "input":"a".repeat(64),"facts":{"A":{}}})
        .to_string();
        for bytes in [
            format!("\u{feff}{text}").into_bytes(),
            text.encode_utf16().flat_map(u16::to_le_bytes).collect(),
        ] {
            let mut out = GzBuilder::new().write(File::create(&path)?, Compression::fast());
            out.write_all(&bytes)?;
            out.finish()?;
            assert!(!fatal(&*bad()));
        }
        fs::write(&path, b"broken header")?;
        assert!(!fatal(&*bad()));
        // A final DEFLATE block with reserved type 3.
        fs::write(&path, [0x1f, 0x8b, 8, 0, 0, 0, 0, 0, 4, 255, 7])?;
        assert!(fatal(&*bad()));
        Ok(())
    }

    #[test]
    fn linked_fact_directory_and_leaf_cannot_supply_or_receive_facts() -> Result<()> {
        use std::os::unix::fs::symlink;
        let workspace = tempfile::tempdir()?;
        let outside = tempfile::tempdir()?;
        let root = workspace.path();
        let names = Names::from(["A".into()]);
        let key = "a".repeat(64);
        let graph = json!([{"A":key},{"A":[]}]);
        let run = || prepare(root, &names, &graph, &names);
        archive(root, "modules", "A", Encoding::Canonical)?;
        let path = file(root, "A");
        let parent = path.parent().unwrap();
        symlink(outside.path(), parent)?;
        let result = run();
        assert!(outside.path().read_dir()?.next().is_none());
        assert!(!fatal(&*result.unwrap_err()));
        fs::remove_file(parent)?;

        fs::create_dir(parent)?;
        let target = file(outside.path(), "A");
        symlink(&target, &path)?;
        assert!(run().is_err());
        assert!(path.is_symlink() && !target.exists());
        bundle(outside.path(), "A", &key, json!({"A":{}}))?;
        let bytes = fs::read(&target)?;
        assert!(run().is_err());
        assert!(path.is_symlink());
        fs::remove_file(&path)?;
        assert_eq!(run()?, names);
        assert_eq!(fs::read(target)?, bytes);
        assert_eq!(parent.read_dir()?.count(), 1);
        Ok(())
    }

    #[test]
    fn inspector_ancestors_and_both_archive_locations_reject_links() -> Result<()> {
        use std::os::unix::fs::symlink;
        let names = Names::from(["A".into()]);
        let graph = json!([{"A":"a".repeat(64)},{"A":[]}]);
        for relative in [
            ".lake",
            ".lake/build",
            BASE,
            "modules",
            "modules/A.zip",
            "report-candidates",
            "report-candidates/A.zip",
        ] {
            let workspace = tempfile::tempdir()?;
            let outside = tempfile::tempdir()?;
            let root = workspace.path();
            let target = outside.path().join("moved");
            let link = if relative.starts_with(".lake") {
                root.join(relative)
            } else {
                root.join(BASE).join(relative)
            };
            archive(root, "report-candidates", "A", Encoding::Canonical)?;
            if !relative.starts_with("report-candidates") {
                archive(root, "modules", "A", Encoding::Canonical)?;
            }
            let run = || prepare(root, &names, &graph, &names);
            fs::rename(&link, &target)?;
            symlink(&target, &link)?;
            let result = run();
            assert!(!file(root, "A").exists(), "{relative}");
            assert!(!fatal(&*result.unwrap_err()), "{relative}");
            fs::remove_file(&link)?;
            fs::rename(&target, &link)?;
            assert_eq!(run()?, names, "{relative}");
        }
        Ok(())
    }

    #[test]
    fn ordinary_non_files_still_allow_candidate_selection() -> Result<()> {
        let workspace = tempfile::tempdir()?;
        let root = workspace.path();
        let names = Names::from(["A".into()]);
        let graph = json!([{"A":"a".repeat(64)},{"A":[]}]);
        let run = || prepare(root, &names, &graph, &names);
        archive(root, "report-candidates", "A", Encoding::Canonical)?;
        let modules = root.join(BASE).join("modules");
        fs::write(&modules, b"")?;
        assert_eq!(run()?, names);
        fs::remove_file(modules.as_path())?;
        fs::remove_file(file(root, "A"))?;
        fs::create_dir_all(modules.join("A.zip"))?;
        assert_eq!(run()?, names);
        Ok(())
    }

    #[test]
    fn fact_paths_require_a_lean_module_name() {
        for n in ["D5.A", "_", "_foo.B'2"] {
            assert!(fact_name(n.as_bytes()));
        }
        for n in [
            "", "D5.", ".Root", "X..Y", "1", "X.1", "X.'", "A-B", "A/B", "../A",
        ] {
            assert!(!fact_name(n.as_bytes()));
        }
    }
}
