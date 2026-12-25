//! Lake member requests and the Report-only branch of lean_module_shards.pack_shard.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// Every key is a compiler input. A later input-only occurrence must not
// demote a requested report, regardless of the caller's iteration order.
#[cfg_attr(verus_keep_ghost, verus_spec(report => ensures
    report == (requested || prior == Some(true)),
))]
fn report_member(prior: Option<bool>, requested: bool) -> bool {
    requested || matches!(prior, Some(true))
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid == (!unsafe_path && regular),
))]
fn available(unsafe_path: bool, regular: bool) -> bool {
    !unsafe_path && regular
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid == (device && inode && length && modified && changed),
))]
fn unchanged(device: bool, inode: bool, length: bool, modified: bool, changed: bool) -> bool {
    device && inode && length && modified && changed
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid == (archive && hash && trace),
))]
fn complete(archive: bool, hash: bool, trace: bool) -> bool {
    archive && hash && trace
}

#[cfg_attr(verus_keep_ghost, verus_spec(send => ensures
    send == (requested && has_errno),
))]
fn send_os_error(requested: bool, has_errno: bool) -> bool {
    requested && has_errno
}

#[cfg_attr(verus_keep_ghost, verus_spec(send => ensures
    send == (requested && decode_failed),
))]
fn send_trace_error(requested: bool, decode_failed: bool) -> bool {
    requested && decode_failed
}

#[cfg_attr(verus_keep_ghost, verus_spec(send => ensures
    send == (requested && known_cause),
))]
fn send_zip_error(requested: bool, known_cause: bool) -> bool {
    requested && known_cause
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::{available, complete, unchanged};
    use crate::checkpoint_archive::runtime::{pad, write_header};
    use crate::inspector_prepare::runtime::FileError;
    use crate::module_promotion::runtime::Scratch;
    use crate::report_shard_projection::runtime::publication_evidence;
    use crate::report_shard_verify::runtime::{TraceDecode, ZipDecode, verify_report};
    use flate2::{Compression, GzBuilder};
    use serde::{Deserialize, Serialize};
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::collections::{BTreeMap, BTreeSet, HashSet};
    use std::fs::{self, File, Metadata};
    use std::io::{self, Read, Seek, Write};
    use std::os::unix::fs::MetadataExt;
    use std::path::{Path, PathBuf};
    use std::process::{Command, Stdio};

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    #[derive(Deserialize)]
    pub(crate) struct Request {
        root: PathBuf,
        modules: BTreeMap<String, Value>,
        members: Vec<String>,
        output: PathBuf,
        fingerprint: String,
        #[serde(default)]
        report_facts: BTreeSet<String>,
        assembly: Option<Value>,
        worker_os_errors: Option<Value>,
        worker_trace_errors: Option<Value>,
        worker_zip_errors: Option<Value>,
    }

    fn os_error(requested: bool, error: &(dyn std::error::Error + 'static)) -> Option<Value> {
        let (io, filename, filename2) = if let Some(f) = error.downcast_ref::<FileError>() {
            (&f.error, f.path.as_ref(), f.target.as_ref())
        } else {
            (error.downcast_ref::<io::Error>()?, None, None)
        };
        let errno = io.raw_os_error();
        super::send_os_error(requested, errno.is_some())
            .then(|| json!({"errno":errno, "filename":filename, "filename2":filename2}))
    }

    fn trace_error(requested: bool, error: &(dyn std::error::Error + 'static)) -> Option<Value> {
        let failure = error.downcast_ref::<TraceDecode>();
        if super::send_trace_error(requested, failure.is_some()) {
            return Some(json!({"trace_bytes":failure?.bytes}));
        }
        None
    }

    fn zip_error(requested: bool, error: &(dyn std::error::Error + 'static)) -> Option<Value> {
        let cause = error.downcast_ref::<ZipDecode>().map(ZipDecode::cause);
        if super::send_zip_error(requested, cause.is_some()) {
            return Some(json!({"bad_zip_file":cause?}));
        }
        None
    }

    pub(crate) fn command(req: Request) -> Result<Value> {
        let requested = req.worker_os_errors == Some(Value::Bool(true));
        let trace_requested = req.worker_trace_errors == Some(Value::Bool(true));
        let zip_requested = req.worker_zip_errors == Some(Value::Bool(true));
        if requested {
            // subprocess resets SIGXFSZ. Let write return EFBIG as in the Python caller
            // so the worker can drop its scratch directory and report the failure.
            use std::sync::{Arc, atomic::AtomicBool};
            signal_hook::flag::register(libc::SIGXFSZ, Arc::new(AtomicBool::new(false)))?;
        }
        pack(req).inspect_err(|error| {
            if let Some(record) = os_error(requested, error.as_ref())
                .or_else(|| trace_error(trace_requested, error.as_ref()))
                .or_else(|| zip_error(zip_requested, error.as_ref()))
            {
                println!("{record}");
            }
        })
    }

    #[derive(Deserialize)]
    struct Module {
        source: PathBuf,
        build: String,
        report: bool,
        report_utility: Option<Value>,
    }

    fn paths(name: &str) -> [String; 3] {
        [".zip", ".zip.hash", ".zip.trace"].map(|s| format!("lean-inspector/modules/{name}{s}"))
    }

    fn fact_path(name: &str) -> Result<String> {
        if !name.split('.').all(|part| {
            !part.is_empty()
                && part
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'-' | b'_'))
        }) {
            return Err(format!("invalid Report facts module: {name}").into());
        }
        Ok(format!("lean-inspector/report-facts/{name}.json.gz"))
    }

    fn posix(path: &str) -> String {
        let parts = path
            .split('/')
            .filter(|p| !matches!(*p, "" | "."))
            .collect::<Vec<_>>()
            .join("/");
        if path.starts_with("//") && !path.starts_with("///") {
            format!("//{parts}")
        } else if path.starts_with('/') {
            format!("/{parts}")
        } else if parts.is_empty() {
            ".".to_owned()
        } else {
            parts
        }
    }

    fn unsafe_path(build: &Path, relative: &str) -> bool {
        let file = build.join(relative);
        file.is_symlink()
            || Path::new(relative).ancestors().skip(1).any(|parent| {
                let parent = build.join(parent);
                parent.is_symlink() || (parent.exists() && !parent.is_dir())
            })
    }

    fn identical(left: &Metadata, right: &Metadata) -> bool {
        unchanged(
            left.dev() == right.dev(),
            left.ino() == right.ino(),
            left.len() == right.len(),
            (left.mtime(), left.mtime_nsec()) == (right.mtime(), right.mtime_nsec()),
            (left.ctime(), left.ctime_nsec()) == (right.ctime(), right.ctime_nsec()),
        )
    }

    // The compiler-only reader puts optional local traces in localTraces.
    // Report traces must be verified and a bad one must fail the whole group.
    fn verify_lake(root: &Path, hashes: &[(PathBuf, String)], traces: &[PathBuf]) -> Result<()> {
        let dir = Scratch::named(&std::env::temp_dir(), &uuid::Uuid::new_v4().to_string())?;
        let reader = std::path::absolute(dir.0.join("ModuleArtifactHashes.lean"))?;
        fs::write(&reader, include_bytes!("../ModuleArtifactHashes.lean"))
            .map_err(|e| FileError::at(e, &reader))?;
        let files: Vec<_> = hashes.iter().map(|(path, _)| path).collect();
        let request = json!({"files":files, "traces":traces, "localTraces":[]});
        let mut child = Command::new("lean")
            .current_dir(root)
            .arg("--run")
            .arg(reader)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| FileError::at(e, Path::new("lean")))?;
        let bytes = serde_json::to_vec(&request)?;
        let mut stdin = child.stdin.take().ok_or("missing Lean reader input")?;
        let output = std::thread::scope(|scope| -> Result<_> {
            let writer = scope.spawn(move || stdin.write_all(&bytes));
            let output = child.wait_with_output()?;
            if let Err(e) = writer.join().map_err(|_| "Lean request writer failed")? {
                if e.kind() != io::ErrorKind::BrokenPipe {
                    return Err(e.into());
                }
            }
            Ok(output)
        })?;
        let stdout = String::from_utf8(output.stdout)?;
        if !output.status.success() {
            return Err(format!(
                "Lake artifact or report trace verification failed: {}{stdout}",
                String::from_utf8(output.stderr)?
            )
            .into());
        }
        let mut readings = stdout.lines();
        for (path, expected) in hashes {
            let actual = readings
                .next()
                .ok_or("zip() argument 2 is shorter than argument 1")?;
            if actual != expected {
                return Err(
                    format!("artifact differs from its Lake trace: {}", path.display()).into(),
                );
            }
        }
        if readings.next().is_some() {
            return Err("zip() argument 2 is longer than argument 1".into());
        }
        Ok(())
    }

    fn checked_files(
        req: &Request,
        build: &Path,
        names: &[&str],
        modules: &BTreeMap<&str, Module>,
    ) -> Result<BTreeMap<String, Metadata>> {
        if build.is_symlink() || req.root.join(".lake").is_symlink() {
            return Err("unsafe build directory".into());
        }
        let mut files = BTreeMap::new();
        for name in names {
            for path in paths(name) {
                let file = build.join(&path);
                if unsafe_path(build, &path) {
                    return Err(format!("unsafe compiler artifact: {path}").into());
                }
                if file.is_file() {
                    files.insert(path, file.metadata().map_err(|e| FileError::at(e, &file))?);
                }
            }
        }
        let mut hashes = Vec::new();
        let mut traces = Vec::new();
        for &name in names {
            let [archive, hash, trace] = paths(name);
            if !complete(
                files.contains_key(&archive),
                files.contains_key(&hash),
                files.contains_key(&trace),
            ) {
                return Err(format!("missing module report, hash or trace: {name}").into());
            }
            let m = &modules[name];
            let (expected, _) = verify_report(
                &req.root,
                build,
                name,
                &m.source,
                m.report_utility.as_ref(),
                req.worker_zip_errors == Some(Value::Bool(true)),
            )?;
            hashes.push((std::path::absolute(build.join(archive))?, expected));
            traces.push(std::path::absolute(build.join(trace))?);
        }
        verify_lake(&req.root, &hashes, &traces)?;
        for name in &req.report_facts {
            let path = fact_path(name)?;
            let file = build.join(&path);
            if !available(unsafe_path(build, &path), file.is_file()) {
                return Err(format!("missing or unsafe Report facts for {name}").into());
            }
            files.insert(path, file.metadata().map_err(|e| FileError::at(e, &file))?);
        }
        Ok(files)
    }

    #[derive(Serialize)]
    struct Row<'a, P> {
        build: &'a str,
        paths: Vec<String>,
        #[serde(skip_serializing_if = "Option::is_none")]
        report_facts: Option<bool>,
        #[serde(skip_serializing_if = "Option::is_none")]
        classification: Option<P>,
        report: bool,
        #[serde(skip_serializing_if = "Option::is_none")]
        compiler_assembly: Option<&'a Value>,
    }

    fn ascii_json(document: &impl Serialize) -> Result<Vec<u8>> {
        let json = serde_json::to_string(document)?;
        let mut bytes = Vec::with_capacity(json.len());
        for unit in json.encode_utf16() {
            if unit < 127 {
                bytes.push(unit as u8);
            } else {
                write!(bytes, "\\u{unit:04x}")?;
            }
        }
        Ok(bytes)
    }

    // Both prebuilt callers write Python json.dumps bytes, including spaces
    // and key order. Keep the archive manifest's compact encoding separate.
    pub(crate) fn facet_members(reports: Vec<String>, inputs: Vec<String>) -> Result<Vec<u8>> {
        if reports.is_empty() {
            return Ok(Vec::new());
        }
        let mut members = BTreeMap::new();
        for (names, requested) in [(reports, true), (inputs, false)] {
            for name in names {
                let report = super::report_member(members.get(&name).copied(), requested);
                members.insert(name, report);
            }
        }
        let mut out = br#"{"reports": ["#.to_vec();
        let mut inputs = Vec::new();
        let mut first_report = true;
        for (name, report) in members {
            let quoted = ascii_json(&name)?;
            if report {
                if !first_report {
                    out.extend_from_slice(b", ");
                }
                out.extend_from_slice(&quoted);
                first_report = false;
            }
            if !inputs.is_empty() {
                inputs.extend_from_slice(b", ");
            }
            inputs.extend_from_slice(&quoted);
        }
        out.extend_from_slice(br#"], "inputs": ["#);
        out.extend_from_slice(&inputs);
        out.extend_from_slice(br#"], "prebuilt": true}"#);
        Ok(out)
    }

    fn append_file(
        out: &mut impl Write,
        build: &Path,
        path: &str,
        verified: &Metadata,
    ) -> Result<u64> {
        let file = build.join(path);
        let mut source = File::open(&file).map_err(|e| FileError::reading(e, &file))?;
        let before = source.metadata()?;
        let changed = || format!("compiler artifact changed during packing: {path}");
        if !identical(&before, verified) {
            return Err(changed().into());
        }
        let size = before.len();
        let prefix = write_header(out, path, before.mode() & 0o777, size)?;
        if io::copy(&mut Read::by_ref(&mut source).take(size), out)? != size {
            return Err("unexpected end of data".into());
        }
        let padding = pad(out, size)?;
        if !identical(&source.metadata()?, verified) {
            return Err(changed().into());
        }
        Ok(prefix + size + padding)
    }

    fn archive<P: Serialize>(
        req: &Request,
        build: &Path,
        files: &BTreeMap<String, Metadata>,
        index: &BTreeMap<&str, Row<'_, P>>,
    ) -> Result<Value> {
        let manifest = ascii_json(index)?;
        let parent = req.output.parent().ok_or("missing output directory")?;
        let parent = if parent.as_os_str().is_empty() {
            Path::new(".")
        } else {
            parent
        };
        fs::create_dir_all(parent).map_err(|e| FileError::at(e, parent))?;
        let path = parent.join(format!("{}-{}", uuid::Uuid::new_v4(), std::process::id()));
        let tmp = Scratch::create(&path).map_err(|e| FileError::at(e, &path))?;
        let candidate = tmp.0.join("shard.tar.gz");
        let mut raw = File::create(&candidate).map_err(|e| FileError::at(e, &candidate))?;
        let mut out = GzBuilder::new()
            .filename(req.fingerprint.as_bytes())
            .mtime(0)
            .write(&mut raw, Compression::fast());
        let len = manifest.len() as u64;
        let mut total = write_header(&mut out, "shard-members.json", 0o644, len)?;
        out.write_all(&manifest)?;
        total += len + pad(&mut out, len)?;
        out.flush()?;
        let mut sizes = BTreeMap::new();
        for (name, row) in index {
            let start = out.get_mut().stream_position()?;
            for path in &row.paths {
                total += append_file(&mut out, build, path, &files[path])?;
            }
            out.flush()?;
            sizes.insert(name, out.get_mut().stream_position()? - start);
        }
        // Two zero blocks followed by padding to a full Python tarfile record.
        let blocks = 1024 + (10240 - (total + 1024) % 10240) % 10240;
        out.write_all(&[0; 11264][..blocks as usize])?;
        out.finish()?;
        drop(raw);
        let mut digest = Sha256::new();
        let mut input = File::open(&candidate).map_err(|e| FileError::at(e, &candidate))?;
        let bytes = io::copy(&mut input, &mut digest)?;
        drop(input);
        let descriptor = json!({
            "sha256":format!("{:x}",digest.finalize()),"bytes":bytes,
            "members":index.keys().collect::<Vec<_>>(),"module_sizes":sizes,"artifact_kind":"report"
        });
        fs::rename(&candidate, &req.output).map_err(|e| {
            let mut error = FileError::at(e, &candidate);
            error.target = Some(req.output.clone());
            error
        })?;
        Ok(descriptor)
    }

    pub(crate) fn pack(req: Request) -> Result<Value> {
        if req.fingerprint.len() != 64
            || !req
                .fingerprint
                .bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
        {
            return Err("invalid module shard fingerprint".into());
        }
        let mut seen = HashSet::new();
        let names: Vec<_> = req
            .members
            .iter()
            .map(String::as_str)
            .filter(|n| seen.insert(*n))
            .collect();
        if names.is_empty() {
            return Err("empty module shard".into());
        }
        for name in &names {
            if !req.modules.contains_key(*name) {
                return Err(format!("'{name}'").into());
            }
        }
        let mut modules = BTreeMap::new();
        for &name in &names {
            let mut module: Module = serde_json::from_value(req.modules[name].clone())?;
            module.build = posix(&module.build);
            modules.insert(name, module);
        }
        if names.iter().any(|name| !modules[*name].report) {
            return Err("report-only archive includes a module without a report".into());
        }
        if req.report_facts.iter().any(|n| !seen.contains(n.as_str())) {
            return Err("Report facts must belong to this Report unit".into());
        }
        let build = req.root.join(".lake/build");
        let files = checked_files(&req, &build, &names, &modules)?;
        let mut index = BTreeMap::new();
        let mut ordered = names;
        ordered.sort_unstable();
        for name in ordered {
            let mut paths = paths(name).to_vec();
            let facts = req.report_facts.contains(name);
            if facts {
                paths.push(fact_path(name)?);
            }
            let classification = publication_evidence(
                &build,
                name,
                &build.join(&paths[0]),
                req.worker_zip_errors == Some(Value::Bool(true)),
            );
            paths.sort_unstable();
            index.insert(
                name,
                Row {
                    build: &modules[name].build,
                    paths,
                    report_facts: facts.then_some(true),
                    classification,
                    report: true,
                    compiler_assembly: if index.is_empty() {
                        req.assembly.as_ref()
                    } else {
                        None
                    },
                },
            );
        }
        archive(&req, &build, &files, &index)
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use std::os::unix::fs::symlink;

        #[test]
        fn prebuilt_members_preserve_the_lake_request_bytes() -> Result<()> {
            let names = |list: &[&str]| list.iter().map(|s| s.to_string()).collect();
            assert!(facet_members(vec![], names(&["unused"]))?.is_empty());
            assert_eq!(
                facet_members(names(&["Z", "A", "A"]), names(&["M", "A", "M"]))?,
                br#"{"reports": ["A", "Z"], "inputs": ["A", "M", "Z"], "prebuilt": true}"#
            );
            assert_eq!(
                facet_members(names(&["😀", "A.α"]), names(&["中", "Q\"\\\n"]))?,
                br#"{"reports": ["A.\u03b1", "\ud83d\ude00"], "inputs": ["A.\u03b1", "Q\"\\\n", "\u4e2d", "\ud83d\ude00"], "prebuilt": true}"#
            );
            assert_eq!(
                facet_members(names(&["Z"]), names(&["A", "Z"]))?,
                br#"{"reports": ["Z"], "inputs": ["A", "Z"], "prebuilt": true}"#
            );
            assert_eq!(
                facet_members(names(&["", "\u{7f}", "\u{e000}", "\u{10000}"]), vec![])?,
                br#"{"reports": ["", "\u007f", "\ue000", "\ud800\udc00"], "inputs": ["", "\u007f", "\ue000", "\ud800\udc00"], "prebuilt": true}"#
            );
            Ok(())
        }

        fn temp() -> Result<Scratch> {
            Scratch::named(&std::env::temp_dir(), &uuid::Uuid::new_v4().to_string())
        }

        fn request(root: &Path) -> Request {
            serde_json::from_value(json!({
                "root":root,"modules":{"A":{"source":"A.lean","build":"build","report":true}},
                "members":["A"],"output":root.join("out"),"fingerprint":"a".repeat(64)
            }))
            .unwrap()
        }

        #[test]
        fn worker_zip_details_require_opt_in_and_the_original_decode_failure() -> Result<()> {
            let dir = temp()?;
            let parent = dir.0.join(".lake/build/lean-inspector/modules");
            fs::create_dir_all(&parent)?;
            fs::write(dir.0.join("A.lean"), "source")?;
            fs::write(parent.join("A.zip.hash"), "0123456789abcdef")?;
            fs::write(
                parent.join("A.zip.trace"),
                br#"{"outputs":"0123456789abcdef.zip","depHash":"fedcba9876543210"}"#,
            )?;
            fs::write(dir.0.join("out"), "prior")?;
            let path = parent.join("A.zip");
            fs::write(&path, "bad zip")?;
            let error = pack(request(&dir.0)).unwrap_err();
            fs::remove_file(&path)?;
            assert_eq!(zip_error(false, error.as_ref()), None);
            assert_eq!(trace_error(true, error.as_ref()), None);
            assert_eq!(os_error(true, error.as_ref()), None);
            assert_eq!(
                zip_error(true, error.as_ref()),
                Some(json!({"bad_zip_file":"File is not a zip file"}))
            );
            assert_eq!(zip_error(true, &io::Error::other(error.to_string())), None);
            for bytes in [
                b"PK\x05\x06a00000000000000000".as_slice(),
                b"PK\x05\x06\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0\0",
            ] {
                fs::write(&path, bytes)?;
                let other = pack(request(&dir.0)).unwrap_err();
                assert_eq!(zip_error(true, other.as_ref()), None);
            }
            assert_eq!(fs::read(dir.0.join("out"))?, b"prior");
            Ok(())
        }

        #[test]
        fn worker_trace_errors_retain_only_the_failed_read() -> Result<()> {
            let dir = temp()?;
            let parent = dir.0.join(".lake/build/lean-inspector/modules");
            fs::create_dir_all(&parent)?;
            for ext in ["zip", "zip.hash"] {
                fs::write(parent.join(format!("A.{ext}")), b"")?;
            }
            let path = parent.join("A.zip.trace");
            for bytes in [b"{".as_slice(), b"{\"a\":", b"\xff", b"{\"a\":\n  ]"] {
                fs::write(&path, bytes)?;
                let error = pack(request(&dir.0)).unwrap_err();
                fs::remove_file(&path)?;
                assert_eq!(trace_error(false, error.as_ref()), None);
                assert_eq!(os_error(true, error.as_ref()), None);
                assert_eq!(
                    trace_error(true, error.as_ref()),
                    Some(json!({"trace_bytes":bytes}))
                );
            }
            for bytes in [b"{}".as_slice(), br#"{"a":1,"a":2}"#] {
                fs::write(&path, bytes)?;
                let error = pack(request(&dir.0)).unwrap_err();
                assert_eq!(trace_error(true, error.as_ref()), None);
            }
            Ok(())
        }

        #[test]
        fn os_details_require_worker_opt_in_and_a_real_errno() -> Result<()> {
            let error = FileError::at(io::Error::from_raw_os_error(13), Path::new("stage"));
            assert_eq!(error.to_string(), error.error.to_string());
            assert_eq!(os_error(false, &error), None);
            assert_eq!(
                os_error(true, &error),
                Some(json!({
                    "errno":13,"filename":"stage","filename2":null
                }))
            );
            assert_eq!(
                os_error(true, &io::Error::other("invalid report ZIP")),
                None
            );
            let invalid = pack(request(&temp()?.0)).unwrap_err();
            assert_eq!(os_error(true, invalid.as_ref()), None);
            Ok(())
        }

        #[test]
        fn missing_source_preserves_read_diagnostic_and_path() -> Result<()> {
            let dir = temp()?;
            let path = dir.0.join("gone");
            fs::write(&path, b"original")?;
            let info = path.metadata()?;
            fs::remove_file(&path)?;
            let error = append_file(&mut Vec::new(), &dir.0, "gone", &info).unwrap_err();
            let expected = crate::inspector_prepare::runtime::io_message(
                &File::open(&path).unwrap_err(),
                &path,
            );
            assert_eq!(error.to_string(), expected);
            assert_eq!(
                os_error(true, error.as_ref()),
                Some(json!({
                    "errno":2,"filename":path,"filename2":null
                }))
            );
            Ok(())
        }

        #[test]
        fn output_errors_include_both_rename_paths_and_preserve_destination() -> Result<()> {
            let dir = temp()?;
            let mut req = request(&dir.0);
            let blocked = dir.0.join("blocked");
            fs::write(&blocked, "old")?;
            req.output = blocked.join("file");
            let attempt = |req: &Request| {
                let error =
                    archive::<Value>(req, &dir.0, &BTreeMap::new(), &BTreeMap::new()).unwrap_err();
                os_error(true, error.as_ref()).unwrap()
            };
            assert_eq!(
                attempt(&req),
                json!({
                    "errno":17,"filename":blocked,"filename2":null
                })
            );
            req.output = dir.0.join("folder");
            fs::create_dir(&req.output)?;
            let record = attempt(&req);
            assert_eq!(record["errno"], 21);
            assert_eq!(record["filename2"], json!(req.output));
            let candidate = Path::new(record["filename"].as_str().unwrap());
            assert_eq!(candidate.file_name().unwrap(), "shard.tar.gz");
            assert_eq!(candidate.parent().unwrap().parent().unwrap(), dir.0);
            assert!(!candidate.parent().unwrap().exists());
            assert!(req.output.is_dir());
            assert_eq!(fs::read(&blocked)?, b"old");
            Ok(())
        }

        #[test]
        fn missing_or_unsafe_input_preserves_prior_output() -> Result<()> {
            let dir = temp()?;
            let req = request(&dir.0);
            fs::write(&req.output, "prior")?;
            let fail = || pack(request(&dir.0)).unwrap_err().to_string();
            assert_eq!(fail(), "missing module report, hash or trace: A");
            let build = dir.0.join(".lake/build");
            fs::create_dir_all(&build)?;
            symlink("absent", build.join("lean-inspector"))?;
            assert!(fail().starts_with("unsafe compiler artifact: "));
            assert_eq!(fs::read(&req.output)?, b"prior");
            Ok(())
        }

        #[test]
        fn request_checks_precede_filesystem_admission() {
            let mut req = request(Path::new("."));
            req.fingerprint.clear();
            req.members.clear();
            assert_eq!(
                pack(req).unwrap_err().to_string(),
                "invalid module shard fingerprint"
            );
            let mut req = request(Path::new("."));
            req.report_facts.insert("B".into());
            req.modules.get_mut("A").unwrap()["report"] = json!(false);
            assert_eq!(
                pack(req).unwrap_err().to_string(),
                "report-only archive includes a module without a report"
            );
        }

        #[test]
        fn ascii_wire_includes_del_and_utf16_surrogates() -> Result<()> {
            assert_eq!(ascii_json(&"\u{7f}\u{10000}")?, br#""\u007f\ud800\udc00""#);
            Ok(())
        }

        #[test]
        fn changed_inode_and_mid_write_changes_are_detected() -> Result<()> {
            let dir = temp()?;
            let path = dir.0.join("item");
            fs::write(&path, b"first")?;
            let verified = path.metadata()?;
            fs::rename(&path, dir.0.join("old"))?;
            fs::write(&path, b"other")?;
            let failed = |e: Box<dyn std::error::Error>| {
                assert_eq!(
                    e.to_string(),
                    "compiler artifact changed during packing: item"
                )
            };
            failed(append_file(&mut Vec::new(), &dir.0, "item", &verified).unwrap_err());
            struct Append<'a>(&'a Path);
            impl Write for Append<'_> {
                fn flush(&mut self) -> io::Result<()> {
                    Ok(())
                }
                fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
                    File::options().append(true).open(self.0)?.write_all(b"+")?;
                    Ok(buf.len())
                }
            }
            failed(append_file(&mut Append(&path), &dir.0, "item", &path.metadata()?).unwrap_err());
            Ok(())
        }

        #[test]
        fn module_boundaries_and_fingerprint_are_part_of_the_stream() -> Result<()> {
            let dir = temp()?;
            let req = request(&dir.0);
            let mut files = BTreeMap::new();
            let mut index = BTreeMap::new();
            for name in ["B", "A"] {
                let path = dir.0.join(name);
                fs::write(&path, name)?;
                files.insert(name.to_string(), path.metadata()?);
                index.insert(
                    name,
                    Row::<Value> {
                        build: "build",
                        paths: vec![name.into()],
                        report_facts: None,
                        classification: None,
                        report: true,
                        compiler_assembly: None,
                    },
                );
            }
            let row = archive(&req, &dir.0, &files, &index)?;
            assert_eq!(row["members"], json!(["A", "B"]));
            assert_eq!(row["bytes"], req.output.metadata()?.len());
            for name in ["A", "B"] {
                assert!(row["module_sizes"][name].as_u64().unwrap() > 0);
            }
            let raw = fs::read(&req.output)?;
            assert_eq!(&raw[10..74], req.fingerprint.as_bytes());
            let mut tar = Vec::new();
            flate2::read::GzDecoder::new(raw.as_slice()).read_to_end(&mut tar)?;
            assert_eq!(tar.len(), 10240);
            assert!(tar[3072..].iter().all(|b| *b == 0));
            Ok(())
        }

        #[test]
        fn facts_require_a_registered_name_and_build_paths_are_posix() {
            for name in ["Bad.Name+", ".A", "A..B", "A.", "bad/name"] {
                assert_eq!(
                    fact_path(name).unwrap_err().to_string(),
                    format!("invalid Report facts module: {name}")
                );
            }
            assert!(fact_path("A_1.b-c").is_ok());
            assert_eq!(posix("./lib//lean/./A/"), "lib/lean/A");
            assert_eq!(posix("."), ".");
            assert_eq!(posix("//server/../x/"), "//server/../x");
        }
    }
}
