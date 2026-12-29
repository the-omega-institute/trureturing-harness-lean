//! Validate all Report artifacts before atomically publishing a module shard.
use std::collections::{BTreeMap, BTreeSet};
#[cfg(verus_keep_ghost)]
use vstd::{laws_cmp::obeys_cmp, prelude::*};

// Both archive readers execute the same Lake hash reader. Its output is external.
#[cfg_attr(verus_keep_ghost, verifier::external)]
pub(crate) fn artifact_hash_reader() -> &'static [u8] {
    include_bytes!("../ModuleArtifactHashes.lean")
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

#[cfg_attr(not(verus_keep_ghost), derive(serde::Deserialize))]
struct Module<S, U> {
    source: S,
    build: String,
    report: bool,
    report_utility: Option<U>,
}

// The caller decodes the selected rows. The proof relies on the standard
// library ordering contract for the module names.
#[cfg(verus_keep_ghost)]
verus! {
    spec fn reports<K, S, U>(members: Map<K, Module<S, U>>) -> bool {
        forall|k: K| members.dom().contains(k) ==> (#[trigger] members[k]).report
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires obeys_cmp::<K>(),
    ensures result == reports(members@),
))]
fn all_reports<K: Ord, S, U>(members: &BTreeMap<K, Module<S, U>>) -> bool {
    let mut rows = members.iter();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= rows@.0 <= rows@.1.len(), rows@.1.to_set() == members@.kv_pairs(),
            forall|i: int| 0 <= i < rows@.0 ==> (#[trigger] rows@.1[i]).1.report,
        decreases rows@.1.len() - rows@.0,
    ))]
    loop {
        let Some((_, member)) = rows.next() else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|k: K| members@.dom().contains(k) implies (#[trigger] members@[k]).report by {
                    assert(rows@.1.to_set().contains((k, members@[k])));
                }
            }
            return true;
        };
        if !member.report {
            return false;
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires obeys_cmp::<K>(),
    ensures
        (result is Ok) == (reports(members@) && facts@.subset_of(members@.dom())),
        !reports(members@) ==> result == Err::<(), &str>("report-only archive includes a module without a report"),
        reports(members@) && !facts@.subset_of(members@.dom()) ==>
            result == Err::<(), &str>("Report facts must belong to this Report unit"),
))]
fn require_unit<K: Ord, S, U>(
    members: &BTreeMap<K, Module<S, U>>,
    facts: &BTreeSet<K>,
) -> Result<(), &'static str> {
    if !all_reports(members) {
        return Err("report-only archive includes a module without a report");
    }
    let mut names = facts.iter();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            obeys_cmp::<K>(), reports(members@),
            0 <= names@.0 <= names@.1.len(), names@.1.to_set() == facts@,
            forall|i: int| 0 <= i < names@.0 ==> members@.dom().contains(#[trigger] names@.1[i]),
        decreases names@.1.len() - names@.0,
    ))]
    loop {
        let Some(name) = names.next() else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|k: K| #[trigger] facts@.contains(k) implies members@.dom().contains(k) by {
                    assert(names@.1.to_set().contains(k));
                }
            }
            return Ok(());
        };
        if !members.contains_key(name) {
            return Err("Report facts must belong to this Report unit");
        }
    }
}

enum MemberError<'a> {
    Fingerprint,
    Empty,
    Invalid,
    Missing(&'a String),
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn valid_member(name: String) -> bool {
        crate::publication_bytes::valid(vstd::utf8::encode_utf8(name@))
    }

    spec fn admitted(input: Seq<String>, keys: Set<String>, end: int) -> bool {
        forall|j: int| 0 <= j < end ==>
            valid_member(#[trigger] input[j]) && keys.contains(input[j])
    }

    spec fn values(names: Seq<&String>) -> Seq<String> {
        names.map_values(|s: &String| *s)
    }
}

// Preserve first occurrence order for row decoding, artifact checks and Lake.
// As for require_unit, use the standard equality and ordering of string keys.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires obeys_cmp::<String>(), vstd::std_specs::hash::obeys_key_model::<&String>(),
    ensures ({
        let digest = crate::publication_bytes::digest(fingerprint@);
        let keys = modules@.dom();
        match result {
            Err(MemberError::Fingerprint) => !digest,
            Err(MemberError::Empty) => digest && members.len() == 0,
            Err(MemberError::Invalid) => digest && exists|i: int| 0 <= i < members.len()
                && #[trigger] admitted(members@, keys, i) && !valid_member(members@[i]),
            Err(MemberError::Missing(n)) => digest && !keys.contains(*n) && valid_member(*n)
                && exists|i: int| 0 <= i < members.len()
                    && #[trigger] admitted(members@, keys, i) && *n == members@[i],
            Ok(names) => digest && members.len() > 0 && admitted(members@, keys, members.len() as int)
                && values(names@) == members@.remove_duplicates(Seq::empty()),
        }
    }),
))]
fn checked_members<'a, V>(
    fingerprint: &[u8],
    members: &'a [String],
    modules: &BTreeMap<String, V>,
) -> Result<Vec<&'a String>, MemberError<'a>> {
    if !crate::policy::report_digest(fingerprint) {
        return Err(MemberError::Fingerprint);
    }
    if members.is_empty() {
        return Err(MemberError::Empty);
    }
    let mut seen = std::collections::HashSet::new();
    let mut names: Vec<&String> = Vec::new();
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(members@.skip(0) =~= members@);
        assert(values(names@) =~= Seq::empty());
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            obeys_cmp::<String>(), vstd::std_specs::hash::obeys_key_model::<&String>(),
            crate::publication_bytes::digest(fingerprint@), members.len() > 0,
            i <= members.len(), admitted(members@, modules@.dom(), i as int),
            members@.skip(i as int).remove_duplicates(values(names@)) == members@.remove_duplicates(Seq::empty()),
            forall|key: &String| #[trigger] seen@.contains(key) == values(names@).contains(*key),
            forall|key: &String| #[trigger] seen@.contains(key) ==>
                valid_member(*key) && modules@.dom().contains(*key),
        decreases members.len() - i,
    ))]
    while i < members.len() {
        let name = &members[i];
        #[cfg(verus_keep_ghost)]
        proof! {
            let rest = members@.skip(i as int);
            assert(rest.skip(1) =~= members@.skip(i + 1));
        }
        if seen.insert(name) {
            if !crate::publication_bytes::valid_name(name.as_str()) {
                return Err(MemberError::Invalid);
            }
            if !modules.contains_key(name) {
                return Err(MemberError::Missing(name));
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(values(names@.push(name)) =~= values(names@) + seq![*name]);
                assert forall|k: &String| #[trigger] seen@.contains(k) == values(names@.push(name)).contains(*k) by {
                    vstd::seq_lib::lemma_seq_contains_after_push(values(names@), *name, *k);
                    assert(values(names@.push(name)) =~= values(names@).push(*name));
                }
            }
            names.push(name);
        }
        i += 1;
    }
    Ok(names)
}

// A manifest must never advertise facts without appending the matching path.
#[cfg_attr(verus_keep_ghost, verus_spec(marker =>
    requires obeys_cmp::<K>(), path.requires((name,)),
    ensures
        facts@.contains(*name) ==> marker == Some(true)
            && (exists|p: String| #[trigger] path.ensures((name,), p) && paths@ == old(paths)@.push(p)),
        !facts@.contains(*name) ==> marker is None && paths@ == old(paths)@,
))]
fn include_fact<K: Ord, F: FnOnce(&K) -> String>(
    facts: &BTreeSet<K>,
    name: &K,
    paths: &mut Vec<String>,
    path: F,
) -> Option<bool> {
    if !facts.contains(name) {
        return None;
    }
    paths.push(path(name));
    Some(true)
}

// A failed pack reports at most one structured cause. Preserve the actual
// payload from the first applicable decoder, including a rename's two paths.
#[cfg_attr(verus_keep_ghost, verus_spec(detail => ensures
    detail.is_some() == (os.is_some() || trace.is_some() || zip.is_some()),
    os.is_some() ==> detail == os,
    os.is_none() && trace.is_some() ==> detail == trace,
    os.is_none() && trace.is_none() ==> detail == zip,
))]
fn worker_detail<T>(os: Option<T>, trace: Option<T>, zip: Option<T>) -> Option<T> {
    match os {
        Some(_) => os,
        None => match trace {
            Some(_) => trace,
            None => zip,
        },
    }
}

// Compare in request order. A later length error must never mask the
// first mismatched archive. Both callers report the original path.
enum LakeError<'a, P> {
    Missing,
    Mismatch(&'a P),
    Extra,
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn matched<P>(files: Seq<(P, String)>, lines: Seq<&[u8]>, count: int) -> bool {
        &&& 0 <= count <= files.len()
        &&& count <= lines.len()
        &&& forall|j: int| 0 <= j < count ==>
            vstd::utf8::encode_utf8(files[j].1@) == (#[trigger] lines[j])@
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    match result {
        Ok(()) => files.len() == lines.len() && matched(files@, lines@, files.len() as int),
        Err(LakeError::Missing) => lines.len() < files.len() && matched(files@, lines@, lines.len() as int),
        Err(LakeError::Mismatch(path)) => exists|i: int|
            0 <= i < files.len() && i < lines.len()
            && #[trigger] matched(files@, lines@, i)
            && vstd::utf8::encode_utf8(files@[i].1@) != lines@[i]@
            && *path == files@[i].0,
        Err(LakeError::Extra) => files.len() < lines.len() && matched(files@, lines@, files.len() as int),
    },
))]
fn check_readings<'a, P>(
    files: &'a [(P, String)],
    lines: &[&[u8]],
) -> Result<(), LakeError<'a, P>> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant matched(files@, lines@, i as int),
        decreases files.len() - i,
    ))]
    while i < files.len() {
        if i == lines.len() {
            return Err(LakeError::Missing);
        }
        let (path, expected) = &files[i];
        if !crate::publication_bytes::equal_bytes(expected.as_str().as_bytes(), lines[i]) {
            return Err(LakeError::Mismatch(path));
        }
        i += 1;
    }
    if i < lines.len() {
        Err(LakeError::Extra)
    } else {
        Ok(())
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::{LakeError, MemberError, available, complete, unchanged};
    use crate::observer_io::Scratch;
    use crate::observer_io::wire_json;
    use crate::report_shard_projection::runtime::{Evidence, publication_evidence};
    use crate::report_shard_verify::runtime::{FileError, TraceDecode, ZipDecode, verify_report};
    use flate2::{Compression, GzBuilder};
    use serde::{Deserialize, Serialize};
    use serde_json::{Value, json};
    use std::collections::{BTreeMap, BTreeSet};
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
    }

    fn os_error(error: &(dyn std::error::Error + 'static)) -> Option<Value> {
        let (io, filename, filename2) = if let Some(f) = error.downcast_ref::<FileError>() {
            (&f.error, f.path.as_ref(), f.target.as_ref())
        } else {
            (error.downcast_ref::<io::Error>()?, None, None)
        };
        let errno = io.raw_os_error()?;
        Some(json!({"errno":errno, "filename":filename, "filename2":filename2}))
    }

    fn failure_detail(error: &(dyn std::error::Error + 'static)) -> Option<Value> {
        super::worker_detail(
            os_error(error),
            error
                .downcast_ref::<TraceDecode>()
                .map(|e| json!({"trace_bytes":e.bytes})),
            error
                .downcast_ref::<ZipDecode>()
                .map(|e| json!({"bad_zip_file":e.cause()})),
        )
    }

    pub(crate) fn command(req: Request) -> Result<Value> {
        crate::observer_io::catch_file_limit()?;
        pack(req).inspect_err(|error| {
            if let Some(record) = failure_detail(error.as_ref()) {
                println!("{record}");
            }
        })
    }

    type Module = super::Module<PathBuf, Value>;

    fn paths(name: &str) -> [String; 3] {
        [".zip", ".zip.hash", ".zip.trace"].map(|s| format!("lean-inspector/modules/{name}{s}"))
    }

    fn fact_path(name: &str) -> String {
        format!("lean-inspector/report-facts/{name}.json.gz")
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
        fs::write(&reader, super::artifact_hash_reader()).map_err(|e| FileError::at(e, &reader))?;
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
        // Borrow the decoded lines. One extra line establishes overflow.
        let readings: Vec<_> = stdout
            .lines()
            .take(hashes.len().saturating_add(1))
            .map(str::as_bytes)
            .collect();
        match super::check_readings(hashes, &readings) {
            Ok(()) => Ok(()),
            Err(LakeError::Missing) => Err("zip() argument 2 is shorter than argument 1".into()),
            Err(LakeError::Mismatch(path)) => {
                Err(format!("artifact differs from its Lake trace: {}", path.display()).into())
            }
            Err(LakeError::Extra) => Err("zip() argument 2 is longer than argument 1".into()),
        }
    }

    struct Checked {
        files: BTreeMap<String, Metadata>,
        evidence: BTreeMap<String, Evidence>,
    }

    fn checked_files(
        req: &Request,
        build: &Path,
        names: &[&String],
        modules: &BTreeMap<String, Module>,
    ) -> Result<Checked> {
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
        let mut projections = Vec::with_capacity(names.len());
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
            let (expected, projection) =
                verify_report(&req.root, build, name, &m.source, m.report_utility.as_ref())?;
            projections.push((name, projection));
            hashes.push((std::path::absolute(build.join(archive))?, expected));
            traces.push(std::path::absolute(build.join(trace))?);
        }
        verify_lake(&req.root, &hashes, &traces)?;
        for name in &req.report_facts {
            let path = fact_path(name);
            let file = build.join(&path);
            if !available(unsafe_path(build, &path), file.is_file()) {
                return Err(format!("missing or unsafe Report facts for {name}").into());
            }
            files.insert(path, file.metadata().map_err(|e| FileError::at(e, &file))?);
        }
        // Finish mandatory checks before looking up optional classifications.
        let evidence = projections
            .into_iter()
            .filter_map(|(name, projection)| {
                publication_evidence(build, name, &projection).map(|proof| (name.to_owned(), proof))
            })
            .collect();
        Ok(Checked { files, evidence })
    }

    #[derive(Serialize)]
    struct Row<'a> {
        build: &'a str,
        paths: Vec<String>,
        #[serde(skip_serializing_if = "Option::is_none")]
        report_facts: Option<bool>,
        #[serde(skip_serializing_if = "Option::is_none")]
        classification: Option<Evidence>,
        report: bool,
    }

    // Match tarfile's PAX wire, including the truncated name, six
    // checksum digits and final padding to a 20-block record.
    fn header(name: &str, mode: u32, size: u64, kind: u8) -> tar::Header {
        let mut h = tar::Header::new_ustar();
        h.set_mode(mode);
        h.set_uid(0);
        h.set_gid(0);
        h.set_mtime(0);
        h.set_size(size);
        let raw = h.as_mut_bytes();
        let len = name.len().min(100);
        raw[..len].copy_from_slice(&name.as_bytes()[..len]);
        raw[156] = kind;
        raw[148..156].fill(b' ');
        let sum: u32 = raw.iter().map(|&x| u32::from(x)).sum();
        raw[148..156].copy_from_slice(format!("{sum:06o}\0 ").as_bytes());
        h
    }

    fn pax_record(key: &str, value: &str) -> String {
        let body = format!(" {key}={value}\n");
        let mut len = body.len() + 1;
        loop {
            let line = format!("{len}{body}");
            if line.len() == len {
                return line;
            }
            len = line.len();
        }
    }

    fn pad(out: &mut impl Write, size: u64) -> Result<u64> {
        let n = (512 - size % 512) % 512;
        out.write_all(&[0; 512][..n as usize])?;
        Ok(n)
    }

    fn write_header(out: &mut impl Write, name: &str, mode: u32, size: u64) -> Result<u64> {
        let mut extension = String::new();
        if name.len() > 100 {
            extension.push_str(&pax_record("path", name));
        }
        let mut stored = size;
        if size >= 1 << 33 {
            extension.push_str(&pax_record("size", &size.to_string()));
            stored = 0;
        }
        let mut bytes = 0;
        if !extension.is_empty() {
            let len = extension.len() as u64;
            out.write_all(header("././@PaxHeader", 0, len, b'x').as_bytes())?;
            out.write_all(extension.as_bytes())?;
            bytes += 512 + len + pad(out, len)?;
        }
        out.write_all(header(name, mode, stored, b'0').as_bytes())?;
        Ok(bytes + 512)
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

    fn archive(
        req: &Request,
        build: &Path,
        files: &BTreeMap<String, Metadata>,
        index: &BTreeMap<&str, Row<'_>>,
    ) -> Result<Value> {
        let manifest = wire_json(index)?.into_bytes();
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
        let input = File::open(&candidate).map_err(|e| FileError::at(e, &candidate))?;
        let bytes = input.metadata()?.len();
        let digest = crate::observer_io::digest(input)?;
        let descriptor = json!({
            "sha256":digest,"bytes":bytes,
            "members":index.keys().collect::<Vec<_>>(),"module_sizes":sizes,"artifact_kind":"report"
        });
        fs::rename(&candidate, &req.output).map_err(|e| {
            let mut error = FileError::at(e, &candidate);
            error.target = Some(req.output.clone());
            error
        })?;
        Ok(descriptor)
    }

    fn pack(mut req: Request) -> Result<Value> {
        let names =
            match super::checked_members(req.fingerprint.as_bytes(), &req.members, &req.modules) {
                Ok(names) => names,
                Err(MemberError::Fingerprint) => {
                    return Err("invalid module shard fingerprint".into());
                }
                Err(MemberError::Empty) => return Err("empty module shard".into()),
                Err(MemberError::Invalid) => return Err("invalid Report module path".into()),
                Err(MemberError::Missing(name)) => return Err(format!("'{name}'").into()),
            };
        let mut modules = BTreeMap::new();
        for &name in &names {
            let (key, row) = req
                .modules
                .remove_entry(name)
                .ok_or_else(|| format!("'{name}'"))?;
            let mut module: Module = serde_json::from_value(row)?;
            module.build = posix(&module.build);
            modules.insert(key, module);
        }
        super::require_unit(&modules, &req.report_facts)?;
        let build = req.root.join(".lake/build");
        let Checked {
            files,
            mut evidence,
        } = checked_files(&req, &build, &names, &modules)?;
        let mut index = BTreeMap::new();
        for (name, module) in &modules {
            let mut paths = paths(name).to_vec();
            let report_facts =
                super::include_fact(&req.report_facts, name, &mut paths, |n| fact_path(n));
            let classification = evidence.remove(name);
            paths.sort_unstable();
            index.insert(
                name.as_str(),
                Row {
                    build: &module.build,
                    paths,
                    report_facts,
                    classification,
                    report: true,
                },
            );
        }
        archive(&req, &build, &files, &index)
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use std::os::unix::fs::symlink;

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
        fn worker_zip_details_require_the_original_decode_failure() -> Result<()> {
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
            assert_eq!(
                failure_detail(error.as_ref()),
                Some(json!({"bad_zip_file":"File is not a zip file"}))
            );
            assert_eq!(failure_detail(&io::Error::other(error.to_string())), None);
            // An impossible directory offset is a decoder failure. A valid
            // empty directory instead fails the Report member contract.
            fs::write(&path, b"PK\x05\x06a00000000000000000")?;
            let offset = pack(request(&dir.0)).unwrap_err();
            assert_eq!(
                failure_detail(offset.as_ref()),
                Some(json!({"bad_zip_file":"Bad offset for central directory"}))
            );
            let mut empty = [0; 22];
            empty[..4].copy_from_slice(b"PK\x05\x06");
            fs::write(&path, empty)?;
            let members = pack(request(&dir.0)).unwrap_err();
            assert_eq!(members.to_string(), "invalid native artifact members");
            assert_eq!(failure_detail(members.as_ref()), None);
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
                assert_eq!(
                    failure_detail(error.as_ref()),
                    Some(json!({"trace_bytes":bytes}))
                );
            }
            for bytes in [b"{}".as_slice(), br#"{"a":1,"a":2}"#] {
                fs::write(&path, bytes)?;
                let error = pack(request(&dir.0)).unwrap_err();
                assert_eq!(failure_detail(error.as_ref()), None);
            }
            Ok(())
        }

        #[test]
        fn os_details_require_a_real_errno() -> Result<()> {
            let error = FileError::at(io::Error::from_raw_os_error(13), Path::new("stage"));
            assert_eq!(error.to_string(), error.error.to_string());
            assert_eq!(
                failure_detail(&error),
                Some(json!({
                    "errno":13,"filename":"stage","filename2":null
                }))
            );
            assert_eq!(
                failure_detail(&io::Error::other("invalid report ZIP")),
                None
            );
            let invalid = pack(request(&temp()?.0)).unwrap_err();
            assert_eq!(failure_detail(invalid.as_ref()), None);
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
            let expected = crate::report_shard_verify::runtime::io_message(
                &File::open(&path).unwrap_err(),
                &path,
            );
            assert_eq!(error.to_string(), expected);
            assert_eq!(
                failure_detail(error.as_ref()),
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
                let error = archive(req, &dir.0, &BTreeMap::new(), &BTreeMap::new()).unwrap_err();
                failure_detail(error.as_ref()).unwrap()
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
            for name in [
                "",
                "A/B",
                "X\0Y",
                "../../input",
                "Bad.Name+",
                ".A",
                "A..B",
                "A.",
                "D5.北",
            ] {
                let mut bad = request(Path::new("."));
                bad.members = vec![name.to_owned()];
                assert_eq!(
                    pack(bad).unwrap_err().to_string(),
                    "invalid Report module path"
                );
            }
            let mut bad = request(Path::new("."));
            bad.report_facts.insert("Other".into());
            assert_eq!(
                pack(bad).unwrap_err().to_string(),
                "Report facts must belong to this Report unit"
            );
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
        fn pax_preserves_long_member_names() -> Result<()> {
            for name in ["x".repeat(101), "D5.A_1.b-c".repeat(16)] {
                let mut bytes = vec![];
                assert_eq!(write_header(&mut bytes, &name, 0o644, 3)?, 1536);
                bytes.extend_from_slice(b"abc");
                pad(&mut bytes, 3)?;
                bytes.extend_from_slice(&[0; 1024]);
                let mut archive = tar::Archive::new(&bytes[..]);
                let mut entries = archive.entries()?;
                let mut file = entries.next().unwrap()?;
                assert_eq!(file.path()?.as_ref(), Path::new(&name));
                let mut body = Vec::new();
                file.read_to_end(&mut body)?;
                assert_eq!(body, b"abc");
                assert!(entries.next().is_none());
            }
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
                    Row {
                        build: "build",
                        paths: vec![name.into()],
                        report_facts: None,
                        classification: None,
                        report: true,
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
        fn shard_names_and_build_paths_match_the_reader() {
            for name in ["A_1.b-c", "0.-", "D5.Root"] {
                assert!(crate::publication_bytes::valid_name(name));
            }
            assert_eq!(posix("./lib//lean/./A/"), "lib/lean/A");
            assert_eq!(posix("."), ".");
            assert_eq!(posix("//server/../x/"), "//server/../x");
        }
    }
}
