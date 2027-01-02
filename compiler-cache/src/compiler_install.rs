//! Verify one compiler archive and install only the requested members.
//! The caller owns publication lookup, checkout checks and conflict policy.
use crate::publication_policy::{equal_bytes, lowercase_hex};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (regular && named && size>0 && size<=134217728)
))]
pub(crate) fn manifest_allowed(regular: bool, named: bool, size: u64) -> bool {
    regular && named && size > 0 && size <= 134217728
}

// A staged selection can reach backend verification only after both fresh
// observations succeed. Archive inspection precedes the first observation.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires before.requires(()), stage.requires(()), after.requires(()),
    ensures match result {
        Ok(value) => before.ensures((), Ok(())) && stage.ensures((), Ok(value))
            && after.ensures((), Ok(())),
        Err(e) => before.ensures((), Err(e)) ||
            (before.ensures((), Ok(())) && (stage.ensures((), Err(e)) ||
                ((exists|v: T| #[trigger] stage.ensures((), Ok(v))) && after.ensures((), Err(e))))),
    },
))]
fn checked_stage<T, E>(
    before: impl FnOnce() -> Result<(), E>,
    stage: impl FnOnce() -> Result<T, E>,
    after: impl FnOnce() -> Result<(), E>,
) -> Result<T, E> {
    before()?;
    let value = stage()?;
    after()?;
    Ok(value)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok ==> uploaded && size > 0 && digest@.len() == 64,
    ok ==> forall|i: int| 0 <= i < 64 ==>
        (('0' as u8) <= (#[trigger] digest@[i]) <= ('9' as u8)
         || ('a' as u8) <= digest@[i] <= ('f' as u8))
))]
pub(crate) fn receipt_metadata(uploaded: bool, size: u64, digest: &[u8]) -> bool {
    uploaded && size > 0 && lowercase_hex(digest, 64)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (size>0 && size==actual && expected@==digest@)
))]
fn payload_matches(size: u64, actual: u64, expected: &[u8], digest: &[u8]) -> bool {
    size > 0 && size == actual && equal_bytes(expected, digest)
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (magic==0x1f8b0808 && end==0 && name@.len()==64 && name@==fingerprint@)
))]
pub(crate) fn unit_header(magic: u32, end: u8, name: &[u8], fingerprint: &[u8]) -> bool {
    magic == 0x1f8b0808 && end == 0 && name.len() == 64 && equal_bytes(name, fingerprint)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (supported && regular && expected > 0 && actual == expected)
))]
fn archive_allowed(supported: bool, regular: bool, expected: u64, actual: u64) -> bool {
    supported && regular && expected > 0 && actual == expected
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (regular && listed_once)))]
fn inventory_entry(regular: bool, listed_once: bool) -> bool {
    regular && listed_once
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (regular && expected == written)
))]
fn staged_output(regular: bool, expected: u64, written: u64) -> bool {
    regular && expected == written
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (verified && pending == 0)
))]
fn stage_complete(verified: bool, pending: usize) -> bool {
    verified && pending == 0
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (plugin || variants || conditional)
))]
fn backend_required(plugin: bool, variants: bool, conditional: bool) -> bool {
    plugin || variants || conditional
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (complete && matching && valid)
))]
fn backend_checked(complete: bool, matching: bool, valid: bool) -> bool {
    complete && matching && valid
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (trace && (has_extra || conditional || plugin))
))]
fn compare_trace(trace: bool, has_extra: bool, conditional: bool, plugin: bool) -> bool {
    trace && (has_extra || conditional || plugin)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (conflicts == 0)
))]
fn restore_module(conflicts: usize) -> bool {
    conflicts == 0
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (!primary && !root)
))]
fn distinct_overlay(primary: bool, root: bool) -> bool {
    !primary && !root
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (reserve as int + needed as int <= available as int)
))]
fn restore_space(available: u64, reserve: u64, needed: u64) -> bool {
    available >= reserve && available - reserve >= needed
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (!seed || (!bitcode && !plugin && !extra))
))]
fn seed_payload(seed: bool, bitcode: bool, plugin: bool, extra: bool) -> bool {
    !seed || (!bitcode && !plugin && !extra)
}

enum RestoreChoice {
    Use,
    Skip,
    Reject,
}

#[cfg_attr(verus_keep_ghost,verus_spec(choice => ensures
    (choice is Use) == complete,
    (choice is Skip) == (!complete && candidate),
    (choice is Reject) == (!complete && !candidate)
))]
fn output_choice(complete: bool, candidate: bool) -> RestoreChoice {
    if complete {
        RestoreChoice::Use
    } else if candidate {
        RestoreChoice::Skip
    } else {
        RestoreChoice::Reject
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (values && ((multi && count == 3) || (!multi && count == 1)))
))]
fn trace_libraries(multi: bool, count: usize, values: bool) -> bool {
    values && count == if multi { 3 } else { 1 }
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == ((!required || present) && (!present || hash))
))]
fn compiler_output(required: bool, present: bool, hash: bool) -> bool {
    (!required || present) && (!present || hash)
}

#[cfg_attr(verus_keep_ghost,verus_spec(choice => ensures
    (choice is Use) == (build && plugin && (extras || (conditional && plain))),
    (choice is Skip) == (!(choice is Use) && candidate),
    (choice is Reject) == (!(choice is Use) && !candidate)
))]
fn restore_choice(
    build: bool,
    plugin: bool,
    extras: bool,
    conditional: bool,
    plain: bool,
    candidate: bool,
) -> RestoreChoice {
    output_choice(
        build && plugin && (extras || (conditional && plain)),
        candidate,
    )
}

#[cfg_attr(verus_keep_ghost,verus_spec(ok => ensures
    ok == (primary || (candidate && fallback))
))]
fn requested_owner(primary: bool, candidate: bool, fallback: bool) -> bool {
    primary || (candidate && fallback)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::compiler_paths::{
        archive_owner,
        runtime::{declared_paths, plugin_paths},
    };
    use serde_json::Value;
    use sha2::{Digest, Sha256};
    use std::{
        collections::{BTreeMap, BTreeSet},
        env, fs, io,
        path::{Path, PathBuf},
    };
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    use serde::{Deserialize, Serialize};
    use std::path::Component;
    pub(crate) fn clean_path(p: &Path) -> Result<()> {
        if p.as_os_str().is_empty()
            || !p.components().all(|c| matches!(c, Component::Normal(_)))
            || p.to_str().is_none_or(|s| s.contains(['\r', '\n']))
        {
            return Err(format!("invalid source path {}", p.display()).into());
        }
        Ok(())
    }

    // Struct field order is the seven-element tuple in deployed compiler plans.
    #[derive(Serialize, Deserialize)]
    pub(crate) struct Module {
        pub(crate) package: String,
        pub(crate) source: PathBuf,
        pub(crate) build: PathBuf,
        pub(crate) extra_builds: Vec<PathBuf>,
        pub(crate) conditional_backends: bool,
        pub(crate) shared_builds: Vec<PathBuf>,
        pub(crate) plugin_input: bool,
    }

    impl Module {
        pub(crate) fn check(&self) -> Result<()> {
            clean_path(&self.source)?;
            for build in std::iter::once(&self.build)
                .chain(&self.extra_builds)
                .chain(&self.shared_builds)
            {
                if build != Path::new(".") {
                    clean_path(build)?;
                }
            }
            if self.package.is_empty() {
                return Err("missing compiler package".into());
            }
            Ok(())
        }
    }
    pub(crate) fn field<'a>(row: &'a Value, key: &str) -> Result<&'a str> {
        row[key]
            .as_str()
            .ok_or_else(|| format!("invalid {key}").into())
    }

    pub(crate) fn verified_reader(
        mut file: impl std::io::Read,
        size: u64,
        digest: &str,
    ) -> Result<bool> {
        let mut hasher = Sha256::new();
        let actual = std::io::copy(&mut file, &mut hasher)?;
        let computed = format!("{:x}", hasher.finalize());
        Ok(payload_matches(
            size,
            actual,
            digest.as_bytes(),
            computed.as_bytes(),
        ))
    }

    pub(crate) fn check_header(mut file: impl std::io::Read, fp: &str) -> Result<()> {
        let mut header = [0u8; 75];
        file.read_exact(&mut header)?;
        if !unit_header(
            u32::from_be_bytes(header[..4].try_into()?),
            header[74],
            &header[10..74],
            fp.as_bytes(),
        ) {
            return Err("compiler unit header differs from requested inputs".into());
        }
        Ok(())
    }

    pub(crate) fn archive_unit(row: &Value) -> Result<Option<&str>> {
        let asset = field(row, "asset")?;
        if asset.starts_with("compiler-unit-") {
            let fp = field(row, "fingerprint")?;
            if !lowercase_hex(fp.as_bytes(), 64) || asset != format!("compiler-unit-{fp}.tar.gz") {
                return Err("invalid compiler unit identity".into());
            }
            Ok(Some(fp))
        } else if field(row, "version")? == "actions-cache" {
            Err("missing compiler unit fingerprint".into())
        } else {
            Ok(None)
        }
    }

    pub(crate) struct RestoreRequest {
        pub(crate) members: Vec<String>,
        pub(crate) candidates: bool,
        pub(crate) lake_seeds: BTreeSet<String>,
    }

    pub(crate) struct TraceOutputs {
        multi: bool,
        ir: bool,
        signature: bool,
        bitcode: bool,
    }

    impl TraceOutputs {
        pub(crate) fn read(reader: impl std::io::Read) -> Option<Self> {
            let trace: Value = serde_json::from_reader(std::io::BufReader::new(reader)).ok()?;
            let outputs = trace.get("outputs")?.as_object()?;
            let multi = outputs.get("m") == Some(&Value::Bool(true));
            let libraries = outputs.get("o")?.as_array()?;
            let nonempty = |v: &Value| v.as_str().is_some_and(|s| !s.is_empty());
            let values = libraries.iter().all(nonempty)
                && nonempty(outputs.get("i")?)
                && nonempty(outputs.get("c")?);
            trace_libraries(multi, libraries.len(), values).then(|| Self {
                multi,
                ir: outputs.contains_key("r"),
                signature: outputs.contains_key("rs"),
                bitcode: outputs.contains_key("b"),
            })
        }

        fn complete(&self, lib: &str, ir: &str, paths: &BTreeSet<&str>) -> bool {
            [
                (lib, "olean", true),
                (lib, "ilean", true),
                (ir, "c", true),
                (lib, "olean.server", self.multi),
                (lib, "olean.private", self.multi),
                (lib, "ir", self.ir),
                (lib, "ir.sig", self.signature),
                (ir, "bc", self.bitcode),
            ]
            .into_iter()
            .all(|(stem, suffix, required)| {
                let path = format!("{stem}.{suffix}");
                compiler_output(
                    required,
                    paths.contains(path.as_str()),
                    paths.contains(format!("{path}.hash").as_str()),
                )
            })
        }
    }

    pub(crate) fn complete_outputs(
        name: &str,
        entry: &Value,
        paths: &BTreeSet<&str>,
        traces: &BTreeMap<Vec<u8>, TraceOutputs>,
    ) -> bool {
        let stem = name.replace('.', "/");
        std::iter::once(&entry["build"])
            .chain(entry["extra_builds"].as_array().into_iter().flatten())
            .all(|build| {
                let Some(root) = build.as_str() else {
                    return false;
                };
                let prefix = if root == "." {
                    String::new()
                } else {
                    format!("{root}/")
                };
                let lib = format!("{prefix}lib/lean/{stem}");
                let trace = format!("{lib}.trace");
                paths.contains(trace.as_str())
                    && traces
                        .get(trace.as_bytes())
                        .is_some_and(|t| t.complete(&lib, &format!("{prefix}ir/{stem}"), paths))
            })
    }

    struct Selection {
        files: BTreeMap<String, Value>,
        skipped: bool,
    }

    fn selected_files(
        request: &RestoreRequest,
        traces: &BTreeMap<Vec<u8>, TraceOutputs>,
        owner: impl Fn(&str) -> (bool, bool),
        manifest: &BTreeMap<String, Value>,
        modules: &Value,
        scoped: bool,
    ) -> Result<Selection> {
        let mut selected = BTreeMap::new();
        let mut skipped = BTreeSet::new();
        for name in &request.members {
            let seed = request.lake_seeds.contains(name);
            let candidate = request.candidates || seed;
            if selected.contains_key(name) || skipped.contains(name) {
                return Err("repeated restore member".into());
            }
            let (primary, fallback) = owner(name);
            if !requested_owner(primary, request.candidates, fallback) {
                return Err("compiler archive does not own requested member".into());
            }
            let module = modules.get(name).ok_or("missing compiler worker module")?;
            let entry = manifest
                .get(name)
                .ok_or("requested member missing from archive")?;
            let empty = serde_json::json!([]);
            let extra = entry.get("extra_builds").unwrap_or(&empty);
            let plugin = entry
                .get("plugin_input")
                .and_then(Value::as_bool)
                .unwrap_or(false);
            match restore_choice(
                entry["build"] == module["build"],
                module["plugin_input"] == plugin,
                module["extra_builds"] == *extra,
                module["conditional_backends"] == true,
                *extra == empty,
                candidate,
            ) {
                RestoreChoice::Use => (),
                RestoreChoice::Skip => {
                    skipped.insert(name);
                    continue;
                }
                RestoreChoice::Reject => {
                    return Err(format!("compiler layout differs for {name}").into());
                }
            }
            let local = declared_paths(name, entry, true, false)?;
            let mut paths = BTreeSet::new();
            for item in entry["paths"].as_array().ok_or("missing archive paths")? {
                let path = item.as_str().ok_or("invalid archive path")?;
                if !local.contains(path) {
                    return Err("compiler plugin belongs to another platform".into());
                }
                if !path.starts_with("lean-inspector/modules/") {
                    paths.insert(path);
                }
            }
            if !seed_payload(
                seed,
                paths.iter().any(|p| p.ends_with(".bc")),
                plugin,
                *extra != empty,
            ) {
                skipped.insert(name);
                continue;
            }
            if request.candidates
                && plugin
                && !plugin_paths(name, field(entry, "build")?, false)
                    .iter()
                    .all(|p| paths.contains(p.as_str()))
            {
                skipped.insert(name);
                continue;
            }
            match output_choice(
                complete_outputs(name, entry, &paths, traces),
                candidate && !scoped,
            ) {
                RestoreChoice::Use => (),
                RestoreChoice::Skip => {
                    skipped.insert(name);
                    continue;
                }
                RestoreChoice::Reject => {
                    return Err(format!("invalid compiler outputs for {name}").into());
                }
            }
            selected.insert(name.clone(), serde_json::json!(paths));
        }
        Ok(Selection {
            files: selected,
            skipped: !skipped.is_empty(),
        })
    }

    #[derive(Default)]
    pub(crate) struct BackendChecks {
        hashes: BTreeMap<PathBuf, String>,
        plugins: Vec<PathBuf>,
    }

    impl BackendChecks {
        fn claim(
            &mut self,
            root: &std::path::Path,
            file: &str,
            suffix: &str,
            value: &Value,
        ) -> Result<()> {
            let digest = value
                .as_str()
                .and_then(|s| s.strip_suffix(&format!(".{suffix}")))
                .filter(|s| lowercase_hex(s.as_bytes(), 16))
                .ok_or_else(|| format!("invalid Lake output descriptor for {file}"))?;
            if fs::read(root.join(format!("{file}.hash")))? != digest.as_bytes() {
                return Err(format!("Lake sidecar differs for {file}").into());
            }
            self.hashes.insert(root.join(file), digest.into());
            Ok(())
        }

        pub(crate) fn collect(
            &mut self,
            root: &std::path::Path,
            name: &str,
            member: &Value,
            conditional: bool,
            paths: &Value,
        ) -> Result<()> {
            let plugin = member["plugin_input"] == true;
            let extra = member["extra_builds"].as_array().filter(|v| !v.is_empty());
            if !backend_required(plugin, extra.is_some(), conditional) {
                return Ok(());
            }
            let primary = field(member, "build")?;
            let mut remaining = paths
                .as_array()
                .ok_or("missing staged paths")?
                .iter()
                .map(|p| p.as_str().ok_or("invalid staged path"))
                .collect::<std::result::Result<BTreeSet<_>, _>>()?;
            if plugin {
                for path in plugin_paths(name, primary, false) {
                    if !remaining.remove(path.as_str()) {
                        return Err(format!("missing native plugin output {path}").into());
                    }
                    if let Some(file) = path.strip_suffix(".trace") {
                        let suffix = if file.ends_with(".c.o.export") {
                            "o"
                        } else {
                            env::consts::DLL_EXTENSION
                        };
                        let trace = root.join(&path);
                        let metadata: Value = serde_json::from_slice(&fs::read(&trace)?)?;
                        self.claim(root, file, suffix, &metadata["outputs"])?;
                        self.plugins.push(trace);
                    }
                }
            }
            if extra.is_none() && !conditional {
                return Ok(());
            }
            let stem = name.replace('.', "/");
            for build in std::iter::once(&member["build"]).chain(extra.into_iter().flatten()) {
                let build = build.as_str().ok_or("invalid build")?;
                let prefix = if build == "." {
                    String::new()
                } else {
                    format!("{build}/")
                };
                let trace = format!("{prefix}lib/lean/{stem}.trace");
                remaining.remove(trace.as_str());
                let metadata: Value = serde_json::from_slice(&fs::read(root.join(&trace))?)?;
                let outputs = &metadata["outputs"];
                let libraries = outputs["o"].as_array().ok_or("missing olean outputs")?;
                let descriptors = ["olean", "olean.server", "olean.private"]
                    .into_iter()
                    .zip(libraries)
                    .chain([("ilean", &outputs["i"]), ("c", &outputs["c"])])
                    .chain(
                        [("rs", "ir.sig"), ("r", "ir"), ("b", "bc")]
                            .into_iter()
                            .filter_map(|(key, suffix)| outputs.get(key).map(|v| (suffix, v))),
                    );
                for (suffix, description) in descriptors {
                    let dir = if matches!(suffix, "c" | "bc") {
                        "ir"
                    } else {
                        "lib/lean"
                    };
                    let file = format!("{prefix}{dir}/{stem}.{suffix}");
                    if !remaining.remove(file.as_str())
                        || !remaining.remove(format!("{file}.hash").as_str())
                    {
                        return Err(format!("missing staged compiler output {file}").into());
                    }
                    self.claim(root, &file, suffix, description)?;
                }
            }
            if !remaining.is_empty() {
                return Err(format!("untraced compiler outputs for {name}").into());
            }
            Ok(())
        }

        pub(crate) fn verify(
            self,
            read: impl FnOnce(&[&PathBuf], &[&PathBuf]) -> Result<Vec<String>>,
        ) -> Result<()> {
            if self.hashes.is_empty() {
                return Ok(());
            }
            let files: Vec<_> = self.hashes.keys().collect();
            let traces: Vec<_> = self.plugins.iter().collect();
            let actual = read(&files, &traces)?;
            if actual.len() != files.len() + traces.len() {
                return Err("incomplete Lake readings".into());
            }
            let (hashes, statuses) = actual.split_at(files.len());
            if !backend_checked(
                statuses.len() == traces.len(),
                hashes.iter().eq(self.hashes.values()),
                statuses.iter().all(|s| s == "valid"),
            ) {
                return Err("staged compiler output or plugin trace differs from Lake".into());
            }
            Ok(())
        }
    }

    pub(crate) fn check_space(dir: &std::path::Path, bytes: u64) -> Result<()> {
        check_allocation(rustix::fs::statvfs(dir)?, bytes)
    }

    fn check_allocation(stat: rustix::fs::StatVfs, bytes: u64) -> Result<()> {
        let reserve = match env::var("LEAN_CACHE_COMPILER_RESTORE_MIN_FREE_MIB") {
            Ok(v) => v.parse::<u64>()?,
            Err(env::VarError::NotPresent) => 512,
            Err(err) => return Err(err.into()),
        }
        .checked_mul(1024 * 1024)
        .ok_or("compiler reserve overflow")?;
        let block = stat.f_frsize;
        if block == 0 {
            return Err("invalid compiler filesystem block size".into());
        }
        let needed = bytes
            .div_ceil(block)
            .checked_mul(block)
            .ok_or("compiler allocation overflow")?;
        let free = stat.f_bavail.saturating_mul(block);
        if !restore_space(free, reserve, needed) {
            return Err(std::io::Error::from(rustix::io::Errno::NOSPC).into());
        }
        Ok(())
    }

    pub(crate) fn stage_selected(
        checked: &CheckedArchive,
        root: &std::path::Path,
        selected: &BTreeMap<String, Value>,
    ) -> Result<()> {
        use std::os::unix::fs::{DirBuilderExt, PermissionsExt};
        let mut pending = BTreeSet::new();
        for files in selected.values() {
            for file in files.as_array().ok_or("invalid selected files")? {
                pending.insert(file.as_str().ok_or("invalid selected file")?);
            }
        }
        let mut verified = true;
        // Reopen the private copy only after all traces and the inventory have passed.
        fs::DirBuilder::new().mode(0o700).create(root)?;
        let mut copy = &checked.copy;
        std::io::Seek::rewind(&mut copy)?;
        let mut tar = tar::Archive::new(flate2::read::GzDecoder::new(copy));
        for entry in tar.entries()? {
            let mut entry = entry?;
            let name = entry.path_bytes();
            let Some(path) = pending.take(std::str::from_utf8(&name)?) else {
                continue;
            };
            let target = root.join(path);
            check_space(root, entry.size())?;
            fs::create_dir_all(target.parent().ok_or("missing output parent")?)?;
            let mut output = fs::File::create_new(&target)?;
            let count = std::io::copy(&mut entry, &mut output)?;
            verified = staged_output(entry.header().entry_type().is_file(), entry.size(), count);
            if !verified {
                break;
            }
            output.set_permissions(fs::Permissions::from_mode(entry.header().mode()? & 0o777))?;
            if pending.is_empty() {
                break;
            }
        }
        if !stage_complete(verified, pending.len()) {
            return Err(if verified {
                "missing or unchecked staged compiler output"
            } else {
                "invalid staged compiler output"
            }
            .into());
        }
        Ok(())
    }

    // The compiler command and the Report worker share this installer but
    // present different diagnostics. Keep the evidence at the point of failure.
    #[derive(Debug)]
    pub(crate) enum ArtifactError {
        UnsafeLink(String),
        Digest,
    }

    impl std::fmt::Display for ArtifactError {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str(match self {
                Self::UnsafeLink(_path) => "unsafe local compiler link",
                Self::Digest => "compiler archive digest mismatch",
            })
        }
    }

    impl std::error::Error for ArtifactError {}

    fn local_match(
        dest: &std::path::Path,
        stage: &std::path::Path,
        path: &str,
        trace: bool,
    ) -> Result<Option<bool>> {
        use rustix::fs::{AtFlags, FileType, Mode, OFlags};

        use rustix::fs::{open, openat, statat};
        use rustix::io::Errno;
        let flags = OFlags::RDONLY | OFlags::CLOEXEC | OFlags::NOFOLLOW;
        let mut dir = match open(dest, flags | OFlags::DIRECTORY, Mode::empty()) {
            Err(Errno::NOENT) => return Ok(None),
            other => other?,
        };
        let relative = std::path::Path::new(path);
        for component in relative.parent().ok_or("missing local parent")?.iter() {
            dir = match openat(&dir, component, flags | OFlags::DIRECTORY, Mode::empty()) {
                Err(Errno::NOENT) => return Ok(None),
                other => other?,
            };
        }
        let base = relative.file_name().ok_or("invalid local file")?;
        let info = match statat(&dir, base, AtFlags::SYMLINK_NOFOLLOW) {
            Err(Errno::NOENT) => return Ok(None),
            other => other?,
        };
        match FileType::from_raw_mode(info.st_mode) {
            FileType::Symlink => return Err(ArtifactError::UnsafeLink(path.to_owned()).into()),
            FileType::RegularFile => (),
            _ => return Ok(Some(false)),
        }
        let local = fs::File::from(openat(&dir, base, flags | OFlags::NONBLOCK, Mode::empty())?);
        if !local.metadata()?.is_file() {
            return Err("changed local compiler output".into());
        }
        let staged = fs::File::open(stage.join(relative))?;
        if trace {
            let Ok(existing) = serde_json::from_reader::<_, Value>(std::io::BufReader::new(local))
            else {
                return Ok(Some(false));
            };
            let published: Value = serde_json::from_reader(std::io::BufReader::new(staged))?;
            return Ok(Some(
                published["depHash"].is_string()
                    && ["schemaVersion", "depHash", "outputs"]
                        .iter()
                        .all(|key| existing[*key] == published[*key]),
            ));
        }
        let digest = |mut file: fs::File| -> Result<_> {
            let mut hash = Sha256::new();
            std::io::copy(&mut file, &mut hash)?;
            Ok(hash.finalize())
        };
        Ok(Some(
            local.metadata()?.len() == staged.metadata()?.len()
                && digest(local)? == digest(staged)?,
        ))
    }

    pub(crate) fn copy_overlay(
        source_root: &std::path::Path,
        dest: &std::path::Path,
        source: &std::path::Path,
        target: &std::path::Path,
        checkpoint: impl Fn() -> io::Result<()>,
    ) -> Result<()> {
        use rustix::fs::{AtFlags, FileType, Mode, OFlags};

        use rustix::fs::{mkdirat, open, openat, renameat, statat, unlinkat};
        use rustix::io::Errno;
        let flags = OFlags::DIRECTORY | OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::CLOEXEC;
        let parent = |path: &std::path::Path, create: bool| -> Result<_> {
            let mut dir = open(
                if create { dest } else { source_root },
                flags,
                Mode::empty(),
            )?;
            for part in path.parent().ok_or("invalid compiler path")?.iter() {
                dir = match openat(&dir, part, flags, Mode::empty()) {
                    Err(Errno::NOENT) if create => {
                        match mkdirat(&dir, part, Mode::from_raw_mode(0o777)) {
                            Ok(()) | Err(Errno::EXIST) => (),
                            Err(e) => return Err(e.into()),
                        }
                        openat(&dir, part, flags, Mode::empty())?
                    }
                    other => other?,
                };
            }
            Ok(dir)
        };
        let mut input = fs::File::from(openat(
            parent(source, false)?,
            source.file_name().ok_or("missing source name")?,
            OFlags::RDONLY | OFlags::CLOEXEC | OFlags::NOFOLLOW | OFlags::NONBLOCK,
            Mode::empty(),
        )?);
        let meta = input.metadata()?;
        if !meta.is_file() {
            return Err("invalid ordinary compiler output".into());
        }
        let dir = parent(target, true)?;
        let name = target.file_name().ok_or("missing overlay name")?;
        match statat(&dir, name, AtFlags::SYMLINK_NOFOLLOW) {
            Ok(info) if FileType::from_raw_mode(info.st_mode) == FileType::RegularFile => (),
            Err(Errno::NOENT) => (),
            _ => return Err("unsafe shared compiler output".into()),
        }
        check_allocation(rustix::fs::fstatvfs(&dir)?, meta.len())?;
        let temp = format!(".shared-compiler-{}", std::process::id());
        let mut out = fs::File::from(openat(
            &dir,
            temp.as_str(),
            OFlags::CREATE | OFlags::EXCL | OFlags::WRONLY | OFlags::CLOEXEC,
            Mode::from_raw_mode(0o600),
        )?);
        let copied = (|| -> Result<()> {
            if std::io::copy(&mut input, &mut out)? != meta.len() {
                return Err("ordinary compiler output changed".into());
            }
            out.set_permissions(meta.permissions())?;
            out.set_times(
                fs::FileTimes::new()
                    .set_accessed(meta.accessed()?)
                    .set_modified(meta.modified()?),
            )?;
            checkpoint()?;
            renameat(&dir, temp.as_str(), &dir, name)?;
            Ok(())
        })();
        if copied.is_err() {
            let _ = unlinkat(&dir, temp.as_str(), AtFlags::empty());
        }
        copied
    }

    pub(crate) fn add_overlays(
        overlays: &mut BTreeMap<PathBuf, PathBuf>,
        module: &Value,
        files: &Value,
    ) -> Result<()> {
        let primary = std::path::Path::new(field(module, "build")?);
        for overlay in module["shared_builds"]
            .as_array()
            .ok_or("missing shared builds")?
        {
            let overlay = std::path::Path::new(overlay.as_str().ok_or("invalid shared build")?);
            if !distinct_overlay(overlay == primary, overlay == std::path::Path::new(".")) {
                return Err("shared compiler output overlaps ordinary build".into());
            }
            for item in files.as_array().ok_or("missing staged paths")? {
                let path = std::path::Path::new(item.as_str().ok_or("invalid staged path")?);
                let relative = if primary == std::path::Path::new(".") {
                    path
                } else {
                    path.strip_prefix(primary)?
                };
                let target = overlay.join(relative);
                if target == path || overlays.insert(target, path.to_owned()).is_some() {
                    return Err("overlapping shared compiler outputs".into());
                }
            }
        }
        Ok(())
    }

    pub(crate) fn check_overlays(
        overlays: &BTreeMap<PathBuf, PathBuf>,
        manifest: &BTreeMap<String, Value>,
    ) -> Result<()> {
        if !overlays.is_empty() {
            for member in manifest.values() {
                for file in member["paths"].as_array().ok_or("missing compiler paths")? {
                    let path = std::path::Path::new(file.as_str().ok_or("invalid compiler path")?);
                    if overlays.contains_key(path) {
                        return Err("shared target is an ordinary compiler output".into());
                    }
                }
            }
        }
        Ok(())
    }

    pub(crate) struct Installed {
        pub(crate) restored: BTreeSet<String>,
        pub(crate) conflicts: Vec<String>,
        pub(crate) skipped: bool,
    }

    fn install_selected(
        dest: &std::path::Path,
        stage: &std::path::Path,
        selection: Selection,
        manifest: &BTreeMap<String, Value>,
        modules: &Value,
        verify: impl FnOnce() -> Result<()>,
        checkpoint: impl Fn() -> io::Result<()>,
        mut accepted: impl FnMut(&str, &Value) -> Result<()>,
    ) -> Result<Installed> {
        let mut install = BTreeSet::new();
        let mut restored = BTreeSet::new();
        let mut conflicts = Vec::new();
        let mut overlays = BTreeMap::new();
        for (name, files) in &selection.files {
            let module = &modules[name];
            let extra = manifest[name]["extra_builds"]
                .as_array()
                .is_some_and(|v| !v.is_empty());
            let mut missing = BTreeSet::new();
            let mut blocked = 0;
            for item in files.as_array().ok_or("missing staged paths")? {
                let path = item.as_str().ok_or("invalid staged path")?;
                let trace = compare_trace(
                    path.ends_with(".trace"),
                    extra,
                    module["conditional_backends"] == true,
                    module["plugin_input"] == true,
                );
                match local_match(dest, stage, path, trace)? {
                    None => {
                        missing.insert(path.to_owned());
                    }
                    Some(false) => blocked += 1,
                    Some(true) => (),
                }
            }
            if restore_module(blocked) {
                add_overlays(&mut overlays, module, files)?;
                install.extend(missing);
                restored.insert(name.clone());
            } else {
                conflicts.push(name.clone());
            }
        }
        check_overlays(&overlays, manifest)?;
        verify()?;
        checkpoint()?;
        crate::scoped_install::install(dest, stage, &install, &checkpoint)?;
        for (target, source) in overlays {
            checkpoint()?;
            copy_overlay(dest, dest, &source, &target, &checkpoint)?;
        }
        // Only selected files that passed local comparison and installation
        // are eligible for the final worker's cumulative cleanup.
        for name in &restored {
            accepted(name, &selection.files[name])?;
        }
        Ok(Installed {
            restored,
            conflicts,
            skipped: selection.skipped,
        })
    }

    pub(crate) struct CheckedArchive {
        copy: fs::File,
        pub(crate) manifest: BTreeMap<String, Value>,
        traces: BTreeMap<Vec<u8>, TraceOutputs>,
    }

    pub(crate) fn validate_metadata(row: &Value, info: &fs::Metadata) -> Result<()> {
        let size = row["bytes"].as_u64().ok_or("missing archive size")?;
        let digest = field(row, "sha256")?;
        let kind = row
            .get("artifact_kind")
            .map_or(Some("combined"), Value::as_str);
        if !archive_allowed(
            matches!(kind, Some("combined" | "compiler")),
            info.is_file(),
            size,
            info.len(),
        ) || !receipt_metadata(true, size, digest.as_bytes())
        {
            return Err("invalid compiler archive metadata".into());
        }
        Ok(())
    }

    pub(crate) fn inspect_archive(
        row: &Value,
        mut copy: fs::File,
        compiler: bool,
    ) -> Result<CheckedArchive> {
        use std::io::{Read, Seek};
        validate_metadata(row, &copy.metadata()?)?;
        let kind = row
            .get("artifact_kind")
            .map_or(Some("combined"), Value::as_str);
        let size = row["bytes"].as_u64().ok_or("missing archive size")?;
        copy.rewind()?;
        if !verified_reader(&mut copy, size, field(row, "sha256")?)? {
            return Err(ArtifactError::Digest.into());
        }
        if let Some(fp) = archive_unit(row)? {
            copy.rewind()?;
            check_header(&mut copy, fp)?;
        }
        copy.rewind()?;
        let mut tar = tar::Archive::new(flate2::read::GzDecoder::new(&mut copy));
        let mut entries = tar.entries()?;
        let mut first = entries.next().ok_or("missing shard manifest")??;
        if !manifest_allowed(
            first.header().entry_type().is_file(),
            first.path_bytes().as_ref() == b"shard-members.json",
            first.size(),
        ) {
            return Err("invalid shard manifest".into());
        }
        let manifest: BTreeMap<String, Value> = serde_json::from_reader(&mut first)?;
        let names = row["members"]
            .as_array()
            .ok_or("missing compiler members")?;
        let indexed = names
            .iter()
            .map(|n| n.as_str().ok_or("invalid member"))
            .collect::<std::result::Result<BTreeSet<_>, _>>()?;
        if indexed.is_empty()
            || indexed.len() != names.len()
            || !indexed
                .iter()
                .copied()
                .eq(manifest.keys().map(String::as_str))
        {
            return Err("wrong compiler archive members".into());
        }
        crate::compiler_paths::runtime::provenance(row, &manifest[*indexed.first().unwrap()])?;
        let mut paths = BTreeSet::new();
        for (name, member) in &manifest {
            if !name.split('.').all(|p| {
                !p.is_empty()
                    && p.bytes()
                        .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
            }) {
                return Err("invalid compiler module name".into());
            }
            let files = member["paths"]
                .as_array()
                .filter(|v| !v.is_empty())
                .ok_or("empty compiler file inventory")?;
            let allowed = declared_paths(name, member, kind == Some("combined"), true)?;
            for file in files {
                let path = file.as_str().ok_or("invalid compiler path")?;
                if !archive_owner(allowed.contains(path), paths.insert(path.as_bytes())) {
                    return Err("unsafe or repeated compiler file".into());
                }
            }
        }
        let mut traces = BTreeMap::new();
        for entry in entries {
            let mut entry = entry?;
            if !inventory_entry(
                entry.header().entry_type().is_file(),
                paths.remove(entry.path_bytes().as_ref()),
            ) {
                return Err("invalid compiler archive entry".into());
            }
            let size = entry.size();
            let mut stream = (&mut entry).take(size);
            if compiler && stream.get_ref().path_bytes().ends_with(b".trace") {
                // Bad output metadata only affects a selected module. Always drain the entry.
                if let Some(outputs) = TraceOutputs::read(&mut stream) {
                    traces.insert(stream.get_ref().path_bytes().into_owned(), outputs);
                }
            }
            std::io::copy(&mut stream, &mut std::io::sink())?;
            if stream.limit() != 0 {
                return Err("truncated compiler archive".into());
            }
        }
        if !paths.is_empty() {
            return Err("missing compiler archive entries".into());
        }
        std::io::copy(&mut tar.into_inner(), &mut std::io::sink())?;
        Ok(CheckedArchive {
            copy,
            manifest,
            traces,
        })
    }

    // Compiler workers and protected Report lanes supply their own immutable
    // layout, authority checks and Lake transport. Never select a new version here.
    pub(crate) struct Shard<'a> {
        pub(crate) row: &'a Value,
        pub(crate) modules: &'a Value,
        pub(crate) request: &'a RestoreRequest,
        pub(crate) dest: &'a Path,
        pub(crate) scratch: &'a Path,
    }

    impl Shard<'_> {
        pub(crate) fn install(
            &self,
            archive: fs::File,
            owner: impl Fn(&str) -> (bool, bool),
            recheck: impl Fn() -> Result<()>,
            read: impl FnOnce(&[&PathBuf], &[&PathBuf]) -> Result<Vec<String>>,
            verify: impl FnOnce() -> Result<()>,
            checkpoint: impl Fn() -> io::Result<()>,
            accepted: impl FnMut(&str, &Value) -> Result<()>,
        ) -> Result<Installed> {
            self.install_mode(
                archive, owner, recheck, read, verify, checkpoint, accepted, false,
            )
        }

        // A scoped Lake seed may import a plain primary variant from a richer
        // historical build. Validate its bytes and its Lake trace before adoption.
        #[allow(dead_code)]
        pub(crate) fn install_scoped(
            &self,
            archive: fs::File,
            read: impl FnOnce(&[&PathBuf], &[&PathBuf]) -> Result<Vec<String>>,
            checkpoint: impl Fn() -> io::Result<()>,
        ) -> Result<Installed> {
            self.install_mode(
                archive,
                |_| (true, false),
                || Ok(()),
                read,
                || Ok(()),
                checkpoint,
                |_, _| Ok(()),
                true,
            )
        }

        fn install_mode(
            &self,
            archive: fs::File,
            owner: impl Fn(&str) -> (bool, bool),
            recheck: impl Fn() -> Result<()>,
            read: impl FnOnce(&[&PathBuf], &[&PathBuf]) -> Result<Vec<String>>,
            verify: impl FnOnce() -> Result<()>,
            checkpoint: impl Fn() -> io::Result<()>,
            accepted: impl FnMut(&str, &Value) -> Result<()>,
            scoped: bool,
        ) -> Result<Installed> {
            let mut checked = inspect_archive(self.row, archive, true)?;
            if scoped {
                for name in &self.request.lake_seeds {
                    let entry = checked.manifest.get_mut(name).ok_or("missing Lake seed")?;
                    if entry["plugin_input"] == true
                        || entry["build"] != self.modules[name]["build"]
                    {
                        continue;
                    }
                    // Filter only after authenticating every archived variant.
                    entry["extra_builds"] = serde_json::json!([]);
                    let allowed = declared_paths(name, entry, true, false)?;
                    entry["paths"]
                        .as_array_mut()
                        .ok_or("missing archive paths")?
                        .retain(|path| path.as_str().is_some_and(|p| allowed.contains(p)));
                }
            }
            if self.dest.is_symlink() {
                return Err("unsafe restore destination".into());
            }
            let root = self.scratch.join("selected");
            let modules = self.modules;
            let selection = checked_stage(
                &recheck,
                || {
                    let selection = selected_files(
                        self.request,
                        &checked.traces,
                        owner,
                        &checked.manifest,
                        modules,
                        scoped,
                    )?;
                    stage_selected(&checked, &root, &selection.files)?;
                    Ok(selection)
                },
                &recheck,
            )?;
            let mut checks = BackendChecks::default();
            for (name, files) in &selection.files {
                let seed = scoped && self.request.lake_seeds.contains(name);
                if seed {
                    let build = field(&checked.manifest[name], "build")?;
                    let stem = name.replace('.', "/");
                    checks
                        .plugins
                        .push(root.join(build).join(format!("lib/lean/{stem}.trace")));
                }
                checks.collect(
                    &root,
                    name,
                    &checked.manifest[name],
                    seed || modules[name]["conditional_backends"] == true,
                    files,
                )?;
            }
            checks.verify(read)?;
            install_selected(
                self.dest,
                &root,
                selection,
                &checked.manifest,
                modules,
                verify,
                checkpoint,
                accepted,
            )
        }
    }
    #[test]
    fn compiler_diagnostics_preserve_link_and_digest_failures() -> Result<()> {
        let root = crate::observer_io::Scratch::named(&env::temp_dir(), "compiler-link-test")?;
        std::os::unix::fs::symlink("missing", root.0.join("A.olean"))?;
        let err = local_match(&root.0, &root.0, "A.olean", false).unwrap_err();
        assert_eq!(err.to_string(), "unsafe local compiler link");
        assert!(
            matches!(err.downcast_ref::<ArtifactError>(), Some(ArtifactError::UnsafeLink(path)) if path == "A.olean")
        );
        assert_eq!(
            ArtifactError::Digest.to_string(),
            "compiler archive digest mismatch"
        );
        Ok(())
    }

    #[test]
    fn failed_observations_and_staging_preserve_the_first_error() {
        use std::cell::RefCell;
        for fail in [Some("before"), Some("stage"), Some("after"), None] {
            let calls = RefCell::new(Vec::new());
            let step = |label| {
                calls.borrow_mut().push(label);
                if Some(label) == fail {
                    Err(label)
                } else {
                    Ok(())
                }
            };
            let result = checked_stage(
                || step("before"),
                || step("stage").map(|()| 42),
                || step("after"),
            );
            assert_eq!(result, fail.map_or(Ok(42), Err));
            let expected = ["before", "stage", "after"];
            let count = match fail {
                Some("before") => 1,
                Some("stage") => 2,
                _ => 3,
            };
            assert_eq!(calls.into_inner(), &expected[..count]);
        }
    }
}
