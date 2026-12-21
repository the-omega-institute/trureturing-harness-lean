#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub enum RecoveryMember {
    Manifest,
    Output,
    Refuse,
}

/// An archive has one terminal manifest. Each output has one authorized name.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == RecoveryMember::Manifest) <==> (regular && !finished && manifest),
    (result == RecoveryMember::Output) <==> (regular && !finished && !manifest && allowed && !seen),
    (result == RecoveryMember::Refuse) <==> (!regular || finished || (!manifest && (!allowed || seen))),
))]
pub fn recovery_member(
    regular: bool,
    finished: bool,
    manifest: bool,
    allowed: bool,
    seen: bool,
) -> RecoveryMember {
    if !regular || finished {
        RecoveryMember::Refuse
    } else if manifest {
        RecoveryMember::Manifest
    } else if allowed && !seen {
        RecoveryMember::Output
    } else {
        RecoveryMember::Refuse
    }
}

/// Staging may proceed to publication only after all archive checks pass.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result <==> (stream_complete && matches_manifest && compiler_complete),
))]
pub fn recovery_ready(
    stream_complete: bool,
    matches_manifest: bool,
    compiler_complete: bool,
) -> bool {
    stream_complete && matches_manifest && compiler_complete
}

#[cfg(not(verus_keep_ghost))]
pub use archive::*;

#[cfg(not(verus_keep_ghost))]
mod archive {
    use super::{recovery_member, recovery_ready, RecoveryMember};
    use flate2::read::MultiGzDecoder;
    use serde::{de, Deserialize, Deserializer};
    use serde_json::Value;
    use sha2::{Digest, Sha256};
    use std::collections::{BTreeMap, BTreeSet};
    use std::ffi::OsString;
    use std::fs::{self, File, OpenOptions};
    use std::io::{self, Read, Write};
    use std::os::unix::ffi::OsStrExt;
    use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
    use std::path::{Path, PathBuf};

    pub type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    const MANIFEST: &str = "compile-layer.json";
    const PENDING: &str = ".compile-layer-recovery-pending-v1";

    pub struct Arguments {
        pub stage: String,
        pub artifacts: PathBuf,
        pub targets: Vec<OsString>,
    }

    impl Arguments {
        pub fn parse(args: &[OsString]) -> std::result::Result<Self, &'static str> {
            let (mut stage, mut artifacts, mut targets) = (None, None, Vec::new());
            let mut args = args.iter().peekable();
            while let Some(flag) = args.next() {
                match flag.to_str() {
                    Some("--stage") if stage.is_none() => {
                        let name = args.next().and_then(|arg| arg.to_str());
                        stage = match name {
                            Some("common" | "0" | "1" | "2" | "3") => name,
                            _ => return Err("--stage requires common, 0, 1, 2, or 3"),
                        };
                    }
                    Some("--artifacts") if artifacts.is_none() => {
                        artifacts = args
                            .next()
                            .filter(|path| !path.as_bytes().starts_with(b"-"));
                        if artifacts.is_none() {
                            return Err("--artifacts requires a directory");
                        }
                    }
                    Some("--target") => {
                        let initial = targets.len();
                        while args
                            .peek()
                            .is_some_and(|arg| !arg.as_bytes().starts_with(b"-"))
                        {
                            targets.push(args.next().unwrap().clone());
                        }
                        if targets.len() == initial {
                            return Err("--target: expected at least one argument");
                        }
                    }
                    _ => {
                        return Err("expected --stage STAGE --artifacts DIR [--target MODULE ...]")
                    }
                }
            }
            Ok(Self {
                stage: stage.ok_or("--stage is required")?.to_owned(),
                artifacts: artifacts.ok_or("--artifacts is required")?.into(),
                targets,
            })
        }
    }

    #[derive(Deserialize, PartialEq)]
    #[serde(deny_unknown_fields)]
    struct Identity {
        schema: u32,
        source: String,
        config: String,
        platform: [String; 2],
        stage: String,
        partition: String,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Manifest {
        identity: Identity,
        #[serde(deserialize_with = "unique_hashes")]
        files: BTreeMap<PathBuf, String>,
    }

    fn unique_hashes<'de, D: Deserializer<'de>>(
        input: D,
    ) -> std::result::Result<BTreeMap<PathBuf, String>, D::Error> {
        struct Hashes;
        impl<'de> de::Visitor<'de> for Hashes {
            type Value = BTreeMap<PathBuf, String>;

            fn expecting(&self, formatter: &mut std::fmt::Formatter) -> std::fmt::Result {
                formatter.write_str("a map of unique compiler output paths to SHA-256 hashes")
            }

            fn visit_map<A: de::MapAccess<'de>>(
                self,
                mut map: A,
            ) -> std::result::Result<Self::Value, A::Error> {
                let mut files = BTreeMap::new();
                while let Some((path, digest)) = map.next_entry::<String, String>()? {
                    if !safe_path(&path) || files.insert(path.into(), digest).is_some() {
                        return Err(de::Error::custom(
                            "invalid or duplicate compiler output path",
                        ));
                    }
                }
                Ok(files)
            }
        }
        input.deserialize_map(Hashes)
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Variant {
        module: String,
        build: PathBuf,
        allowed: Vec<PathBuf>,
        required: Vec<PathBuf>,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct Plan {
        identity: Identity,
        modules: usize,
        roots: usize,
        variants: Vec<Variant>,
    }

    fn safe_path(path: &str) -> bool {
        path.split('/')
            .all(|part| !part.is_empty() && part != "." && part != ".." && !part.contains('\0'))
    }

    fn copy_hashed(
        mut input: impl Read,
        mut output: impl Write,
        expected_size: u64,
    ) -> Result<String> {
        let mut digest = Sha256::new();
        let mut bytes = 0;
        let mut buffer = [0; 65536];
        loop {
            let n = input.read(&mut buffer)?;
            if n == 0 {
                break;
            }
            output.write_all(&buffer[..n])?;
            digest.update(&buffer[..n]);
            bytes += n as u64;
        }
        if bytes != expected_size {
            return Err("truncated compile layer output".into());
        }
        Ok(format!("{:x}", digest.finalize()))
    }

    fn compiler_complete(
        stage: &Path,
        variant: &Variant,
        files: &BTreeMap<PathBuf, String>,
    ) -> Result<()> {
        let fail = |message: &str| {
            format!(
                "{message}: {} in {}",
                variant.module,
                variant.build.display()
            )
        };
        if variant
            .required
            .iter()
            .any(|path| !files.contains_key(path))
        {
            return Err(fail("incomplete compiler artifacts").into());
        }
        let owned: BTreeSet<_> = variant
            .allowed
            .iter()
            .filter(|path| files.contains_key(*path))
            .collect();
        let mut traces = owned
            .iter()
            .filter(|path| path.extension().is_some_and(|ext| ext == "trace"));
        let trace = match (traces.next(), traces.next()) {
            (Some(trace), None) => *trace,
            _ => return Err(fail("module frame needs one compiler trace").into()),
        };
        let contents: Value = serde_json::from_reader(File::open(stage.join(trace))?)?;
        let outputs = contents["outputs"]
            .as_object()
            .ok_or_else(|| fail("invalid Lake compiler trace"))?;
        let is_module = outputs.get("m") == Some(&Value::Bool(true));
        let nonempty = |value: &Value| value.as_str().is_some_and(|text| !text.is_empty());
        let compiler_oleans = outputs.get("o").and_then(Value::as_array);
        if !compiler_oleans.is_some_and(|values| {
            values.len() == if is_module { 3 } else { 1 } && values.iter().all(nonempty)
        }) || !["i", "c"]
            .iter()
            .all(|key| outputs.get(*key).is_some_and(nonempty))
        {
            return Err(fail("invalid Lake compiler trace").into());
        }

        let suffixes = ["olean", "ilean"]
            .into_iter()
            .chain(is_module.then_some("olean.server"))
            .chain(is_module.then_some("olean.private"))
            .chain(outputs.contains_key("r").then_some("ir"))
            .chain(outputs.contains_key("rs").then_some("ir.sig"));
        for suffix in suffixes {
            if !owned.contains(&trace.with_extension(suffix)) {
                return Err(fail("module frame omits Lake compiler outputs").into());
            }
        }
        if outputs.contains_key("b") {
            let bitcode = trace.with_extension("bc");
            if !owned
                .iter()
                .any(|path| path.file_name() == bitcode.file_name())
            {
                return Err(fail("module frame omits the Lake bitcode output").into());
            }
        }
        for path in owned {
            if matches!(
                path.extension().and_then(|suffix| suffix.to_str()),
                Some("trace" | "hash")
            ) {
                continue;
            }
            let mut hash = path.as_os_str().to_owned();
            hash.push(".hash");
            if !files.contains_key(Path::new(&hash)) {
                return Err(fail("missing compiler output hash").into());
            }
        }
        Ok(())
    }

    fn stage_archive(source: File, stage: &Path, plan: &Plan) -> Result<BTreeMap<PathBuf, String>> {
        let mut archive = tar::Archive::new(MultiGzDecoder::new(source));
        let allowed: BTreeSet<_> = plan
            .variants
            .iter()
            .flat_map(|variant| &variant.allowed)
            .collect();
        let mut files = BTreeMap::new();
        let mut manifest: Option<Manifest> = None;
        for member in archive.entries()? {
            let mut member = member?;
            let bytes = member.path_bytes();
            let name = std::str::from_utf8(&bytes)?;
            if !safe_path(name) {
                return Err(format!("invalid member path: {name}").into());
            }
            let path = PathBuf::from(name);
            match recovery_member(
                member.header().entry_type().is_file(),
                manifest.is_some(),
                name == MANIFEST,
                allowed.contains(&path),
                files.contains_key(&path),
            ) {
                RecoveryMember::Refuse => {
                    return Err(format!("unexpected compile layer member or output: {name}").into())
                }
                RecoveryMember::Manifest => {
                    if member.size() > (1024 + allowed.len() * 512) as u64 {
                        return Err("oversized compile layer manifest".into());
                    }
                    manifest = Some(serde_json::from_reader(&mut member)?);
                }
                RecoveryMember::Output => {
                    let dest = stage.join(&path);
                    fs::create_dir_all(dest.parent().unwrap())?;
                    let output = OpenOptions::new().write(true).create_new(true).open(dest)?;
                    let size = member.size();
                    files.insert(path, copy_hashed(member, output, size)?);
                }
            }
        }
        let drained = io::copy(&mut archive.into_inner(), &mut io::sink());
        let matches = manifest
            .is_some_and(|manifest| manifest.identity == plan.identity && manifest.files == files);
        let complete = if drained.is_ok() && matches {
            plan.variants
                .iter()
                .try_for_each(|variant| compiler_complete(stage, variant, &files))
        } else {
            Err("compile layer identity or file hashes differ".into())
        };
        if !recovery_ready(drained.is_ok(), matches, complete.is_ok()) {
            drained?;
            complete?;
            return Err("invalid compile layer".into());
        }
        Ok(files)
    }

    fn exists(path: &Path) -> io::Result<bool> {
        match path.symlink_metadata() {
            Ok(_) => Ok(true),
            Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(false),
            Err(error) => Err(error),
        }
    }

    fn unsafe_parent(path: &Path) -> io::Result<bool> {
        match path.symlink_metadata() {
            Ok(metadata) => Ok(!metadata.is_dir()),
            Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(false),
            Err(error) => Err(error),
        }
    }

    fn conflict(path: &Path) -> Box<dyn std::error::Error> {
        format!(
            "scoped restore conflicts with a local artifact path: {}",
            path.display()
        )
        .into()
    }

    fn reachable(root: &Path, path: &Path) -> io::Result<bool> {
        let mut parent = root.to_owned();
        if unsafe_parent(&parent)? {
            return Ok(false);
        }
        for component in path.parent().into_iter().flat_map(Path::components) {
            parent.push(component);
            if unsafe_parent(&parent)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    // A validated stage remains a second link to every inode we might publish.
    // Moving the directory into or out of PENDING is the transaction boundary.
    fn undo_pending(lake: &Path, build: &Path) -> Result<()> {
        let pending = lake.join(PENDING);
        if !exists(&pending)? {
            return Ok(());
        }
        let outputs = pending.join("outputs");
        let record = pending.join("paths.json");
        if unsafe_parent(&pending)?
            || unsafe_parent(&outputs)?
            || !record.symlink_metadata()?.is_file()
        {
            return Err("invalid pending compiler recovery".into());
        }
        let paths: Vec<String> = serde_json::from_reader(File::open(record)?)?;
        for name in paths {
            if !safe_path(&name) {
                return Err("invalid pending compiler output path".into());
            }
            let path = Path::new(&name);
            if !reachable(&outputs, path)? {
                return Err("invalid pending compiler output directory".into());
            }
            if !reachable(build, path)? {
                continue;
            }
            let original = outputs.join(path).symlink_metadata()?;
            if !original.is_file() {
                return Err("invalid pending compiler output".into());
            }
            let dest = build.join(path);
            match dest.symlink_metadata() {
                Ok(meta) if meta.dev() == original.dev() && meta.ino() == original.ino() => {
                    fs::remove_file(dest)?;
                }
                Ok(_) => {}
                Err(error) if error.kind() == io::ErrorKind::NotFound => {}
                Err(error) => return Err(error.into()),
            }
        }
        let discard = tempfile::tempdir_in(lake)?;
        fs::rename(pending, discard.path().join("abandoned"))?;
        Ok(())
    }

    fn publish(target: &Path, stage: &Path, paths: impl Iterator<Item = PathBuf>) -> Result<()> {
        let paths: Vec<_> = paths.collect();
        for path in &paths {
            if !reachable(target, path)? || exists(&target.join(path))? {
                return Err(conflict(path));
            }
        }
        let mut links = Vec::new();
        let mut directories = Vec::new();
        let changes = (|| -> Result<()> {
            for path in &paths {
                let parents: Vec<_> = path.ancestors().skip(1).collect();
                for parent in parents.into_iter().rev() {
                    let parent = target.join(parent);
                    match fs::create_dir(&parent) {
                        Ok(()) => directories.push(parent),
                        Err(error)
                            if error.kind() == io::ErrorKind::AlreadyExists
                                && !unsafe_parent(&parent)? => {}
                        Err(error) => return Err(error.into()),
                    }
                }
                let dest = target.join(path);
                let source = stage.join(path);
                let original = source.metadata()?;
                fs::hard_link(source, &dest)?;
                links.push((dest, original));
            }
            Ok(())
        })();
        if let Err(error) = changes {
            let mut cleanup = Vec::new();
            for (path, original) in links.into_iter().rev() {
                match path.symlink_metadata() {
                    Ok(meta) if meta.dev() == original.dev() && meta.ino() == original.ino() => {
                        if let Err(error) = fs::remove_file(&path) {
                            cleanup.push(format!("{}: {error}", path.display()));
                        }
                    }
                    Ok(_) => {}
                    Err(error) if error.kind() == io::ErrorKind::NotFound => {}
                    Err(error) => cleanup.push(format!("{}: {error}", path.display())),
                }
            }
            for dir in directories.into_iter().rev() {
                if let Err(error) = fs::remove_dir(&dir) {
                    if !matches!(
                        error.kind(),
                        io::ErrorKind::NotFound | io::ErrorKind::DirectoryNotEmpty
                    ) {
                        cleanup.push(format!("{}: {error}", dir.display()));
                    }
                }
            }
            if cleanup.is_empty() {
                return Err(error);
            }
            return Err(format!("{error}; rollback: {}", cleanup.join(", ")).into());
        }
        Ok(())
    }

    fn lake_writer(lake: &Path) -> Result<File> {
        let home = std::env::home_dir().ok_or("home directory is unavailable")?;
        lake_writer_in(lake, &home.join(".cache/stratalint-lean-cache-guards"))
    }

    pub(crate) fn lake_guard_path(absolute_lake: &Path, guards: &Path) -> io::Result<PathBuf> {
        fs::create_dir_all(guards)?;
        let key = Sha256::digest(absolute_lake.as_os_str().as_bytes());
        Ok(guards.join(format!("{key:x}.lock")))
    }

    fn lake_writer_in(lake: &Path, guards: &Path) -> Result<File> {
        let absolute_lake = if exists(lake)? {
            lake.canonicalize()?
        } else {
            lake.to_path_buf()
        };
        let lock = OpenOptions::new()
            .create(true)
            .append(true)
            .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
            .open(lake_guard_path(&absolute_lake, guards)?)?;
        if !lock.metadata()?.is_file() {
            return Err("compiler cache guard is not a regular file".into());
        }
        lock.try_lock().map_err(|error| {
            format!("canonical cache writer guard is busy or unavailable: {error}")
        })?;
        Ok(lock)
    }

    pub fn recover(root: &Path, arguments: &Arguments, plan: Plan) -> Result<()> {
        if plan.identity.schema != 1 || plan.identity.stage != arguments.stage {
            return Err("invalid compiler layer plan".into());
        }
        println!(
            "LEAN_COMPILE_LAYER stage={} source={} modules={} roots={}",
            arguments.stage, plan.identity.source, plan.modules, plan.roots
        );
        io::stdout().flush()?;

        let lake = root.join(".lake");
        let _writer = lake_writer(&lake)?;
        let build = lake.join("build");
        if unsafe_parent(&lake)? || build.symlink_metadata().is_ok_and(|meta| meta.is_symlink()) {
            return Err("unsafe Lake build directory".into());
        }
        match fs::create_dir(&lake) {
            Ok(()) => {}
            Err(error) if error.kind() == io::ErrorKind::AlreadyExists => {}
            Err(error) => return Err(error.into()),
        }
        undo_pending(&lake, &build)?;
        let source = root
            .join(&arguments.artifacts)
            .join(format!("{}.tar.gz", arguments.stage));
        let file = File::options()
            .read(true)
            .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
            .open(&source)
            .ok()
            .filter(|file| file.metadata().is_ok_and(|meta| meta.is_file()))
            .ok_or_else(|| format!("unavailable compile layer: {}", source.display()))?;
        let scratch = tempfile::tempdir_in(&lake)?;
        let staged = scratch.path().join("staged");
        let outputs = staged.join("outputs");
        fs::create_dir_all(&outputs)?;
        let paths: Vec<_> = stage_archive(file, &outputs, &plan)?.into_keys().collect();
        serde_json::to_writer(File::create(staged.join("paths.json"))?, &paths)?;
        let pending = lake.join(PENDING);
        fs::rename(&staged, &pending)?;
        if let Err(error) = publish(&build, &pending.join("outputs"), paths.into_iter()) {
            // Preserve the original failure. If cleanup itself fails, the next
            // lock holder still has the complete pending stage to finish it.
            if let Err(cleanup) = undo_pending(&lake, &build) {
                return Err(format!("{error}; pending compiler recovery: {cleanup}").into());
            }
            return Err(error);
        }
        fs::rename(pending, staged)?;
        Ok(())
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn writer_keeps_the_same_identity_when_lake_is_created_or_aliased() -> Result<()> {
            // This assertion depends on the last descriptor closing on drop.
            // A concurrent fork in another test can retain it until exec.
            const PROBE: &str = "RECOVERY_WRITER_IDENTITY_TEST";
            if std::env::var_os(PROBE).is_none() {
                let name = concat!(
                    module_path!(),
                    "::writer_keeps_the_same_identity_when_lake_is_created_or_aliased"
                );
                let (_, name) = name.split_once("::").unwrap();
                let result = std::process::Command::new(std::env::current_exe()?)
                    .args(["--exact", name, "--nocapture"])
                    .env(PROBE, "1")
                    .output()?;
                assert!(result.status.success(), "{result:?}");
                assert!(String::from_utf8_lossy(&result.stdout).contains("1 passed"));
                return Ok(());
            }
            let temp = tempfile::tempdir()?;
            let root = temp.path().canonicalize()?;
            let lake = root.join(".lake");
            let alias = root.join("alias");
            let guards = root.join("guards");
            let held = lake_writer_in(&lake, &guards)?;
            fs::create_dir(&lake)?;
            std::os::unix::fs::symlink(&lake, &alias)?;
            for path in [&lake, &alias] {
                let err = lake_writer_in(path, &guards).unwrap_err();
                assert!(err
                    .to_string()
                    .contains("canonical cache writer guard is busy"));
            }
            drop(held);
            drop(lake_writer_in(&alias, &guards)?);
            assert_eq!(fs::read_dir(&guards)?.count(), 1);
            Ok(())
        }

        #[test]
        fn publication_failure_rolls_back_links_and_preserves_existing_products() -> Result<()> {
            let temporary = tempfile::tempdir()?;
            let stage = temporary.path().join("stage");
            let build = temporary.path().join("build");
            fs::create_dir(&stage)?;
            fs::create_dir(&build)?;
            fs::write(build.join("existing.olean"), b"previous stage")?;
            let first = PathBuf::from("lib/first.olean");
            let missing = PathBuf::from("lib/missing.olean");
            fs::create_dir(stage.join("lib"))?;
            fs::write(stage.join(&first), b"first output")?;
            assert!(publish(&build, &stage, [first.clone(), missing.clone()].into_iter()).is_err());
            assert!(!build.join("lib").exists());
            assert_eq!(fs::read(build.join("existing.olean"))?, b"previous stage");
            assert_eq!(fs::read(stage.join(&first))?, b"first output");
            fs::write(stage.join(&missing), b"second output")?;
            publish(&build, &stage, [first.clone(), missing.clone()].into_iter())?;
            assert_eq!(fs::read(build.join(&first))?, b"first output");
            assert_eq!(fs::read(build.join(&missing))?, b"second output");
            assert!(publish(&build, &stage, [first, missing].into_iter()).is_err());
            Ok(())
        }
    }
}
