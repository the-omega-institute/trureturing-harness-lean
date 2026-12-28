//! Expand the authored module inventory before requesting utility inputs.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (optional || count > 0)
))]
fn registration(optional: bool, count: usize) -> bool {
    optional || count > 0
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (lean && !duplicate)
))]
fn unique_module(lean: bool, duplicate: bool) -> bool {
    lean && !duplicate
}

// The caller supplies sorted matches for one include at a time. A later
// match cannot move a path already registered by an earlier include.
#[cfg_attr(verus_keep_ghost, verus_spec(out => ensures
    out@ == if first { ordered@.push(path) } else { ordered@ },
))]
fn append_first<T>(mut ordered: Vec<T>, path: T, first: bool) -> Vec<T> {
    if first {
        ordered.push(path);
    }
    ordered
}

// The Inspector's glob lists files. A directory link is neither a file
// nor a directory that the walker may enter. Literal links still fail.
#[cfg_attr(verus_keep_ghost, verus_spec(skip => ensures
    skip == (batch && glob && link && directory)
))]
fn skip_link(batch: bool, glob: bool, link: bool, directory: bool) -> bool {
    batch && glob && link && directory
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use crate::report_glob::matches_glob;
    use rustix::{
        fs::{self, AtFlags, Dir, FileType, Mode, OFlags},
        io::Errno,
    };
    use serde::{Deserialize, Deserializer};
    use std::{
        collections::{BTreeMap, BTreeSet},
        error::Error,
        fs::File,
        io::Read,
        path::Path,
    };
    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    const MANIFEST: &str = "lean-report-inputs.json";
    const LOADER: &str = "tools/scripts/report/lean-report-selection.py";
    const DIRECTORY: OFlags = OFlags::RDONLY
        .union(OFlags::DIRECTORY)
        .union(OFlags::NOFOLLOW)
        .union(OFlags::CLOEXEC);

    // A derived struct accepts JSON arrays in field order. Require a map
    // before delegating to the derived visitor so unknown and duplicate
    // fields, including escaped spellings, remain errors at every depth.
    macro_rules! object {
        ($name:ident) => {
            impl<'de> Deserialize<'de> for $name {
                fn deserialize<D: Deserializer<'de>>(
                    decoder: D,
                ) -> std::result::Result<Self, D::Error> {
                    struct Object;
                    impl<'de> serde::de::Visitor<'de> for Object {
                        type Value = $name;

                        fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                            f.write_str("a report registration object")
                        }

                        fn visit_map<M: serde::de::MapAccess<'de>>(
                            self,
                            map: M,
                        ) -> std::result::Result<$name, M::Error> {
                            $name::deserialize(serde::de::value::MapAccessDeserializer::new(map))
                        }
                    }
                    decoder.deserialize_map(Object)
                }
            }
        };
    }

    object!(Item);
    #[derive(Deserialize)]
    #[serde(remote = "Self", deny_unknown_fields)]
    struct Item {
        pattern: String,
        optional: bool,
    }
    object!(Paths);
    #[derive(Deserialize)]
    #[serde(remote = "Self", deny_unknown_fields)]
    struct Paths {
        include: Vec<Item>,
        exclude: Vec<String>,
    }
    object!(Scopes);
    #[derive(Deserialize)]
    #[serde(remote = "Self", deny_unknown_fields, rename_all = "kebab-case")]
    struct Scopes {
        lean_report: Paths,
        scribe_content: Paths,
    }
    object!(Execution);
    #[derive(Deserialize)]
    #[serde(remote = "Self", deny_unknown_fields)]
    struct Execution {
        toolchain: String,
        tools: Vec<String>,
        platform: Vec<String>,
        environment: Vec<String>,
    }
    // Optional fields may be omitted, but explicit null is not a declaration.
    fn present<'de, T: Deserialize<'de>, D: Deserializer<'de>>(
        d: D,
    ) -> std::result::Result<Option<T>, D::Error> {
        T::deserialize(d).map(Some)
    }
    object!(Manifest);
    #[derive(Deserialize)]
    #[serde(remote = "Self", deny_unknown_fields)]
    struct Manifest {
        schema_version: u64,
        report_modules: Paths,
        inspector_sources: Paths,
        config_inputs: Paths,
        producer_scopes: Scopes,
        #[serde(default, deserialize_with = "present")]
        dependency_sources: Option<Paths>,
        #[serde(default, deserialize_with = "present")]
        report_execution: Option<Execution>,
    }

    pub(crate) fn directory(root: &File, prefix: &str) -> Result<Option<File>> {
        let mut dir = root.try_clone()?;
        for part in prefix.split('/').filter(|s| !s.is_empty()) {
            match fs::openat(&dir, part, DIRECTORY, Mode::empty()) {
                Ok(fd) => dir = File::from(fd),
                Err(Errno::NOENT) => return Ok(None),
                Err(e) => return Err(e.into()),
            }
        }
        Ok(Some(dir))
    }

    fn file_type(dir: &File, name: &str) -> Result<Option<FileType>> {
        match fs::statat(dir, name, AtFlags::SYMLINK_NOFOLLOW) {
            Ok(st) => Ok(Some(FileType::from_raw_mode(st.st_mode))),
            Err(Errno::NOENT) => Ok(None),
            Err(e) => Err(e.into()),
        }
    }

    fn add(found: &mut BTreeSet<String>, path: String, kind: FileType, batch: bool) -> Result<()> {
        matches_glob(&path, "")?;
        if batch && kind == FileType::Symlink {
            return Err(format!(
                "{MANIFEST}: {path}: registered input must not traverse a symlink"
            )
            .into());
        }
        if kind != FileType::RegularFile {
            return Err(format!("unsafe registered input {path}").into());
        }
        found.insert(path);
        Ok(())
    }

    impl Paths {
        fn check(&self) -> Result<()> {
            for pattern in self.include.iter().map(|x| &x.pattern).chain(&self.exclude) {
                matches_glob(pattern, "")?;
            }
            Ok(())
        }
        fn required(&self, path: &str) -> bool {
            self.include
                .iter()
                .any(|i| !i.optional && i.pattern == path)
        }
        fn excluded(&self, path: &str) -> Result<bool> {
            for p in &self.exclude {
                if matches_glob(p, path)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        fn walk(
            &self,
            dir: &File,
            prefix: &str,
            pattern: &str,
            found: &mut BTreeSet<String>,
            batch: bool,
        ) -> Result<()> {
            // Batch follows the issued directory walker: finish the current
            // file list before considering any errors in child directories.
            let mut children = Vec::new();
            for entry in Dir::read_from(dir)? {
                let entry = entry?;
                let name = entry.file_name().to_str()?;
                if matches!(name, "." | "..") {
                    continue;
                }
                let path = if prefix.is_empty() {
                    name.to_owned()
                } else {
                    format!("{prefix}/{name}")
                };
                let Some(kind) = file_type(dir, name)? else {
                    continue;
                };
                if kind == FileType::Directory {
                    if !self.excluded(&format!("{path}/"))? {
                        if batch {
                            children.push((name.to_owned(), path));
                        } else {
                            let next = File::from(fs::openat(dir, name, DIRECTORY, Mode::empty())?);
                            self.walk(&next, &path, pattern, found, batch)?;
                        }
                    }
                } else if matches_glob(pattern, &path)? && !self.excluded(&path)? {
                    let link = kind == FileType::Symlink;
                    let directory = batch
                        && link
                        && fs::statat(dir, name, AtFlags::empty()).is_ok_and(|s| {
                            FileType::from_raw_mode(s.st_mode) == FileType::Directory
                        });
                    if !skip_link(batch, true, link, directory) {
                        add(found, path, kind, batch)?;
                    }
                }
            }
            for (name, path) in children {
                match fs::openat(dir, name, DIRECTORY, Mode::empty()) {
                    Ok(next) => self.walk(&File::from(next), &path, pattern, found, batch)?,
                    Err(Errno::NOENT) => continue,
                    Err(e) => return Err(e.into()),
                }
            }
            Ok(())
        }
        fn expand(&self, root: &File, batch: bool) -> Result<Vec<String>> {
            let mut result = Vec::new();
            let mut seen = BTreeSet::new();
            for item in &self.include {
                let mut found = BTreeSet::new();
                let pattern = &item.pattern;
                if let Some((literal, _)) = pattern.split_once('*') {
                    let prefix = literal.rsplit_once('/').map_or("", |(d, _)| d);
                    if let Some(dir) = directory(root, prefix)? {
                        self.walk(&dir, prefix, pattern, &mut found, batch)?;
                    }
                } else if !self.excluded(pattern)? {
                    // A missing optional literal below a directory link was
                    // never opened. Existing paths still go through NOFOLLOW.
                    if batch
                        && item.optional
                        && fs::statat(root, pattern.as_str(), AtFlags::SYMLINK_NOFOLLOW)
                            .is_err_and(|e| matches!(e, Errno::NOENT | Errno::LOOP | Errno::NOTDIR))
                    {
                        continue;
                    }
                    let (prefix, name) = pattern.rsplit_once('/').unwrap_or(("", pattern));
                    if let Some(dir) = directory(root, prefix)? {
                        if let Some(kind) = file_type(&dir, name)? {
                            add(&mut found, pattern.clone(), kind, batch)?;
                        }
                    }
                }
                if !registration(item.optional, found.len()) {
                    return Err(format!("missing required registration {pattern}").into());
                }
                for path in found {
                    let first = seen.insert(path.clone());
                    result = append_first(result, path, first);
                }
            }
            Ok(result)
        }
    }

    fn exact(values: &[String], expected: &[&str]) -> bool {
        values.len() == expected.len() && expected.iter().all(|x| values.iter().any(|v| v == x))
    }
    pub(crate) struct Inputs {
        pub modules: BTreeMap<String, String>,
        pub configs: Vec<String>,
    }

    // A compiler execution checks producers before modules. Inspector does
    // so afterwards and only a batch records a producer fingerprint.
    pub(crate) enum Request<'a> {
        Compiler { require_execution: bool },
        Inspector,
        Batch(&'a mut Option<BatchInputs>),
    }

    impl Default for Request<'_> {
        fn default() -> Self {
            Self::Compiler {
                require_execution: false,
            }
        }
    }

    pub(crate) fn inspector_inputs() -> Result<Inputs> {
        registered(Path::new("."), Request::Inspector)?
            .ok_or_else(|| "missing report registration".into())
    }
    pub(crate) struct BatchInputs {
        pub dependencies: BTreeSet<String>,
        pub fingerprint: String,
        pub root: std::path::PathBuf,
    }

    fn fingerprint(root: &File, document: &[u8], paths: BTreeSet<String>) -> Result<String> {
        use sha2::{Digest, Sha256};
        let mut overall = Sha256::new();
        for path in paths {
            let hash = if path == MANIFEST {
                let mut value: serde_json::Value = serde_json::from_slice(document)?;
                value["producer_scopes"]
                    .as_object_mut()
                    .ok_or("invalid producer scopes")?
                    .remove("scribe-content");
                value.sort_all_objects();
                let mut bytes = serde_json::to_vec(&value)?;
                bytes.push(b'\n');
                crate::observer_io::digest(bytes.as_slice())?
            } else {
                let (parent, name) = path.rsplit_once('/').unwrap_or(("", path.as_str()));
                let dir = directory(root, parent)?.ok_or("missing producer directory")?;
                let flags = OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC;
                let file = File::from(fs::openat(&dir, name, flags, Mode::empty())?);
                if !file.metadata()?.is_file() {
                    return Err(format!("unsafe registered input {path}").into());
                }
                crate::observer_io::digest(file)?
            };
            overall.update(path.as_bytes());
            overall.update(b"\0");
            overall.update(hash);
            overall.update(b"\n");
        }
        Ok(format!("{:x}", overall.finalize()))
    }

    pub(crate) fn batch_inputs(path: &Path) -> Result<BatchInputs> {
        let owner = path.canonicalize()?;
        let mut snapshot = None;
        registered(&owner, Request::Batch(&mut snapshot))?;
        snapshot.ok_or_else(|| "missing report registration".into())
    }

    pub(crate) fn registered(path: &Path, request: Request<'_>) -> Result<Option<Inputs>> {
        let root = File::open(path)?;
        match file_type(&root, MANIFEST)? {
            None => return Ok(None),
            Some(FileType::RegularFile) => {}
            _ => return Err("unsafe report declaration".into()),
        }
        let file = File::from(fs::openat(
            &root,
            MANIFEST,
            OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC,
            Mode::empty(),
        )?);
        if !file.metadata()?.is_file() {
            return Err("invalid declaration file".into());
        }
        let mut document = Vec::new();
        let batch = matches!(request, Request::Batch(_));
        let data: Manifest = if batch {
            let mut file = file;
            file.read_to_end(&mut document)?;
            serde_json::from_slice(&document)?
        } else {
            serde_json::from_reader(std::io::BufReader::new(file))?
        };
        let report = &data.producer_scopes.lean_report;
        let inspector = matches!(request, Request::Inspector | Request::Batch(_));
        let require_execution = matches!(
            request,
            Request::Compiler {
                require_execution: true
            }
        );
        let anchored = report.required(MANIFEST) && report.required(LOADER);
        if data.schema_version != 1 || (!inspector && !anchored) {
            return Err("invalid report declaration or producer registrations".into());
        }
        for paths in [
            &data.report_modules,
            &data.inspector_sources,
            &data.config_inputs,
            report,
            &data.producer_scopes.scribe_content,
        ]
        .into_iter()
        .chain(data.dependency_sources.as_ref())
        {
            paths.check()?;
        }
        let mut configs = if let Some(execution) = data.report_execution {
            if execution.toolchain != "lean-toolchain"
                || !data.config_inputs.required("lean-toolchain")
            {
                return Err("unsupported report execution contract".into());
            }
            let configs = data.config_inputs.expand(&root, batch)?;
            if !configs.iter().any(|path| path == "lean-toolchain")
                || !exact(&execution.tools, &["lake", "lean"])
                || !exact(&execution.platform, &["system", "machine"])
                || !exact(
                    &execution.environment,
                    &[
                        "LEAN_PATH",
                        "LEAN_SRC_PATH",
                        "LEAN_SYSROOT",
                        "ELAN_TOOLCHAIN",
                        "LEAN_OPTS",
                    ],
                )
            {
                return Err("unsupported report execution contract".into());
            }
            Some(configs)
        } else if require_execution {
            return Err("missing report execution contract".into());
        } else {
            None
        };
        if inspector && !anchored {
            return Err("invalid report declaration or producer registrations".into());
        }
        let validate_inputs =
            |configs: &mut Option<Vec<String>>| -> Result<(Vec<String>, Vec<String>, Vec<String>)> {
                let producer = report.expand(&root, batch)?;
                let sources = data.inspector_sources.expand(&root, batch)?;
                if configs.is_none() {
                    *configs = Some(data.config_inputs.expand(&root, batch)?);
                }
                let deps = data
                    .dependency_sources
                    .as_ref()
                    .map(|p| p.expand(&root, batch))
                    .transpose()?
                    .unwrap_or_default();
                if let Some(path) = deps.iter().filter(|p| !p.ends_with(".lean")).min() {
                    if batch {
                        return Err(format!(
                            "{MANIFEST}: {path}: dependency_sources must select Lean source files"
                        )
                        .into());
                    }
                    return Err("non-Lean dependency source".into());
                }
                Ok((producer, sources, deps))
            };
        // Existing execution readers check producer paths first. Lake
        // constructs the registered module set before the producer walk.
        if require_execution {
            validate_inputs(&mut configs)?;
        }
        let mut modules = BTreeMap::new();
        let mut sources = data.report_modules.expand(&root, batch)?;
        if !inspector {
            sources.sort();
        }
        for path in sources {
            let stem = path.strip_suffix(".lean");
            let name = stem.unwrap_or_default().replace('/', ".");
            if !unique_module(stem.is_some(), modules.contains_key(&name)) {
                if batch && modules.contains_key(&name) {
                    return Err(
                        format!("{MANIFEST}: {path}: conflicting module name {name}").into(),
                    );
                }
                return Err(format!("invalid or duplicate Lean module {path}").into());
            }
            modules.insert(name, path);
        }
        if inspector {
            let (producer, sources, deps) = validate_inputs(&mut configs)?;
            if let Request::Batch(result) = request {
                *result = Some(BatchInputs {
                    dependencies: deps.into_iter().chain(modules.values().cloned()).collect(),
                    fingerprint: fingerprint(
                        &root,
                        &document,
                        producer.into_iter().chain(sources).collect(),
                    )?,
                    root: path.to_owned(),
                });
            }
        }
        let configs = configs.unwrap_or_default();
        Ok(Some(Inputs { modules, configs }))
    }
}
