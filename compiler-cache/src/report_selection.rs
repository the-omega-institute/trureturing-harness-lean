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
        process::ExitCode,
    };
    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    const MANIFEST: &str = "lean-report-inputs.json";
    const LOADER: &str = "tools/scripts/report/lean-report-selection.py";
    const DIRECTORY: OFlags = OFlags::RDONLY
        .union(OFlags::DIRECTORY)
        .union(OFlags::NOFOLLOW)
        .union(OFlags::CLOEXEC);

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Item {
        pattern: String,
        optional: bool,
    }
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Paths {
        include: Vec<Item>,
        exclude: Vec<String>,
    }
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields, rename_all = "kebab-case")]
    struct Scopes {
        lean_report: Paths,
        scribe_content: Paths,
    }
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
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
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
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

    fn add(found: &mut BTreeSet<String>, path: String, kind: FileType) -> Result<()> {
        matches_glob(&path, "")?;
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
        ) -> Result<()> {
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
                        let next = File::from(fs::openat(dir, name, DIRECTORY, Mode::empty())?);
                        self.walk(&next, &path, pattern, found)?;
                    }
                } else if matches_glob(pattern, &path)? && !self.excluded(&path)? {
                    add(found, path, kind)?;
                }
            }
            Ok(())
        }
        fn expand(&self, root: &File) -> Result<BTreeSet<String>> {
            self.expand_into(root, |_| {})
        }

        fn expand_into(
            &self,
            root: &File,
            mut first: impl FnMut(&str),
        ) -> Result<BTreeSet<String>> {
            let mut result = BTreeSet::new();
            for item in &self.include {
                let mut found = BTreeSet::new();
                let pattern = &item.pattern;
                if let Some((literal, _)) = pattern.split_once('*') {
                    let prefix = literal.rsplit_once('/').map_or("", |(d, _)| d);
                    if let Some(dir) = directory(root, prefix)? {
                        self.walk(&dir, prefix, pattern, &mut found)?;
                    }
                } else if !self.excluded(pattern)? {
                    let (prefix, name) = pattern.rsplit_once('/').unwrap_or(("", pattern));
                    if let Some(dir) = directory(root, prefix)? {
                        if let Some(kind) = file_type(&dir, name)? {
                            add(&mut found, pattern.clone(), kind)?;
                        }
                    }
                }
                if !registration(item.optional, found.len()) {
                    return Err(format!("missing required registration {pattern}").into());
                }
                for path in found {
                    if !result.contains(&path) {
                        first(&path);
                        result.insert(path);
                    }
                }
            }
            Ok(result)
        }
    }

    fn exact(values: &[String], expected: &[&str]) -> bool {
        values.len() == expected.len() && expected.iter().all(|x| values.iter().any(|v| v == x))
    }
    pub(crate) fn modules() -> Result<Option<BTreeMap<String, String>>> {
        registered(false, None)
    }
    pub(crate) fn require_execution() -> Result<()> {
        registered(true, None)?.ok_or("missing report registration")?;
        Ok(())
    }
    pub(crate) fn inspector_inputs() -> Result<(BTreeMap<String, String>, Vec<String>)> {
        let mut configs = Vec::new();
        let modules =
            registered(false, Some(&mut configs))?.ok_or("missing report registration")?;
        Ok((modules, configs))
    }

    fn registered(
        require_execution: bool,
        configs: Option<&mut Vec<String>>,
    ) -> Result<Option<BTreeMap<String, String>>> {
        let root = File::open(".")?;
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
        let data: Manifest = serde_json::from_reader(std::io::BufReader::new(file))?;
        let report = &data.producer_scopes.lean_report;
        if data.schema_version != 1 || !report.required(MANIFEST) || !report.required(LOADER) {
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
        if let Some(execution) = data.report_execution {
            if execution.toolchain != "lean-toolchain"
                || !data.config_inputs.required("lean-toolchain")
                || !data.config_inputs.expand(&root)?.contains("lean-toolchain")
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
        } else if require_execution {
            return Err("missing report execution contract".into());
        }
        if require_execution || configs.is_some() {
            report.expand(&root)?;
            data.inspector_sources.expand(&root)?;
            if let Some(order) = configs {
                data.config_inputs
                    .expand_into(&root, |path| order.push(path.to_owned()))?;
            }
            if let Some(paths) = &data.dependency_sources {
                if paths
                    .expand(&root)?
                    .iter()
                    .any(|path| !path.ends_with(".lean"))
                {
                    return Err("non-Lean dependency source".into());
                }
            }
        }
        let mut modules = BTreeMap::new();
        for path in data.report_modules.expand(&root)? {
            let stem = path.strip_suffix(".lean");
            let name = stem.unwrap_or_default().replace('/', ".");
            if !unique_module(stem.is_some(), modules.contains_key(&name)) {
                return Err(format!("invalid or duplicate Lean module {path}").into());
            }
            modules.insert(name, path);
        }
        Ok(Some(modules))
    }
    pub fn run() -> ExitCode {
        use std::io::Write;
        match modules()
            .and_then(|m| Ok(serde_json::to_vec(&m)?))
            .and_then(|bytes| Ok(std::io::stdout().lock().write_all(&bytes)?))
        {
            Ok(()) => ExitCode::SUCCESS,
            Err(e) => {
                eprintln!("report selection: {e}");
                ExitCode::FAILURE
            }
        }
    }
}
