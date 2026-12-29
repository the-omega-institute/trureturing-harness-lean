#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Only printable ASCII excluding backslash and question mark belongs to registered paths.
#[cfg_attr(verus_keep_ghost, verus_spec(allowed => ensures
    allowed == (32 <= byte <= 126 && byte != 92 && byte != 63)))]
pub fn registered_byte(byte: u8) -> bool {
    (32u8 <= byte && byte <= 126u8) && byte != 92u8 && byte != 63u8
}

/// Exclusions precede selection. A required include needs a surviving file.
#[cfg_attr(verus_keep_ghost, verus_spec(accepted => ensures
    accepted == (optional || count > 0)))]
pub fn include_satisfied(optional: bool, count: usize) -> bool {
    optional || count > 0
}

// A native cache producer replaces only its own required launcher entry.
// An excluded registration is still an error, even if the new input exists.
#[cfg_attr(verus_keep_ghost, verus_spec(selected => ensures
    selected == (launcher && !optional && !excluded),
))]
fn use_profile(launcher: bool, optional: bool, excluded: bool) -> bool {
    launcher && !optional && !excluded
}

// Only the cache preparer follows pathlib's narrow absence rules for
// optional literals. Keep the scoped reader's previous lookup behavior.
#[cfg_attr(verus_keep_ghost, verus_spec(ignored => ensures
    ignored == (!cache || missing || not_dir || bad_fd || link_loop),
))]
fn absent(cache: bool, missing: bool, not_dir: bool, bad_fd: bool, link_loop: bool) -> bool {
    !cache || missing || not_dir || bad_fd || link_loop
}

#[cfg_attr(verus_keep_ghost, verus_spec(first => ensures
    first == (!cache || execution),
))]
fn config_first(cache: bool, execution: bool) -> bool {
    !cache || execution
}

/// Registered path components exclude the empty, current-directory and parent-directory names.
#[cfg_attr(verus_keep_ghost, verus_spec(accepted => ensures
    accepted == (component.len() > 0 &&
        !(component.len() == 1 && component[0] == 46u8) &&
        !(component.len() == 2 && component[0] == 46u8 && component[1] == 46u8))))]
pub fn registered_component(component: &[u8]) -> bool {
    !component.is_empty()
        && !(component.len() == 1 && component[0] == 46)
        && !(component.len() == 2 && component[0] == 46 && component[1] == 46)
}

#[cfg(not(verus_keep_ghost))]
const DECLARATION: &str = "lean-report-inputs.json";

#[cfg(not(verus_keep_ghost))]
pub use filesystem::{check_outputs, load, Inventory, Object};
#[cfg(not(verus_keep_ghost))]
#[allow(
    unused_imports,
    reason = "cache preparation selects its own validation order"
)]
pub use filesystem::{load_inputs, CacheProducer};

#[cfg(not(verus_keep_ghost))]
mod filesystem {
    use super::{include_satisfied, registered_byte, registered_component, DECLARATION};
    use regex::bytes::Regex;
    use rustix::fs::{open, openat, statat, AtFlags, Dir, FileType, Mode, OFlags};
    use rustix::io::Errno;
    use serde::de::{value::MapAccessDeserializer, MapAccess, Visitor};
    use serde::{Deserialize, Deserializer, Serialize};
    use std::collections::{BTreeMap, BTreeSet};
    use std::ffi::OsStr;
    use std::fs::File;
    use std::io::{self, Read};
    use std::marker::PhantomData;
    use std::os::fd::OwnedFd;
    use std::os::unix::ffi::OsStrExt;
    use std::path::Path;

    const LOADER: &str = "tools/scripts/report/lean-report-selection.py";
    const DIRECTORY: OFlags = OFlags::RDONLY
        .union(OFlags::DIRECTORY)
        .union(OFlags::NOFOLLOW)
        .union(OFlags::CLOEXEC);

    fn invalid(message: impl std::fmt::Display) -> io::Error {
        io::Error::new(
            io::ErrorKind::InvalidData,
            format!("{DECLARATION}: {message}"),
        )
    }

    // Serde also accepts structs encoded as positional arrays. The authored declaration
    // requires JSON objects, with duplicate and unknown fields rejected at every level.
    #[derive(PartialEq, Eq, Serialize)]
    #[serde(transparent)]
    pub struct Object<T>(pub T);
    impl<T> std::ops::Deref for Object<T> {
        type Target = T;
        fn deref(&self) -> &T {
            &self.0
        }
    }
    impl<'de, T: Deserialize<'de>> Deserialize<'de> for Object<T> {
        fn deserialize<D: Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
            struct Fields<T>(PhantomData<T>);
            impl<'de, T: Deserialize<'de>> Visitor<'de> for Fields<T> {
                type Value = Object<T>;
                fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                    f.write_str("a JSON object")
                }
                fn visit_map<M: MapAccess<'de>>(self, map: M) -> Result<Self::Value, M::Error> {
                    T::deserialize(MapAccessDeserializer::new(map)).map(Object)
                }
            }
            d.deserialize_map(Fields(PhantomData))
        }
    }
    fn present<'de, D: Deserializer<'de>, T: Deserialize<'de>>(
        d: D,
    ) -> Result<Option<T>, D::Error> {
        T::deserialize(d).map(Some)
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Declaration {
        schema_version: u64,
        report_modules: Object<PathSet>,
        inspector_sources: Object<PathSet>,
        #[serde(default, deserialize_with = "present")]
        dependency_sources: Option<Object<PathSet>>,
        config_inputs: Object<PathSet>,
        producer_scopes: Object<Scopes>,
        #[serde(default, deserialize_with = "present")]
        report_execution: Option<Object<Execution>>,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields, rename_all = "kebab-case")]
    struct Scopes {
        lean_report: Object<PathSet>,
        scribe_content: Object<PathSet>,
    }

    #[derive(Deserialize, Serialize)]
    #[serde(deny_unknown_fields)]
    pub(crate) struct Execution {
        toolchain: String,
        tools: Vec<String>,
        platform: Vec<String>,
        environment: Vec<String>,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct PathSet {
        include: Vec<Object<Include>>,
        exclude: Vec<String>,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Include {
        pattern: String,
        optional: bool,
    }

    fn valid_path(path: &[u8]) -> bool {
        path.first() != Some(&b' ')
            && path.last() != Some(&b' ')
            && path.iter().all(|b| registered_byte(*b))
            && path.split(|b| *b == b'/').all(registered_component)
    }

    fn glob(pattern: &str) -> io::Result<Regex> {
        if !valid_path(pattern.as_bytes()) {
            return Err(invalid(format!("unsafe path pattern {pattern:?}")));
        }
        let mut expression = String::from(r"(?-u)\A");
        let mut rest = pattern;
        while let Some(i) = rest.find('*') {
            expression.push_str(&regex::escape(&rest[..i]));
            rest = &rest[i..];
            if let Some(tail) = rest.strip_prefix("**/") {
                expression.push_str("(?:.*/)?");
                rest = tail;
            } else if let Some(tail) = rest.strip_prefix("**") {
                expression.push_str(".*");
                rest = tail;
            } else {
                expression.push_str("[^/]*");
                rest = &rest[1..];
            }
        }
        expression.push_str(&regex::escape(rest));
        expression.push_str(r"\z");
        Regex::new(&expression).map_err(invalid)
    }

    fn checked_dir(root: &OwnedFd, prefix: &str) -> io::Result<Option<OwnedFd>> {
        let mut fd = rustix::io::dup(root)?;
        for part in prefix.split('/').filter(|p| !p.is_empty()) {
            // A symlink is an error even when the registered glob is optional.
            match statat(&fd, part, AtFlags::SYMLINK_NOFOLLOW) {
                Ok(s) if FileType::from_raw_mode(s.st_mode) == FileType::Symlink => {
                    return Err(invalid(format!(
                        "{prefix}: registered glob root is a symlink"
                    )))
                }
                Err(Errno::NOENT) => return Ok(None),
                Err(e) => return Err(e.into()),
                _ => {}
            }
            match openat(&fd, part, DIRECTORY, Mode::empty()) {
                Ok(child) => fd = child,
                Err(Errno::NOENT) => return Ok(None),
                Err(e) => return Err(e.into()),
            }
        }
        Ok(Some(fd))
    }

    fn regular_at(parent: &OwnedFd, name: &OsStr, display: &str) -> io::Result<()> {
        let file = statat(parent, name, AtFlags::SYMLINK_NOFOLLOW)?;
        match FileType::from_raw_mode(file.st_mode) {
            FileType::RegularFile => Ok(()),
            FileType::Symlink => Err(invalid(format!(
                "{display}: registered input must not traverse a symlink"
            ))),
            _ => Err(invalid(format!(
                "{display}: required registered file is absent or not a regular file"
            ))),
        }
    }

    fn walk_prefix(pattern: &str) -> Option<&str> {
        let (literal, _) = pattern.split_once('*')?;
        Some(literal.rsplit_once('/').map_or("", |(p, _)| p))
    }

    fn excluded(path: &[u8], excludes: &[Regex]) -> bool {
        excludes.iter().any(|e| e.is_match(path))
    }

    fn walk(
        parent: &OwnedFd,
        prefix: &[u8],
        matches: &Regex,
        excludes: &[Regex],
        files: &mut BTreeSet<String>,
    ) -> io::Result<()> {
        for entry in Dir::read_from(parent)? {
            let entry = entry?;
            let name = entry.file_name().to_bytes();
            if name == b"." || name == b".." {
                continue;
            }
            let mut path = prefix.to_vec();
            path.extend_from_slice(name);
            let filename = OsStr::from_bytes(name);
            let kind = match statat(parent, filename, AtFlags::SYMLINK_NOFOLLOW) {
                Ok(s) => FileType::from_raw_mode(s.st_mode),
                Err(Errno::NOENT) => continue,
                Err(e) => return Err(e.into()),
            };
            if kind == FileType::Directory {
                path.push(b'/');
                if excluded(&path, excludes) {
                    continue;
                }
                match openat(parent, filename, DIRECTORY, Mode::empty()) {
                    Ok(fd) => walk(&fd, &path, matches, excludes, files)?,
                    Err(Errno::NOENT) => {}
                    Err(e) => return Err(e.into()),
                }
            } else {
                // fwalk classifies links to directories with directories but does not descend into them.
                if kind == FileType::Symlink
                    && statat(parent, filename, AtFlags::empty())
                        .is_ok_and(|s| FileType::from_raw_mode(s.st_mode) == FileType::Directory)
                {
                    continue;
                }
                if !matches.is_match(&path) || excluded(&path, excludes) {
                    continue;
                }
                if !valid_path(&path) {
                    return Err(invalid(format!(
                        "unsafe path pattern {:?}",
                        String::from_utf8_lossy(&path)
                    )));
                }
                let path = String::from_utf8(path).map_err(invalid)?;
                regular_at(parent, filename, &path)?;
                files.insert(path);
            }
        }
        Ok(())
    }

    fn literal(path: &Path, cache: bool) -> io::Result<bool> {
        match path.symlink_metadata() {
            Ok(_) => Ok(true),
            Err(e) => {
                let is = |kind: Errno| e.raw_os_error() == Some(kind.raw_os_error());
                if super::absent(
                    cache,
                    is(Errno::NOENT),
                    is(Errno::NOTDIR),
                    is(Errno::BADF),
                    is(Errno::LOOP),
                ) {
                    Ok(false)
                } else {
                    Err(e)
                }
            }
        }
    }

    impl PathSet {
        fn validate(&self) -> io::Result<()> {
            for p in self
                .include
                .iter()
                .map(|i| &i.pattern)
                .chain(self.exclude.iter())
            {
                glob(p)?;
            }
            Ok(())
        }

        fn requires(&self, path: &str) -> bool {
            self.include
                .iter()
                .any(|i| i.pattern == path && !i.optional)
        }

        fn literal_file(host: &Path, root: &OwnedFd, path: &str, cache: bool) -> io::Result<bool> {
            if !literal(&host.join(path), cache)? {
                return Ok(false);
            }
            let (prefix, leaf) = path.rsplit_once('/').unwrap_or(("", path));
            let fd = checked_dir(root, prefix)?
                .ok_or_else(|| invalid(format!("missing input {path}")))?;
            regular_at(&fd, leaf.as_ref(), path)?;
            Ok(true)
        }

        fn files<T: Default + Extend<String>>(
            &self,
            host: &Path,
            root: &OwnedFd,
            cache: bool,
            producer: Option<&CacheProducer>,
        ) -> io::Result<T> {
            let excludes = self
                .exclude
                .iter()
                .map(|e| glob(e))
                .collect::<io::Result<Vec<_>>>()?;
            let mut result = T::default();
            for item in &self.include {
                let mut p = item.pattern.as_str();
                if let Some(binding) = producer.filter(|input| {
                    super::use_profile(
                        p == input.launcher,
                        item.optional,
                        excluded(p.as_bytes(), &excludes),
                    )
                }) {
                    // Reject unsafe remnants, but never let a leftover launcher
                    // satisfy the required native producer registration.
                    Self::literal_file(host, root, p, cache)?;
                    p = binding.profile;
                }
                let mut matched = BTreeSet::new();
                if let Some(prefix) = walk_prefix(p) {
                    if let Some(fd) = checked_dir(root, prefix)? {
                        let display = if prefix.is_empty() {
                            String::new()
                        } else {
                            format!("{prefix}/")
                        };
                        walk(&fd, display.as_bytes(), &glob(p)?, &excludes, &mut matched)?;
                    }
                } else if !excluded(p.as_bytes(), &excludes)
                    && Self::literal_file(host, root, p, cache)?
                {
                    matched.insert(p.to_owned());
                }
                if !include_satisfied(item.optional, matched.len()) {
                    return Err(invalid(format!(
                        "{p}: required registration has no files after exclusions"
                    )));
                }
                result.extend(matched);
            }
            Ok(result)
        }
    }

    fn exact(actual: &[String], expected: &[&str]) -> bool {
        actual.len() == expected.len() && expected.iter().all(|x| actual.iter().any(|a| a == x))
    }

    pub struct Inventory {
        pub modules: BTreeMap<String, String>,
        pub config: Vec<String>,
        pub execution: Option<Object<Execution>>,
        sources: BTreeSet<String>,
        root: OwnedFd,
    }

    impl Inventory {
        pub fn check_source(&self, path: &str) -> io::Result<()> {
            if !self.sources.contains(path) {
                return Err(invalid(format!("unregistered source {path:?}")));
            }
            let (prefix, leaf) = path.rsplit_once('/').unwrap_or(("", path));
            let fd = checked_dir(&self.root, prefix)?
                .ok_or_else(|| invalid(format!("missing source {path}")))?;
            regular_at(&fd, leaf.as_ref(), path)
        }
    }

    fn declaration(host: &Path) -> io::Result<(OwnedFd, Object<Declaration>)> {
        let root = open(host, DIRECTORY, Mode::empty())?;
        regular_at(&root, DECLARATION.as_ref(), DECLARATION)?;
        let mut declaration = File::from(openat(
            &root,
            DECLARATION,
            OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC,
            Mode::empty(),
        )?);
        if !declaration.metadata()?.is_file() {
            return Err(invalid("declaration must be a regular file"));
        }
        let mut bytes = Vec::new();
        declaration.read_to_end(&mut bytes)?;
        let d: Object<Declaration> = serde_json::from_slice(&bytes).map_err(invalid)?;
        if d.schema_version != 1 {
            return Err(invalid("unsupported schema_version"));
        }
        for paths in [
            &d.report_modules,
            &d.inspector_sources,
            &d.config_inputs,
            &d.producer_scopes.lean_report,
            &d.producer_scopes.scribe_content,
        ]
        .into_iter()
        .chain(d.dependency_sources.as_ref())
        {
            paths.validate()?;
        }
        Ok((root, d))
    }

    // Mirror files(): the declared prefix is opened by the OS. Below
    // it the walk uses directory entry spellings and prunes excluded
    // directories before testing their descendants.
    fn prospective(
        host: &Path,
        name: &Path,
        pattern: &str,
        matches: &Regex,
        excludes: &[Regex],
        folds: &impl Fn() -> io::Result<bool>,
    ) -> io::Result<bool> {
        let Some(prefix) = walk_prefix(pattern) else {
            let p = pattern.as_bytes();
            let n = name.as_os_str().as_bytes();
            return Ok(
                !excluded(p, excludes) && (n == p || (n.eq_ignore_ascii_case(p) && folds()?))
            );
        };
        // checked_dir opens the full literal glob prefix even for
        // optional registrations. Installing a regular file in its
        // place (or at any parent) would break the next inventory.
        let pattern_dir = prefix.as_bytes();
        let out = name.as_os_str().as_bytes();
        if let Some(head) = pattern_dir.get(..out.len()) {
            let boundary = pattern_dir.len() == out.len() || pattern_dir[out.len()] == b'/';
            if boundary && (head == out || (head.eq_ignore_ascii_case(out) && folds()?)) {
                return Ok(true);
            }
        }
        let mut observed = Path::new(prefix).to_path_buf();
        let tail = match name.strip_prefix(prefix) {
            Ok(tail) => tail.to_path_buf(),
            Err(_) => {
                let physical = match host.join(prefix).canonicalize() {
                    Ok(dir) => dir,
                    Err(e) if e.kind() == io::ErrorKind::NotFound => {
                        // A directory rename can install the entire literal
                        // prefix. Its spelling is then resolved by the OS.
                        // Entries below that prefix still match case exactly.
                        let len = pattern_dir.len();
                        if out.get(len) != Some(&b'/')
                            || !out[..len].eq_ignore_ascii_case(pattern_dir)
                            || !folds()?
                        {
                            return Ok(false);
                        }
                        host.join(OsStr::from_bytes(&out[..len]))
                    }
                    Err(e) => return Err(e),
                };
                let path = host.join(name);
                let Ok(tail) = path.strip_prefix(physical) else {
                    return Ok(false);
                };
                tail.to_path_buf()
            }
        };
        let mut parts = tail.iter().peekable();
        while let Some(part) = parts.next() {
            observed.push(part);
            if parts.peek().is_some() {
                observed.push("");
                if excluded(observed.as_os_str().as_bytes(), excludes) {
                    return Ok(false);
                }
            }
        }
        let bytes = observed.as_os_str().as_bytes();
        Ok(matches.is_match(bytes) && !excluded(bytes, excludes))
    }

    // Check prospective names as well as present files. An absent optional
    // match can invalidate this very capture when the report is installed.
    pub fn check_outputs(
        host: &Path,
        outputs: &[std::path::PathBuf],
        kind: FileType,
        folds: impl Fn() -> io::Result<bool>,
    ) -> io::Result<()> {
        let relative: Vec<_> = outputs
            .iter()
            .filter_map(|p| p.strip_prefix(host).ok())
            .collect();
        if relative.is_empty() {
            return Ok(());
        }
        let (_, d) = declaration(host)?;
        for paths in [
            &d.config_inputs,
            &d.producer_scopes.lean_report,
            &d.inspector_sources,
            &d.report_modules,
        ]
        .into_iter()
        .chain(d.dependency_sources.as_ref())
        {
            let excludes = paths
                .exclude
                .iter()
                .map(|p| glob(p))
                .collect::<io::Result<Vec<_>>>()?;
            for item in &paths.include {
                // walk() recurses through directories but only matches files.
                // A literal registration, even optional, requires a regular
                // file once that exact path exists.
                if kind == FileType::Directory && walk_prefix(&item.pattern).is_some() {
                    continue;
                }
                let pattern = glob(&item.pattern)?;
                for path in &relative {
                    if prospective(host, path, &item.pattern, &pattern, &excludes, &folds)? {
                        return Err(invalid(format!(
                            "report destination is a registered input: {}",
                            path.display()
                        )));
                    }
                }
            }
        }
        Ok(())
    }

    pub struct CacheProducer {
        pub launcher: &'static str,
        pub profile: &'static str,
    }

    pub fn load(host: &Path) -> io::Result<Inventory> {
        load_inputs(host, None)
    }

    // The cache preparer constructs its module index before validating the
    // producer scope. Only an explicit execution contract needs config first.
    pub fn load_inputs(host: &Path, producer: Option<CacheProducer>) -> io::Result<Inventory> {
        let cache = producer.is_some();
        let host = host.canonicalize()?;
        let (root, d) = declaration(&host)?;
        let files = |paths: &PathSet| paths.files::<BTreeSet<String>>(&host, &root, cache, None);
        let configs = || -> io::Result<Vec<String>> {
            if !cache {
                // The ordinary Report serializes the globally sorted set.
                return Ok(files(&d.config_inputs)?.into_iter().collect());
            }
            // Inspector traces declaration order, sorting only within an
            // include. A repeated match keeps its first position.
            let mut names = d
                .config_inputs
                .files::<Vec<String>>(&host, &root, cache, None)?;
            let mut seen = BTreeSet::new();
            names.retain(|path| seen.insert(path.clone()));
            Ok(names)
        };
        let config = if super::config_first(cache, d.report_execution.is_some()) {
            Some(configs()?)
        } else {
            None
        };
        if let Some(e) = &d.report_execution {
            if e.toolchain != "lean-toolchain"
                || !d.config_inputs.requires("lean-toolchain")
                || !config
                    .as_ref()
                    .is_some_and(|values| values.iter().any(|name| name == "lean-toolchain"))
                || !exact(&e.tools, &["lake", "lean"])
                || !exact(&e.platform, &["system", "machine"])
                || !exact(
                    &e.environment,
                    &[
                        "LEAN_PATH",
                        "LEAN_SRC_PATH",
                        "LEAN_SYSROOT",
                        "ELAN_TOOLCHAIN",
                        "LEAN_OPTS",
                    ],
                )
            {
                return Err(invalid(
                    "invalid report_execution or required execution toolchain",
                ));
            }
        }
        for path in [DECLARATION, LOADER] {
            if !d.producer_scopes.lean_report.requires(path) {
                return Err(invalid(format!("missing required registration {path}")));
            }
        }
        let producers = || -> io::Result<()> {
            d.producer_scopes.lean_report.files::<BTreeSet<String>>(
                &host,
                &root,
                cache,
                producer.as_ref(),
            )?;
            files(&d.inspector_sources)?;
            Ok(())
        };
        if !cache {
            producers()?;
        }
        let mut result = BTreeMap::new();
        for path in files(&d.report_modules)? {
            let module = path
                .strip_suffix(".lean")
                .ok_or_else(|| {
                    invalid(format!(
                        "{path}: report_modules must select Lean source files"
                    ))
                })?
                .replace('/', ".");
            if result.insert(module.clone(), path).is_some() {
                return Err(invalid(format!("conflicting module name {module}")));
            }
        }
        if cache {
            producers()?;
        }
        let config = match config {
            Some(c) => c,
            None => configs()?,
        };
        let mut sources: BTreeSet<_> = result.values().cloned().collect();
        if let Some(extra) = &d.dependency_sources {
            for path in files(extra)? {
                if !path.ends_with(".lean") {
                    return Err(invalid(format!(
                        "{path}: expected a Lean dependency source"
                    )));
                }
                sources.insert(path);
            }
        }
        Ok(Inventory {
            modules: result,
            config,
            execution: d.0.report_execution,
            sources,
            root,
        })
    }
}
