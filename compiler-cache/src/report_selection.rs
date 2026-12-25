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

enum RegisteredInput {
    Link,
    Missing,
    Regular,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures match result {
    RegisteredInput::Link => link,
    RegisteredInput::Missing => !link && !regular,
    RegisteredInput::Regular => !link && regular,
}))]
fn registered_input(link: bool, regular: bool) -> RegisteredInput {
    if link {
        RegisteredInput::Link
    } else if regular {
        RegisteredInput::Regular
    } else {
        RegisteredInput::Missing
    }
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
                result.extend(found);
            }
            Ok(result)
        }
    }

    fn exact(values: &[String], expected: &[&str]) -> bool {
        values.len() == expected.len() && expected.iter().all(|x| values.iter().any(|v| v == x))
    }
    pub(crate) fn modules() -> Result<Option<BTreeMap<String, String>>> {
        registered(false)
    }
    pub(crate) fn require_execution() -> Result<()> {
        registered(true)?.ok_or("missing report registration")?;
        Ok(())
    }
    pub(crate) fn inspector_inputs() -> Result<(BTreeMap<String, String>, Vec<String>)> {
        inspector::select(std::path::Path::new("."))
    }

    pub(crate) use inspector::{InspectorSelection, spool_error};

    fn registered(require_execution: bool) -> Result<Option<BTreeMap<String, String>>> {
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
        if require_execution {
            report.expand(&root)?;
            data.inspector_sources.expand(&root)?;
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
    // Selection(root).validate("lean-report") reports the first failing field or
    // registration. The publication commands have their own validation order.
    mod inspector {
        use super::*;
        use serde_json::Value;
        use sha2::{Digest, Sha256};
        use std::{
            io::Read,
            path::{Path, PathBuf},
        };

        fn error(location: &str, detail: impl std::fmt::Display) -> Box<dyn Error> {
            format!("{MANIFEST}: {location}: {detail}").into()
        }

        fn quote(s: &str) -> String {
            let q = if s.contains('\'') && !s.contains('"') {
                '"'
            } else {
                '\''
            };
            let mut out = String::from(q);
            for c in s.chars() {
                match c {
                    '\n' => out.push_str("\\n"),
                    '\t' => out.push_str("\\t"),
                    '\r' => out.push_str("\\r"),
                    c if c == q || c == '\\' => {
                        out.push('\\');
                        out.push(c);
                    }
                    c if c.is_control() => out.push_str(&format!("\\x{:02x}", c as u32)),
                    c => out.push(c),
                }
            }
            out.push(q);
            out
        }

        fn list(names: &[&str]) -> String {
            format!(
                "[{}]",
                names
                    .iter()
                    .map(|s| quote(s))
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        }

        // Keep author order for producer scopes and for values shown in errors.
        // serde_json::Value sorts object keys in this build.
        enum Input {
            Object(Vec<(String, Input)>),
            Array(Vec<Input>),
            Scalar(Value),
        }

        impl<'de> Deserialize<'de> for Input {
            fn deserialize<D: Deserializer<'de>>(d: D) -> std::result::Result<Self, D::Error> {
                d.deserialize_any(Reader)
            }
        }

        struct Reader;

        impl<'de> serde::de::Visitor<'de> for Reader {
            type Value = Input;

            fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str("a report declaration")
            }

            fn visit_map<M: serde::de::MapAccess<'de>>(
                self,
                mut map: M,
            ) -> std::result::Result<Input, M::Error> {
                let mut pairs = Vec::new();
                // serde_json also uses "EOF while parsing a value" for a missing
                // key after a comma. Only object keys need the property diagnostic.
                while let Some(key) = map.next_key::<String>().map_err(|e| {
                    if e.to_string().starts_with("EOF while parsing a value") {
                        serde::de::Error::custom("EOF while parsing an object")
                    } else {
                        e
                    }
                })? {
                    pairs.push((key, map.next_value::<Input>()?));
                }
                // object_pairs_hook runs after all children have been decoded.
                let mut keys = BTreeSet::new();
                for (key, _) in &pairs {
                    if !keys.insert(key) {
                        return Err(serde::de::Error::custom(format!(
                            "{key}: duplicate JSON field"
                        )));
                    }
                }
                Ok(Input::Object(pairs))
            }

            fn visit_seq<S: serde::de::SeqAccess<'de>>(
                self,
                mut seq: S,
            ) -> std::result::Result<Input, S::Error> {
                let mut values = Vec::new();
                while let Some(v) = seq.next_element()? {
                    values.push(v);
                }
                Ok(Input::Array(values))
            }

            fn visit_str<E>(self, s: &str) -> std::result::Result<Input, E> {
                Ok(Input::Scalar(s.into()))
            }
            fn visit_bool<E>(self, b: bool) -> std::result::Result<Input, E> {
                Ok(Input::Scalar(b.into()))
            }
            fn visit_unit<E>(self) -> std::result::Result<Input, E> {
                Ok(Input::Scalar(Value::Null))
            }
            fn visit_i64<E>(self, n: i64) -> std::result::Result<Input, E> {
                Ok(Input::Scalar(n.into()))
            }
            fn visit_u64<E>(self, n: u64) -> std::result::Result<Input, E> {
                Ok(Input::Scalar(n.into()))
            }
            fn visit_f64<E>(self, n: f64) -> std::result::Result<Input, E> {
                Ok(Input::Scalar(n.into()))
            }
        }

        impl Input {
            fn json(&self) -> Value {
                match self {
                    Self::Object(entries) => {
                        Value::Object(entries.iter().map(|(k, v)| (k.clone(), v.json())).collect())
                    }
                    Self::Array(items) => Value::Array(items.iter().map(Self::json).collect()),
                    Self::Scalar(value) => value.clone(),
                }
            }

            fn scalar(&self) -> &Value {
                match self {
                    Self::Scalar(v) => v,
                    _ => &Value::Null,
                }
            }

            fn array(&self) -> Option<&[Self]> {
                match self {
                    Self::Array(v) => Some(v),
                    _ => None,
                }
            }

            fn kind(&self) -> &'static str {
                match self {
                    Self::Object(_) => "dict",
                    Self::Array(_) => "list",
                    Self::Scalar(Value::Bool(_)) => "bool",
                    Self::Scalar(Value::Null) => "NoneType",
                    Self::Scalar(Value::String(_)) => "str",
                    Self::Scalar(Value::Number(n)) if n.is_f64() => "float",
                    Self::Scalar(_) => "int",
                }
            }

            fn repr(&self) -> String {
                match self {
                    Self::Object(entries) => format!(
                        "{{{}}}",
                        entries
                            .iter()
                            .map(|(k, v)| format!("{}: {}", quote(k), v.repr()))
                            .collect::<Vec<_>>()
                            .join(", ")
                    ),
                    Self::Array(items) => format!(
                        "[{}]",
                        items.iter().map(Self::repr).collect::<Vec<_>>().join(", ")
                    ),
                    Self::Scalar(Value::String(s)) => quote(s),
                    Self::Scalar(Value::Null) => "None".into(),
                    Self::Scalar(Value::Bool(true)) => "True".into(),
                    Self::Scalar(Value::Bool(false)) => "False".into(),
                    Self::Scalar(v) => v.to_string(),
                }
            }

            fn fields(&self, mut keys: Vec<&str>, location: &str) -> Result<BTreeMap<&str, &Self>> {
                keys.sort_unstable();
                let actual = if let Self::Object(entries) = self {
                    let fields: BTreeMap<_, _> =
                        entries.iter().map(|(k, v)| (k.as_str(), v)).collect();
                    if fields.keys().copied().eq(keys.iter().copied()) {
                        return Ok(fields);
                    }
                    list(&fields.keys().copied().collect::<Vec<_>>())
                } else {
                    self.kind().to_owned()
                };
                Err(error(
                    location,
                    format!("expected fields {}, got {actual}", list(&keys)),
                ))
            }
        }

        fn pattern(value: &Input, location: &str) -> Result<String> {
            if let Some(s) = value
                .scalar()
                .as_str()
                .filter(|s| matches_glob(s, "").is_ok())
            {
                return Ok(s.to_owned());
            }
            Err(error(
                location,
                format!("unsafe path pattern {}", value.repr()),
            ))
        }

        fn paths(value: &Input, location: &str) -> Result<Paths> {
            let value = value.fields(vec!["include", "exclude"], location)?;
            let mut include = Vec::new();
            for row in value["include"]
                .array()
                .ok_or_else(|| error(location, "include must be a list"))?
            {
                let row = row.fields(vec!["pattern", "optional"], location)?;
                let pattern = pattern(row["pattern"], location)?;
                let optional = row["optional"].scalar().as_bool().ok_or_else(|| {
                    error(location, format!("{pattern}: optional must be a boolean"))
                })?;
                include.push(Item { pattern, optional });
            }
            let patterns = value["exclude"]
                .array()
                .filter(|items| items.iter().all(|p| p.scalar().is_string()))
                .ok_or_else(|| error(location, "expected a list of patterns"))?;
            let exclude = patterns
                .iter()
                .map(|p| pattern(p, location))
                .collect::<Result<_>>()?;
            Ok(Paths { include, exclude })
        }

        fn regular(path: &str, kind: Option<FileType>) -> Result<()> {
            if matches_glob(path, "").is_err() {
                return Err(error(
                    "path",
                    format!("unsafe path pattern {}", quote(path)),
                ));
            }
            match registered_input(
                kind == Some(FileType::Symlink),
                kind == Some(FileType::RegularFile),
            ) {
                RegisteredInput::Regular => Ok(()),
                RegisteredInput::Link => {
                    Err(error(path, "registered input must not traverse a symlink"))
                }
                RegisteredInput::Missing => Err(missing(path)),
            }
        }

        fn missing(path: &str) -> Box<dyn Error> {
            error(
                path,
                "required registered file is absent or not a regular file",
            )
        }

        fn parent(root: &File, path: &str) -> Result<File> {
            let mut dir = root.try_clone()?;
            let prefix = path.rsplit_once('/').map_or("", |(p, _)| p);
            for part in prefix.split('/').filter(|s| !s.is_empty()) {
                match file_type(&dir, part)? {
                    Some(FileType::Directory) => {
                        dir = File::from(fs::openat(&dir, part, DIRECTORY, Mode::empty())?);
                    }
                    Some(FileType::Symlink) => regular(path, Some(FileType::Symlink))?,
                    _ => return Err(missing(path)),
                }
            }
            Ok(dir)
        }

        // os.fwalk yields this directory's files before descending into its
        // children. Directory links belong to neither the file list nor the descent.
        fn walk(
            dir: &File,
            paths: &Paths,
            pattern: &str,
            prefix: &str,
            found: &mut BTreeSet<String>,
        ) -> Result<()> {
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
                let kind = file_type(dir, name)?;
                if kind == Some(FileType::Directory) {
                    if !paths.excluded(&format!("{path}/"))? {
                        children.push((name.to_owned(), path));
                    }
                } else if matches_glob(pattern, &path)? && !paths.excluded(&path)? {
                    if kind == Some(FileType::Symlink)
                        && fs::statat(dir, name, AtFlags::empty()).is_ok_and(|s| {
                            FileType::from_raw_mode(s.st_mode) == FileType::Directory
                        })
                    {
                        continue;
                    }
                    regular(&path, kind)?;
                    found.insert(path);
                }
            }
            for (name, path) in children {
                match fs::openat(dir, name, DIRECTORY, Mode::empty()) {
                    Ok(next) => walk(&File::from(next), paths, pattern, &path, found)?,
                    Err(Errno::NOENT) => continue,
                    Err(e) => return Err(e.into()),
                }
            }
            Ok(())
        }

        fn glob(
            root: &File,
            paths: &Paths,
            name: &str,
            pattern: &str,
            prefix: &str,
            found: &mut BTreeSet<String>,
        ) -> Result<()> {
            let mut dir = root.try_clone()?;
            for part in prefix.split('/').filter(|s| !s.is_empty()) {
                if file_type(&dir, part)? == Some(FileType::Symlink) {
                    return Err(error(
                        name,
                        format!("{pattern}: registered glob root is a symlink"),
                    ));
                }
                match fs::openat(&dir, part, DIRECTORY, Mode::empty()) {
                    Ok(next) => dir = File::from(next),
                    Err(Errno::NOENT) => return Ok(()),
                    Err(e) => return Err(e.into()),
                }
            }
            walk(&dir, paths, pattern, prefix, found)
        }

        fn expand(root: &File, paths: &Paths, name: &str) -> Result<Vec<String>> {
            let mut seen = BTreeSet::new();
            let mut output = Vec::new();
            for item in &paths.include {
                let pattern = &item.pattern;
                let mut found = BTreeSet::new();
                if let Some((literal, _)) = pattern.split_once('*') {
                    let prefix = literal.rsplit_once('/').map_or("", |(p, _)| p);
                    if let Err(e) = glob(root, paths, name, pattern, prefix, &mut found) {
                        if let Some(errno) = e.downcast_ref::<Errno>() {
                            let reason = errno.to_string();
                            let reason = reason.split(" (os error ").next().unwrap_or(&reason);
                            return Err(error(
                                name,
                                format!("{pattern}: registered source traversal failed: {reason}"),
                            ));
                        }
                        return Err(e);
                    }
                } else if !paths.excluded(pattern)? {
                    // The literal existence probe precedes safe_file, including for
                    // optional registrations whose final component is a dangling link.
                    if let Ok(stat) = fs::statat(root, pattern.as_str(), AtFlags::SYMLINK_NOFOLLOW)
                    {
                        parent(root, pattern)?;
                        regular(pattern, Some(FileType::from_raw_mode(stat.st_mode)))?;
                        found.insert(pattern.to_owned());
                    }
                }
                if !registration(item.optional, found.len()) {
                    return Err(error(
                        name,
                        format!("{pattern}: required registration has no files after exclusions"),
                    ));
                }
                for path in found {
                    if seen.insert(path.clone()) {
                        output.push(path);
                    }
                }
            }
            Ok(output)
        }

        fn malformed(text: &str, json: serde_json::Error) -> Box<dyn Error> {
            let detail = json.to_string();
            if let Some((key, _)) = detail.rsplit_once(": duplicate JSON field at line ") {
                return error("declaration", error(key, "duplicate JSON field"));
            }
            error("declaration", json_diagnostic(text, &json, &detail))
        }

        // Only replay rejected spools. The declaration reader, like the old
        // object_pairs_hook, checks duplicate keys after decoding their values.
        pub(crate) fn spool_error(text: &str, original: Box<dyn Error>) -> Box<dyn Error> {
            let text = universal_newlines(text);
            let Err(json) = serde_json::from_str::<Input>(&text) else {
                return original;
            };
            let detail = json.to_string();
            if let Some((key, _)) = detail.rsplit_once(": duplicate JSON field at line ") {
                return format!("duplicate JSON field: {key}").into();
            }
            json_diagnostic(&text, &json, &detail).into()
        }

        fn universal_newlines(text: &str) -> std::borrow::Cow<'_, str> {
            if text.contains('\r') {
                text.replace("\r\n", "\n").replace('\r', "\n").into()
            } else {
                text.into()
            }
        }

        // serde_json points at the last byte read, including up to four bytes
        // after a Unicode escape. The Inspector reports the first bad escape.
        fn invalid_escape(text: &str, pos: usize) -> Option<(usize, &'static str)> {
            let mut bytes = text.bytes().enumerate();
            while let Some((i, byte)) = bytes.next() {
                if i > pos {
                    break;
                }
                if byte != b'\\' {
                    continue;
                }
                match bytes.next()?.1 {
                    b'u' => {
                        if !(0..4).all(|_| bytes.next().is_some_and(|(_, b)| b.is_ascii_hexdigit()))
                        {
                            return Some((i + 1, r"Invalid \uXXXX escape"));
                        }
                    }
                    b'"' | b'\\' | b'/' | b'b' | b'f' | b'n' | b'r' | b't' => {}
                    _ => return Some((i, r"Invalid \escape")),
                }
            }
            None
        }

        fn before_string(text: &str) -> Option<&str> {
            text.rmatch_indices('"').find_map(|(i, _)| {
                let prefix = &text[..i];
                let escapes = prefix.bytes().rev().take_while(|&b| b == b'\\').count();
                escapes.is_multiple_of(2).then_some(prefix)
            })
        }

        fn json_diagnostic(text: &str, json: &serde_json::Error, detail: &str) -> String {
            let start: usize = text
                .split_inclusive('\n')
                .take(json.line().saturating_sub(1))
                .map(str::len)
                .sum();
            let message = detail.split(" at line ").next().unwrap_or_default();
            // A custom error from the map visitor lacks serde_json's EOF category.
            let pos = if json.is_eof() || message.starts_with("EOF ") {
                text.len()
            } else {
                (start + json.column().saturating_sub(1)).min(text.len())
            };
            let mut prefix = &text[..text.floor_char_boundary(pos)];
            let reason = match message {
                // An object ending right after a quoted key still needs a
                // colon. A quoted value (preceded by ':') needs a comma.
                "EOF while parsing an object"
                    if prefix
                        .trim_end()
                        .strip_suffix('"')
                        .and_then(before_string)
                        .is_some_and(|before| before.trim_end().ends_with(['{', ','])) =>
                {
                    "Expecting ':' delimiter"
                }
                "key must be a string" => "Expecting property name enclosed in double quotes",
                "EOF while parsing an object" if prefix.trim_end().ends_with(['{', ',']) => {
                    "Expecting property name enclosed in double quotes"
                }
                "EOF while parsing a list" if prefix.trim_end().ends_with(['[', ',']) => {
                    "Expecting value"
                }
                "EOF while parsing an object" | "EOF while parsing a list" => {
                    "Expecting ',' delimiter"
                }
                "trailing comma" => {
                    let array = text[prefix.len()..].starts_with(']');
                    prefix = prefix.trim_end().strip_suffix(',').unwrap_or(prefix);
                    if array {
                        "Illegal trailing comma before end of array"
                    } else {
                        "Illegal trailing comma before end of object"
                    }
                }
                "invalid escape" | "EOF while parsing a string"
                    if let Some((offset, problem)) = invalid_escape(text, pos) =>
                {
                    prefix = &text[..offset];
                    problem
                }
                "EOF while parsing a string" => {
                    prefix = before_string(prefix).unwrap_or(prefix);
                    "Unterminated string starting at"
                }
                "expected ident" | "EOF while parsing a value" => {
                    prefix = prefix.trim_end_matches(|c: char| c.is_ascii_alphabetic());
                    "Expecting value"
                }
                "expected value" => "Expecting value",
                "trailing characters" => "Extra data",
                _ if message.starts_with("expected ") && message.contains(':') => {
                    "Expecting ':' delimiter"
                }
                _ if message.starts_with("expected ") && message.contains(',') => {
                    "Expecting ',' delimiter"
                }
                _ => return detail.to_owned(),
            };
            let line = prefix.bytes().filter(|&b| b == b'\n').count() + 1;
            let col = prefix
                .rsplit('\n')
                .next()
                .unwrap_or_default()
                .chars()
                .count()
                + 1;
            let index = prefix.chars().count();
            format!("{reason}: line {line} column {col} (char {index})")
        }

        fn declaration_io(root: &Path, err: std::io::Error) -> Box<dyn Error> {
            let Some(errno) = err.raw_os_error() else {
                return error("declaration", err);
            };
            let text = err.to_string();
            let reason = text.split(" (os error ").next().unwrap_or(&text);
            let path = quote(&root.join(MANIFEST).to_string_lossy());
            error("declaration", format!("[Errno {errno}] {reason}: {path}"))
        }

        fn declaration(root: &File, path: &Path) -> Result<Input> {
            regular(MANIFEST, file_type(root, MANIFEST)?)?;
            let flags = OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC;
            let fd = fs::openat(root, MANIFEST, flags, Mode::empty())
                .map_err(|err| declaration_io(path, err.into()))?;
            let mut file = File::from(fd);
            regular(
                MANIFEST,
                Some(FileType::from_raw_mode(fs::fstat(&file)?.st_mode)),
            )?;
            let mut bytes = Vec::new();
            file.read_to_end(&mut bytes)
                .map_err(|err| declaration_io(path, err))?;
            // read_text(encoding='utf-8') applies universal newlines before json.loads.
            let source = String::from_utf8(bytes).map_err(|e| {
                let pos = e.utf8_error().valid_up_to();
                let byte = e.as_bytes()[pos];
                let len = e.utf8_error().error_len();
                let end = pos + len.unwrap_or(e.as_bytes().len() - pos);
                let location = if end == pos + 1 {
                    format!("byte 0x{byte:02x} in position {pos}")
                } else {
                    format!("bytes in position {pos}-{}", end - 1)
                };
                let reason = match (len, byte) {
                    (None, _) => "unexpected end of data",
                    (_, 0xc2..=0xf4) => "invalid continuation byte",
                    _ => "invalid start byte",
                };
                error(
                    "declaration",
                    format!("'utf-8' codec can't decode {location}: {reason}"),
                )
            })?;
            if source.starts_with('\u{feff}') {
                return Err(error(
                    "declaration",
                    "Unexpected UTF-8 BOM (decode using utf-8-sig): line 1 column 1 (char 0)",
                ));
            }
            let source = universal_newlines(&source);
            serde_json::from_str(&source).map_err(|e| malformed(&source, e))
        }

        fn execution(value: &Input, config: &Paths, root: &File) -> Result<Vec<String>> {
            let value = value.fields(
                vec!["toolchain", "tools", "platform", "environment"],
                "report_execution",
            )?;
            if value["toolchain"].scalar() != "lean-toolchain" {
                return Err(error(
                    "report_execution.toolchain",
                    "requires the registered lean-toolchain pin",
                ));
            }
            if !config.required("lean-toolchain") {
                return Err(error(
                    "config_inputs",
                    "execution toolchain must be a required registered input",
                ));
            }
            let configs = expand(root, config, "config_inputs")?;
            if !configs.iter().any(|p| p == "lean-toolchain") {
                return Err(error(
                    "config_inputs",
                    "execution toolchain cannot be excluded",
                ));
            }
            for (field, expected) in [
                ("tools", &["lake", "lean"][..]),
                ("platform", &["system", "machine"]),
                (
                    "environment",
                    &[
                        "LEAN_PATH",
                        "LEAN_SRC_PATH",
                        "LEAN_SYSROOT",
                        "ELAN_TOOLCHAIN",
                        "LEAN_OPTS",
                    ],
                ),
            ] {
                if !value[field].array().is_some_and(|v| {
                    v.len() == expected.len()
                        && expected.iter().all(|s| v.iter().any(|x| x.scalar() == *s))
                }) {
                    return Err(error(
                        &format!("report_execution.{field}"),
                        format!("requires the explicit supported set {}", list(expected)),
                    ));
                }
            }
            Ok(configs)
        }

        struct Group {
            name: &'static str,
            paths: Paths,
            expanded: Option<Vec<String>>,
        }

        impl Group {
            fn new(name: &'static str, paths: Paths) -> Self {
                Self {
                    name,
                    paths,
                    expanded: None,
                }
            }

            fn members(&mut self, root: &Path) -> Result<&[String]> {
                if let Some(ref paths) = self.expanded {
                    return Ok(paths);
                }
                let paths = expand(&File::open(root)?, &self.paths, self.name)?;
                Ok(self.expanded.insert(paths))
            }
        }

        /// The same declaration and expanded path sets span the Inspector process.
        pub(crate) struct InspectorSelection {
            root: PathBuf,
            document: Input,
            modules: BTreeMap<String, String>,
            dependencies: Option<Group>,
            producer: Group,
            sources: Group,
            config: Group,
        }

        impl InspectorSelection {
            pub(crate) fn new(root: &Path) -> Result<Self> {
                let root = root.canonicalize().map_err(|e| match e.kind() {
                    std::io::ErrorKind::NotFound | std::io::ErrorKind::NotADirectory => {
                        missing(MANIFEST)
                    }
                    _ => e.into(),
                })?;
                if !root.is_dir() {
                    return Err(missing(MANIFEST));
                }
                let dir = File::open(&root)?;
                let document = declaration(&dir, &root)?;
                let mut keys = vec![
                    "schema_version",
                    "report_modules",
                    "inspector_sources",
                    "config_inputs",
                    "producer_scopes",
                ];
                for name in ["dependency_sources", "report_execution"] {
                    let present = match &document {
                        Input::Object(pairs) => pairs.iter().any(|(k, _)| k == name),
                        Input::Array(items) => items.iter().any(|x| x.scalar() == name),
                        Input::Scalar(Value::String(text)) => text.contains(name),
                        _ => {
                            return Err(format!(
                                "argument of type '{}' is not a container or iterable",
                                document.kind()
                            )
                            .into());
                        }
                    };
                    if present {
                        keys.push(name);
                    }
                }
                let data = document.fields(keys, "declaration")?;
                if data["schema_version"].scalar().as_u64() != Some(1) {
                    return Err(error("schema_version", "unsupported version"));
                }
                let report = paths(data["report_modules"], "report_modules")?;
                let sources = paths(data["inspector_sources"], "inspector_sources")?;
                let config = paths(data["config_inputs"], "config_inputs")?;
                let deps = data
                    .get("dependency_sources")
                    .map(|v| paths(v, "dependency_sources"))
                    .transpose()?;
                let scopes = data["producer_scopes"];
                scopes.fields(vec!["lean-report", "scribe-content"], "producer_scopes")?;
                let mut producer = None;
                if let Input::Object(entries) = scopes {
                    for (name, value) in entries {
                        let group = paths(value, &format!("producer_scopes.{name}"))?;
                        if name == "lean-report" {
                            producer = Some(group);
                        }
                    }
                }
                let producer = producer.ok_or("missing lean-report scope")?;
                let early = data
                    .get("report_execution")
                    .map(|v| execution(v, &config, &dir))
                    .transpose()?;
                for anchor in [MANIFEST, LOADER] {
                    if !producer.required(anchor) {
                        return Err(error(
                            "producer_scopes.lean-report",
                            format!("missing required registration {anchor}"),
                        ));
                    }
                }
                let mut modules = BTreeMap::new();
                for path in expand(&dir, &report, "report_modules")? {
                    let stem = path.strip_suffix(".lean").ok_or_else(|| {
                        error(&path, "report_modules must select Lean source files")
                    })?;
                    let name = stem.replace('/', ".");
                    if modules.contains_key(&name) {
                        return Err(error(&path, format!("conflicting module name {name}")));
                    }
                    modules.insert(name, path);
                }
                Ok(Self {
                    root,
                    document,
                    modules,
                    dependencies: deps.map(|paths| Group::new("dependency_sources", paths)),
                    producer: Group::new("lean-report", producer),
                    sources: Group::new("inspector_sources", sources),
                    config: Group {
                        name: "config_inputs",
                        paths: config,
                        expanded: early,
                    },
                })
            }

            pub(crate) fn dependencies(&mut self) -> Result<Vec<String>> {
                let mut paths: BTreeSet<_> = self.modules.values().cloned().collect();
                if let Some(deps) = &mut self.dependencies {
                    paths.extend(deps.members(&self.root)?.iter().cloned());
                }
                if let Some(path) = paths.iter().find(|p| !p.ends_with(".lean")) {
                    return Err(error(
                        path,
                        "dependency_sources must select Lean source files",
                    ));
                }
                Ok(paths.into_iter().collect())
            }

            fn validate(&mut self) -> Result<BTreeSet<String>> {
                let producer = self.producer.members(&self.root)?;
                let sources = self.sources.members(&self.root)?;
                let paths = producer.iter().chain(sources).cloned().collect();
                self.config.members(&self.root)?;
                self.dependencies()?;
                Ok(paths)
            }

            fn projection(&self) -> Result<Vec<u8>> {
                let mut value = self.document.json();
                if let Value::Object(scopes) = &mut value["producer_scopes"] {
                    scopes.remove("scribe-content");
                }
                // All admitted keys, patterns and execution values are printable ASCII.
                // Array order and duplicate include entries are part of the declaration.
                value.sort_all_objects();
                let mut bytes = serde_json::to_vec(&value)?;
                bytes.push(b'\n');
                Ok(bytes)
            }

            pub(crate) fn fingerprint(&mut self) -> Result<String> {
                let paths = self.validate()?;
                let dir = File::open(&self.root)?;
                let mut fingerprint = Sha256::new();
                for path in paths {
                    let mut hash = Sha256::new();
                    if path == MANIFEST {
                        hash.update(self.projection()?);
                    } else {
                        // Recheck each cached producer at digest time, including its parents.
                        let parent = parent(&dir, &path)?;
                        let name = path.rsplit_once('/').map_or(path.as_str(), |(_, n)| n);
                        regular(&path, file_type(&parent, name)?)?;
                        let flags =
                            OFlags::RDONLY | OFlags::NOFOLLOW | OFlags::NONBLOCK | OFlags::CLOEXEC;
                        let mut file = File::from(fs::openat(&parent, name, flags, Mode::empty())?);
                        regular(
                            &path,
                            Some(FileType::from_raw_mode(fs::fstat(&file)?.st_mode)),
                        )?;
                        std::io::copy(&mut file, &mut hash)?;
                    }
                    fingerprint.update(path.as_bytes());
                    fingerprint.update(b"\0");
                    fingerprint.update(format!("{:x}\n", hash.finalize()));
                }
                Ok(format!("{:x}", fingerprint.finalize()))
            }
        }

        pub(super) fn select(root: &Path) -> Result<(BTreeMap<String, String>, Vec<String>)> {
            let mut selection = InspectorSelection::new(root)?;
            selection.validate()?;
            let configs = selection.config.members(&selection.root)?.to_vec();
            Ok((selection.modules, configs))
        }

        #[cfg(test)]
        mod tests {
            use super::*;
            use serde_json::json;
            use std::{fs, os::unix::fs::symlink, path::PathBuf};

            fn required(names: &[&str]) -> Value {
                let include: Vec<_> = names
                    .iter()
                    .map(|p| json!({"pattern": p, "optional": false}))
                    .collect();
                json!({"include":include, "exclude":[]})
            }

            struct Fixture {
                dir: PathBuf,
                data: Value,
            }

            impl Fixture {
                fn new() -> Self {
                    let dir = std::env::temp_dir().join(uuid::Uuid::new_v4().to_string());
                    fs::create_dir(&dir).unwrap();
                    fs::create_dir_all(dir.join("tools/scripts/report")).unwrap();
                    fs::write(dir.join(LOADER), "").unwrap();
                    let data = json!({
                        "schema_version":1,
                        "report_modules":required(&[]),
                        "inspector_sources":required(&[]),
                        "config_inputs":required(&[]),
                        "producer_scopes":{
                            "lean-report":required(&[MANIFEST, LOADER]),
                            "scribe-content":required(&["unused"]),
                        },
                    });
                    Self { dir, data }
                }

                fn run(&self) -> Result<(BTreeMap<String, String>, Vec<String>)> {
                    fs::write(self.dir.join(MANIFEST), self.data.to_string())?;
                    select(&self.dir)
                }

                fn selection(
                    &self,
                ) -> Result<crate::report_selection::runtime::InspectorSelection> {
                    fs::write(
                        self.dir.join(MANIFEST),
                        serde_json::to_vec_pretty(&self.data)?,
                    )?;
                    crate::report_selection::runtime::InspectorSelection::new(&self.dir)
                }

                fn fails(&self, reason: &str) {
                    assert_eq!(
                        self.run().unwrap_err().to_string(),
                        format!("{MANIFEST}: {reason}")
                    );
                }
            }

            impl Drop for Fixture {
                fn drop(&mut self) {
                    let _ = fs::remove_dir_all(&self.dir);
                }
            }

            #[test]
            fn missing_or_non_directory_root_reports_the_manifest() {
                let f = Fixture::new();
                for path in [f.dir.join("absent"), f.dir.join(LOADER)] {
                    assert_eq!(
                        select(&path).unwrap_err().to_string(),
                        format!(
                            "{MANIFEST}: {MANIFEST}: required registered file is absent or not a regular file"
                        )
                    );
                }
            }

            #[test]
            fn module_origin_caches_expansions_but_reads_current_producer_bytes() -> Result<()> {
                let mut f = Fixture::new();
                f.data["report_modules"] = required(&["src/*.lean"]);
                f.data["dependency_sources"] = required(&["src/A.lean", "lib/*.lean"]);
                f.data["producer_scopes"]["lean-report"] = required(&[MANIFEST, LOADER, "a.py"]);
                f.data["inspector_sources"] = required(&["*.py", "a.py"]);
                f.data["config_inputs"] = required(&["lakefile.toml"]);
                fs::create_dir(f.dir.join("src"))?;
                fs::write(f.dir.join("src/A.lean"), "")?;
                let mut selection = f.selection()?;
                fs::write(f.dir.join("src/B.lean"), "")?;
                fs::create_dir(f.dir.join("lib"))?;
                fs::write(f.dir.join("lib/Z.lean"), "")?;
                let expected = ["lib/Z.lean", "src/A.lean"];
                assert_eq!(selection.dependencies()?, expected);

                // The Inspector child can change files between selection and origin.
                fs::write(f.dir.join("lib/C.lean"), "")?;
                fs::write(f.dir.join("a.py"), "A")?;
                fs::write(f.dir.join("b.py"), "B")?;
                fs::write(f.dir.join("lakefile.toml"), "")?;
                fs::write(f.dir.join(MANIFEST), "{")?;
                assert_eq!(selection.dependencies()?, expected);
                let first = selection.fingerprint()?;
                assert_eq!(
                    first,
                    "cd8b5399d2e7ee5ce55fa3740b9f26b3f7cabbb4d197e61f38172dbd9d1d6019"
                );
                fs::write(f.dir.join("c.py"), "ignored")?;
                assert_eq!(selection.fingerprint()?, first);
                fs::write(f.dir.join("a.py"), "A2")?;
                assert_eq!(
                    selection.fingerprint()?,
                    "65140c481fdb4612caccf1c8c0dab2e4e7a6785af42915cb0d921f6fdb8f5ac8"
                );
                Ok(())
            }

            #[test]
            fn projection_excludes_scribe_and_preserves_authored_arrays() -> Result<()> {
                let mut f = Fixture::new();
                let first = f.selection()?.fingerprint()?;
                f.data["producer_scopes"]["scribe-content"] = required(&["missing-other"]);
                assert_eq!(f.selection()?.fingerprint()?, first);
                f.data["producer_scopes"]["lean-report"] = required(&[LOADER, MANIFEST]);
                let second = f.selection()?.fingerprint()?;
                assert_ne!(first, second);
                f.data["producer_scopes"]["lean-report"] = required(&[LOADER, MANIFEST, LOADER]);
                assert_ne!(second, f.selection()?.fingerprint()?);
                Ok(())
            }

            #[test]
            fn dependencies_and_origin_have_distinct_failure_order() -> Result<()> {
                let mut f = Fixture::new();
                f.data["dependency_sources"] = required(&["D.lean"]);
                f.data["inspector_sources"] = required(&["Inspector.lean"]);
                f.data["config_inputs"] = required(&["config"]);
                let mut selection = f.selection()?;
                assert!(
                    selection
                        .dependencies()
                        .unwrap_err()
                        .to_string()
                        .contains("D.lean: required")
                );
                fs::write(f.dir.join("D.lean"), "")?;
                assert_eq!(selection.dependencies()?, ["D.lean"]);
                fs::remove_file(f.dir.join("D.lean"))?;
                assert!(
                    selection
                        .fingerprint()
                        .unwrap_err()
                        .to_string()
                        .contains("Inspector.lean: required")
                );
                fs::write(f.dir.join("Inspector.lean"), "")?;
                assert!(
                    selection
                        .fingerprint()
                        .unwrap_err()
                        .to_string()
                        .contains("config: required")
                );
                fs::write(f.dir.join("config"), "")?;
                selection.fingerprint()?;
                fs::rename(f.dir.join("tools"), f.dir.join("saved"))?;
                symlink("saved", f.dir.join("tools"))?;
                assert_eq!(
                    selection.fingerprint().unwrap_err().to_string(),
                    format!("{MANIFEST}: {LOADER}: registered input must not traverse a symlink")
                );
                Ok(())
            }

            #[test]
            fn execution_contract_alone_expands_config_at_construction() -> Result<()> {
                let mut f = Fixture::new();
                f.data["config_inputs"] = required(&["lean-toolchain"]);
                let mut delayed = f.selection()?;
                f.data["report_execution"] = json!({
                    "toolchain":"lean-toolchain", "tools":["lean","lake"],
                    "platform":["system","machine"],
                    "environment":["LEAN_PATH","LEAN_SRC_PATH","LEAN_SYSROOT","ELAN_TOOLCHAIN","LEAN_OPTS"]
                });
                assert!(f.selection().is_err());
                fs::write(f.dir.join("lean-toolchain"), "pin")?;
                let mut early = f.selection()?;
                fs::remove_file(f.dir.join("lean-toolchain"))?;
                early.fingerprint()?;
                assert!(
                    delayed
                        .fingerprint()
                        .unwrap_err()
                        .to_string()
                        .contains("lean-toolchain: required")
                );
                Ok(())
            }

            #[test]
            fn configs_follow_include_order_and_sorted_globs_at_first_occurrence() {
                let mut f = Fixture::new();
                for name in ["z.cfg", "c.cfg", "a.cfg", "skip.cfg"] {
                    fs::write(f.dir.join(name), "").unwrap();
                }
                let mut config = required(&["z.cfg", "*.cfg", "a.cfg", "z.cfg"]);
                config["exclude"] = json!(["skip.cfg"]);
                config["include"]
                    .as_array_mut()
                    .unwrap()
                    .push(json!({"pattern":"optional","optional":true}));
                f.data["config_inputs"] = config;
                let (modules, configs) = f.run().unwrap();
                assert!(modules.is_empty());
                assert_eq!(configs, ["z.cfg", "a.cfg", "c.cfg"]);
            }

            #[test]
            fn execution_expands_configs_early_otherwise_validate_modules_first() {
                let mut f = Fixture::new();
                f.data["report_modules"] = required(&["Missing.lean"]);
                f.data["config_inputs"] = required(&["lean-toolchain"]);
                f.data["producer_scopes"]["lean-report"] =
                    required(&[MANIFEST, LOADER, "producer"]);
                f.fails("report_modules: Missing.lean: required registration has no files after exclusions");
                f.data["report_execution"] = json!({
                    "toolchain":"lean-toolchain", "tools":[], "environment":[], "platform":[]
                });
                f.fails("config_inputs: lean-toolchain: required registration has no files after exclusions");
                fs::write(f.dir.join("lean-toolchain"), "").unwrap();
                f.fails(
                    "report_execution.tools: requires the explicit supported set ['lake', 'lean']",
                );
                f.data["config_inputs"]["include"][0]["optional"] = json!(true);
                f.fails("config_inputs: execution toolchain must be a required registered input");
            }

            #[test]
            fn invalid_config_fields_precede_missing_modules() {
                let mut f = Fixture::new();
                f.data["report_modules"] = required(&["Missing.lean"]);
                for (config, expected) in [
                    (
                        Value::Null,
                        "expected fields ['exclude', 'include'], got NoneType",
                    ),
                    (
                        json!({"include":null,"exclude":[]}),
                        "include must be a list",
                    ),
                    (
                        json!({"include":[],"exclude":[true]}),
                        "expected a list of patterns",
                    ),
                    (
                        json!({"include":[],"exclude":["../x"]}),
                        "unsafe path pattern '../x'",
                    ),
                    (required(&[""]), "unsafe path pattern ''"),
                ] {
                    f.data["config_inputs"] = config;
                    f.fails(&format!("config_inputs: {expected}"));
                }
                f.data["config_inputs"] = required(&["x"]);
                f.data["config_inputs"]["include"][0]["optional"] = json!(1);
                f.fails("config_inputs: x: optional must be a boolean");
            }

            #[test]
            fn literal_and_glob_registrations_distinguish_links_and_directories() {
                let mut f = Fixture::new();
                fs::create_dir_all(f.dir.join("dir/sub")).unwrap();
                for (target, name) in [
                    ("dir", "alias"),
                    ("sub", "dir/alias.cfg"),
                    ("missing", "dir/sub/link.cfg"),
                    ("missing", "dir/link.cfg"),
                    ("cycle", "cycle"),
                ] {
                    symlink(target, f.dir.join(name)).unwrap();
                }
                for (pattern, expected) in [
                    (
                        "dir",
                        "dir: required registered file is absent or not a regular file",
                    ),
                    (
                        "alias/sub",
                        "alias/sub: registered input must not traverse a symlink",
                    ),
                    (
                        "alias/*",
                        "config_inputs: alias/*: registered glob root is a symlink",
                    ),
                    (
                        "dir/link.cfg",
                        "dir/link.cfg: registered input must not traverse a symlink",
                    ),
                    (
                        "dir/**/*.cfg",
                        "dir/link.cfg: registered input must not traverse a symlink",
                    ),
                ] {
                    f.data["config_inputs"] = required(&[pattern]);
                    f.data["config_inputs"]["include"][0]["optional"] = json!(true);
                    f.fails(expected);
                }
                for pattern in ["dir/alias.*", "alias/absent", "cycle/absent"] {
                    f.data["config_inputs"] = required(&[pattern]);
                    f.data["config_inputs"]["include"][0]["optional"] = json!(true);
                    assert!(f.run().unwrap().1.is_empty());
                }
            }

            #[test]
            fn module_conflicts_use_include_order_and_dependencies_use_sorted_paths() {
                let mut f = Fixture::new();
                for name in ["A.B.lean", "A/B.lean", "a.txt", "z.txt"] {
                    let path = f.dir.join(name);
                    fs::create_dir_all(path.parent().unwrap()).unwrap();
                    fs::write(path, "").unwrap();
                }
                f.data["report_modules"] = required(&["A/B.lean", "A.B.lean"]);
                f.data["dependency_sources"] = required(&["z.txt", "a.txt"]);
                f.fails("A.B.lean: conflicting module name A.B");
                f.data["report_modules"] = required(&["A/B.lean"]);
                f.fails("a.txt: dependency_sources must select Lean source files");
            }

            #[test]
            fn declaration_preserves_json_key_and_value_positions() {
                let f = Fixture::new();
                let path = f.dir.join(MANIFEST);
                for (text, expected) in [
                    (
                        r#"{"雪""#,
                        "Expecting ':' delimiter: line 1 column 5 (char 4)",
                    ),
                    (
                        r#"{"雪":"a""#,
                        "Expecting ',' delimiter: line 1 column 9 (char 8)",
                    ),
                    (
                        r#"{"雪":"\q"}"#,
                        r"Invalid \escape: line 1 column 7 (char 6)",
                    ),
                    (
                        r#"{"雪":"\u12"}"#,
                        r"Invalid \uXXXX escape: line 1 column 8 (char 7)",
                    ),
                    (
                        r#"{"a":{"b":1"#,
                        "Expecting ',' delimiter: line 1 column 12 (char 11)",
                    ),
                    (
                        r#"{"a":{"b":1,"#,
                        "Expecting property name enclosed in double quotes: line 1 column 13 (char 12)",
                    ),
                ] {
                    fs::write(&path, text).unwrap();
                    assert_eq!(
                        select(&f.dir).unwrap_err().to_string(),
                        format!("{MANIFEST}: declaration: {expected}"),
                        "{text:?}"
                    );
                }
            }

            #[test]
            fn validation_reports_first_authored_scope_and_innermost_duplicate() {
                let mut f = Fixture::new();
                f.data["producer_scopes"] = json!({"lean-report":null,"scribe-content":false});
                let root = f.dir.clone();
                let path = f.dir.join(MANIFEST);
                let text = f.data.to_string().replace(
                    r#""lean-report":null,"scribe-content":false"#,
                    r#""scribe-content":false,"lean-report":null"#,
                );
                fs::write(&path, text).unwrap();
                assert_eq!(
                    select(&root).unwrap_err().to_string(),
                    format!(
                        "{MANIFEST}: producer_scopes.scribe-content: expected fields ['exclude', 'include'], got bool"
                    )
                );
                fs::write(&path, r#"{"x":0,"x":{"y":0,"y":1}}"#).unwrap();
                assert_eq!(
                    select(&root).unwrap_err().to_string(),
                    format!("{MANIFEST}: declaration: {MANIFEST}: y: duplicate JSON field")
                );
            }

            #[test]
            fn manifest_requires_utf8_text_and_unique_decoded_keys() {
                let f = Fixture::new();
                let root = f.dir.clone();
                let path = f.dir.join(MANIFEST);
                fs::write(
                    &path,
                    br#"{"config_inputs":{"include":[],"\u0069nclude":[]}}"#,
                )
                .unwrap();
                assert_eq!(
                    select(&root).unwrap_err().to_string(),
                    format!("{MANIFEST}: declaration: {MANIFEST}: include: duplicate JSON field")
                );
                let utf16: Vec<_> = f
                    .data
                    .to_string()
                    .encode_utf16()
                    .flat_map(u16::to_le_bytes)
                    .collect();
                fs::write(&path, utf16).unwrap();
                assert_eq!(
                    select(&root).unwrap_err().to_string(),
                    format!(
                        "{MANIFEST}: declaration: Expecting property name enclosed in double quotes: line 1 column 2 (char 1)"
                    )
                );
                fs::write(&path, "{\r\n \"meta\":").unwrap();
                assert_eq!(
                    select(&root).unwrap_err().to_string(),
                    format!("{MANIFEST}: declaration: Expecting value: line 2 column 9 (char 10)")
                );
            }
        }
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
