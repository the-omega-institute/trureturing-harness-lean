//! Read import evidence without extracting archive paths into the checkout.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (regular && !seen)
))]
fn selected_entry(regular: bool, seen: bool) -> bool {
    regular && !seen
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (valid_trace && claimed > 0 && claimed == verified)
))]
fn verified_module(valid_trace: bool, claimed: usize, verified: usize) -> bool {
    valid_trace && claimed > 0 && claimed == verified
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use serde::Deserialize;
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};
    use std::{
        collections::{BTreeMap, BTreeSet},
        env,
        error::Error,
        ffi::OsStr,
        fs::{self, File},
        io::{self, Read, Write},
        os::unix::fs::DirBuilderExt,
        path::{Component, Path, PathBuf},
        process::{Command, ExitCode, Stdio},
    };

    const PARTS: [&str; 5] = ["olean", "olean.server", "olean.private", "ir.sig", "ir"];
    const NIL: &str = "00000000000006bb";
    type Result<T> = std::result::Result<T, Box<dyn Error>>;

    #[derive(Deserialize)]
    struct Module {
        build: PathBuf,
        #[serde(default)]
        extra_builds: Vec<Value>,
        #[serde(default)]
        conditional_backends: bool,
        #[serde(default)]
        plugin_input: bool,
    }
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Request {
        archive: PathBuf,
        sha256: String,
        members: BTreeSet<String>,
        modules: BTreeMap<String, Module>,
    }

    fn hash(s: &str) -> bool {
        s.len() == 16
            && s.bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
    }

    fn pairs(v: &Value) -> Option<&[Value]> {
        let rows = v.as_array()?;
        rows.iter()
            .all(|r| {
                r.as_array()
                    .is_some_and(|r| r.len() == 2 && r[0].is_string())
            })
            .then_some(rows)
    }
    fn section<'a>(tree: &'a Value, name: &str) -> Option<&'a Value> {
        let mut rows = pairs(tree)?.iter().filter(|v| v[0] == name);
        let row = rows.next()?;
        rows.next().is_none().then_some(&row[1])
    }
    fn empty(v: &Value) -> bool {
        v == NIL || pairs(v).is_some_and(|rows| rows.iter().all(|r| empty(&r[1])))
    }
    fn edges(v: &Value, modern: bool) -> Option<Vec<Value>> {
        if v == NIL {
            return Some(Vec::new());
        }
        let rows = pairs(v)?;
        if rows.is_empty() || rows.len() % 2 != 0 {
            return None;
        }
        let mut edges = Vec::new();
        for pair in rows.chunks_exact(2) {
            let (name, mode) = pair[0][0]
                .as_str()?
                .strip_suffix(')')?
                .rsplit_once(" transitive imports (")?;
            let label = match mode {
                "public" if modern => ":importArts",
                "meta" if modern => ":importArts (meta)",
                "all" if modern => ":importAllArts",
                "legacy" if !modern => ":importAllArts",
                _ => return None,
            };
            let trans = pair[0][1].as_str()?;
            let arts = pair[1][1].as_str()?;
            if name.is_empty()
                || name.contains('\n')
                || pair[1][0] != format!("{name}{label}")
                || !hash(trans)
                || !hash(arts)
            {
                return None;
            }
            edges.push(json!([name, mode, trans, arts]));
        }
        Some(edges)
    }

    fn record(doc: &Value, module: &Module) -> Option<Value> {
        if doc["synthetic"] != false || doc["schemaVersion"] != "2025-09-10" {
            return None;
        }
        let out = &doc["outputs"];
        let modern = out["m"].as_bool()?;
        let oleans = out["o"].as_array()?;
        if oleans.len() != if modern { 3 } else { 1 } {
            return None;
        }
        let mut parts = Vec::new();
        for (suffix, v) in PARTS
            .iter()
            .zip(oleans.iter().chain([&out["rs"], &out["r"]]))
            .take(if modern { 5 } else { 1 })
        {
            let item = v.as_str()?.strip_suffix(suffix)?.strip_suffix('.')?;
            if !hash(item) {
                return None;
            }
            parts.push(item);
        }
        let inputs = &doc["inputs"];
        let deps = section(inputs, "deps")?;
        let imports = edges(section(deps, "imports")?, modern)?;
        let native = module.plugin_input
            || module.conditional_backends
            || !module.extra_builds.is_empty()
            || !section(inputs, "libs").is_some_and(empty)
            || pairs(deps)?
                .iter()
                .any(|r| r[0] != "imports" && !empty(&r[1]));
        Some(json!({"parts":parts,"imports":imports,"native":native}))
    }

    struct Scratch(PathBuf);
    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
    type Files = BTreeMap<(String, String), PathBuf>;

    fn selected(req: &Request) -> Result<BTreeMap<Vec<u8>, (String, String)>> {
        let mut entries = BTreeMap::new();
        for (name, module) in &req.modules {
            if !req.members.contains(name)
                || name.contains('/')
                || name.split('.').any(str::is_empty)
                || module
                    .build
                    .components()
                    .any(|p| !matches!(p, Component::Normal(_) | Component::CurDir))
            {
                return Err("module outside indexed compiler archive".into());
            }
            let mut prefix = PathBuf::new();
            for p in module.build.components() {
                if let Component::Normal(c) = p {
                    prefix.push(c);
                }
            }
            prefix.push("lib/lean");
            prefix.push(name.replace('.', "/"));
            for suffix in std::iter::once("trace".to_owned()).chain(
                PARTS
                    .iter()
                    .flat_map(|p| [p.to_string(), format!("{p}.hash")]),
            ) {
                let key = prefix
                    .with_extension(&suffix)
                    .as_os_str()
                    .as_encoded_bytes()
                    .to_vec();
                if entries.insert(key, (name.clone(), suffix)).is_some() {
                    return Err("ambiguous compiler artifact".into());
                }
            }
        }
        Ok(entries)
    }

    fn extract(req: &Request, dir: &Path) -> Result<Files> {
        let wanted = selected(req)?;
        let mut files = Files::new();
        // Verify the same bytes that will be parsed, including any trailing data.
        let compressed = dir.join("archive");
        let mut copy = File::create_new(&compressed)?;
        let mut input = File::open(&req.archive)?;
        let mut sha = Sha256::new();
        let mut buf = [0; 65536];
        loop {
            let n = input.read(&mut buf)?;
            if n == 0 {
                break;
            }
            sha.update(&buf[..n]);
            copy.write_all(&buf[..n])?;
        }
        drop(copy);
        if format!("{:x}", sha.finalize()) != req.sha256 {
            return Err("compiler archive digest differs".into());
        }
        let mut tar = tar::Archive::new(flate2::read::GzDecoder::new(File::open(compressed)?));
        for entry in tar.entries()? {
            let mut e = entry?;
            let Some(key) = wanted.get(e.path_bytes().as_ref()) else {
                continue;
            };
            if !selected_entry(e.header().entry_type().is_file(), files.contains_key(key)) {
                return Err("invalid archived compiler artifact".into());
            }
            let path = dir.join(files.len().to_string());
            let mut f = File::create_new(&path)?;
            let size = if key.1.ends_with(".hash") {
                e.size().min(17)
            } else {
                e.size()
            };
            if io::copy(&mut e.by_ref().take(size), &mut f)? != size {
                return Err("truncated compiler artifact".into());
            }
            files.insert(key.clone(), path);
        }
        io::copy(&mut tar.into_inner(), &mut io::sink())?;
        Ok(files)
    }

    pub(crate) fn readings(
        dir: &Path,
        files: &[&PathBuf],
        traces: &[&PathBuf],
    ) -> Result<Vec<String>> {
        let reader = dir.join("ModuleArtifactHashes.lean");
        fs::write(&reader, include_bytes!("../ModuleArtifactHashes.lean"))?;
        let request = serde_json::to_vec(&json!({"files":files,"localTraces":traces,"traces":[]}))?;
        let mut child = Command::new("lean")
            .arg("--run")
            .arg(reader)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let write = child
            .stdin
            .take()
            .ok_or("missing Lean reader input")?
            .write_all(&request);
        let output = child.wait_with_output()?;
        write?;
        if !output.status.success() {
            return Err("Lake hash reader failed".into());
        }
        let result: Vec<_> = String::from_utf8(output.stdout)?
            .lines()
            .map(str::to_owned)
            .collect();
        if result.len() != files.len() + traces.len() {
            return Err("incomplete Lake readings".into());
        }
        Ok(result)
    }

    pub(crate) fn inspect(request: Value) -> Result<Value> {
        read(serde_json::from_value(request)?)
    }

    fn read(req: Request) -> Result<Value> {
        let path = env::temp_dir()
            .canonicalize()?
            .join(format!("compiler-archive-{}", std::process::id()));
        fs::DirBuilder::new().mode(0o700).create(&path)?;
        let dir = Scratch(path);
        let files = extract(&req, &dir.0)?;
        let mut result = BTreeMap::new();
        let mut pending = Vec::new();
        let mut products = Vec::new();
        let mut traces = Vec::new();
        'modules: for (name, module) in &req.modules {
            result.insert(name, Value::Null);
            let file = |s: &str| files.get(&(name.clone(), s.to_owned()));
            let Some(path) = file("trace") else { continue };
            let Ok(doc) = serde_json::from_slice(&fs::read(path)?) else {
                continue;
            };
            let Some(row) = record(&doc, module) else {
                continue;
            };
            let mut parts = Vec::new();
            for (hash, suffix) in row["parts"]
                .as_array()
                .ok_or("missing parts")?
                .iter()
                .zip(PARTS)
            {
                let (Some(f), Some(sidecar)) = (file(suffix), file(&format!("{suffix}.hash")))
                else {
                    continue 'modules;
                };
                if fs::read(sidecar)? != hash.as_str().ok_or("missing hash")?.as_bytes() {
                    continue 'modules;
                }
                parts.push(f);
            }
            products.extend(parts);
            traces.push(path);
            pending.push((name, row));
        }
        if !pending.is_empty() {
            let actual = readings(&dir.0, &products, &traces)?;
            let (hashes, statuses) = actual.split_at(products.len());
            let mut hashes = hashes.iter();
            for ((name, row), status) in pending.into_iter().zip(statuses) {
                let expected = row["parts"].as_array().ok_or("missing parts")?;
                let verified = expected
                    .iter()
                    .zip(hashes.by_ref())
                    .filter(|(a, b)| a.as_str() == Some(b.as_str()))
                    .count();
                if verified_module(status == "valid", expected.len(), verified) {
                    result.insert(name, row);
                }
            }
        }
        Ok(json!({"archive":req.sha256,"modules":result}))
    }
    pub fn run(path: &OsStr) -> ExitCode {
        let request = || -> Result<Value> { read(serde_json::from_slice(&fs::read(path)?)?) };
        match request() {
            Ok(v) => {
                println!("{v}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("compiler archive: {e}");
                ExitCode::FAILURE
            }
        }
    }
}
