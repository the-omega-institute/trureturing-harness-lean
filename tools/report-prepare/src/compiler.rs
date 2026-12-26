//! Reconstruct the prepared compiler graph from Lake traces and compiled headers.
//! All workspace reads and file observations share the caller's receipt session.

#![cfg(not(verus_keep_ghost))]

use crate::policy::{import_kind, ImportKind};
use crate::receipt::{fold, input_hash, valid_hash, Result, Session};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

const PARTS: [&str; 5] = ["olean", "olean.server", "olean.private", "ir.sig", "ir"];

// ReportWorkspace.wireHeader: module, isExported, isMeta, importAll.
pub(super) type Import = (String, bool, bool, bool);
type Pair = [u64; 2]; // transitive imports, artifacts

struct Module {
    source: PathBuf,
    source_hash: Option<u64>,
    compiler_hash: u64,
    extra: u64,
    libraries: u64,
    parts: Vec<(PathBuf, u64)>,
    imports: Vec<Import>,
    edges: Option<Vec<Pair>>,
}

struct Exports {
    public: Pair,
    meta: Pair,
    all: Pair,
    legacy: Pair,
}

fn digest(text: &str) -> Result<u64> {
    if !valid_hash(text) {
        return Err("invalid Lake hash".into());
    }
    Ok(u64::from_str_radix(text, 16)?)
}

fn leaf(value: &Value) -> Result<u64> {
    digest(value.as_str().ok_or("expected a Lake hash")?)
}

fn prerequisite(value: &Value) -> Result<u64> {
    if value.is_array() {
        digest(&input_hash(value)?)
    } else {
        leaf(value)
    }
}

// Metadata has checked the input tree. A repeated section is not authoritative.
fn unique(tree: &Value, matches: impl Fn(&str) -> bool) -> Option<&Value> {
    let mut values = tree
        .as_array()?
        .iter()
        .filter_map(|row| matches(row[0].as_str()?).then_some(&row[1]));
    let value = values.next()?;
    values.next().is_none().then_some(value)
}

fn section<'a>(tree: &'a Value, name: &str) -> Option<&'a Value> {
    unique(tree, |label| label == name)
}

// Check both captions against the ordered compiled header. Hashes alone cannot
// distinguish all from legacy, or identify a relabelled dependency.
fn read_edges(name: &str, tree: &Value, modern: bool, imports: &[Import]) -> Result<Vec<Pair>> {
    if tree.is_string() && leaf(tree)? == fold([]) {
        if imports.is_empty() {
            return Ok(Vec::new());
        }
        return Err(format!("stale compiler import trace: {name}").into());
    }
    let rows = tree
        .as_array()
        .filter(|rows| !rows.is_empty() && rows.len().is_multiple_of(2))
        .ok_or_else(|| format!("invalid compiler import trace: {name}"))?;
    if rows.len() / 2 != imports.len() {
        return Err(format!("stale compiler import trace: {name}").into());
    }
    let mut edges = Vec::with_capacity(imports.len());
    for ((dep, _, meta, all), pair) in imports.iter().zip(rows.chunks_exact(2)) {
        let (kind, suffix) = match import_kind(modern, *meta, *all) {
            ImportKind::Legacy => ("legacy", ":importAllArts"),
            ImportKind::All => ("all", ":importAllArts"),
            ImportKind::Meta => ("meta", ":importArts (meta)"),
            ImportKind::Public => ("public", ":importArts"),
        };
        if dep.is_empty()
            || dep.contains('\n')
            || pair[0][0] != format!("{dep} transitive imports ({kind})")
            || pair[1][0] != format!("{dep}{suffix}")
        {
            return Err(format!("stale compiler import trace: {name}").into());
        }
        edges.push([leaf(&pair[0][1])?, leaf(&pair[1][1])?]);
    }
    Ok(edges)
}

fn artifacts(olean: &Path, output: &Value, modern: bool) -> Option<Vec<(PathBuf, u64)>> {
    let oleans = output["o"].as_array()?;
    if output["m"].as_bool()? != modern || oleans.len() != if modern { 3 } else { 1 } {
        return None;
    }
    let descriptors = oleans.iter().chain([&output["rs"], &output["r"]]);
    let mut parts = Vec::new();
    for (suffix, item) in PARTS
        .iter()
        .zip(descriptors)
        .take(if modern { 5 } else { 1 })
    {
        let hash = item.as_str()?.strip_suffix(*suffix)?.strip_suffix('.')?;
        parts.push((olean.with_extension(suffix), digest(hash).ok()?));
    }
    Some(parts)
}

fn regular(path: &Path) -> Result<&str> {
    if !path.is_file() {
        return Err(format!("expected a regular compiler input: {}", path.display()).into());
    }
    path.to_str()
        .ok_or_else(|| "invalid UTF-8 compiler input path".into())
}

fn widget_extra(s: &mut Session, widget: &Path) -> Result<u64> {
    // Lake's inputDir visits paths in component order, without descending
    // through directory symlinks. Track directories to catch added sources.
    let mut directories = vec![widget.join("src")];
    let mut files = Vec::new();
    while let Some(dir) = directories.pop() {
        s.track(&dir)?;
        for entry in fs::read_dir(dir)? {
            let entry = entry?;
            let path = entry.path();
            let kind = entry.file_type()?;
            if kind.is_dir() {
                directories.push(path);
            } else if kind.is_symlink() && path.is_dir() {
                s.track(&path)?;
            } else if matches!(
                path.extension().and_then(|s| s.to_str()),
                Some("ts" | "tsx" | "js" | "jsx")
            ) && path.is_file()
            {
                files.push(path);
            }
        }
    }
    files.sort();
    let count = files.len();
    files.extend(
        [
            "rollup.config.js",
            "tsconfig.json",
            "package-lock.json",
            "package.json",
        ]
        .map(|file| widget.join(file)),
    );
    for file in &files {
        regular(file)?;
    }
    let (_, hashes) = s.hashes(&[], &files)?;
    let hashes = hashes
        .iter()
        .map(|h| digest(h))
        .collect::<Result<Vec<_>>>()?;
    let [rollup, tsconfig, lock, package] = hashes.get(count..).ok_or("missing widget hashes")?
    else {
        return Err("invalid widget hash count".into());
    };
    let trace = s.metadata(&widget.join("package-lock.json.trace"), false)?;
    let nil = fold([]);
    if leaf(&trace["depHash"])? != fold([*package, nil]) {
        return Err("stale ProofWidgets package lock".into());
    }
    let sources = fold(hashes[..count].iter().copied());
    let js = fold([sources, *rollup, *tsconfig, *lock]);
    Ok(fold([nil, js]))
}

fn synthetic_extra(
    s: &mut Session,
    widgets: &mut BTreeMap<PathBuf, u64>,
    name: &str,
    source: &Path,
) -> Result<u64> {
    if name.starts_with("ProofWidgets.") {
        let widget = source
            .ancestors()
            .nth(name.split('.').count())
            .ok_or("invalid ProofWidgets source path")?
            .join("widget");
        let marker = widget.join("js/lake.trace");
        if marker.try_exists()? && marker.is_file() {
            if let Some(hash) = widgets.get(&widget) {
                return Ok(*hash);
            }
            s.track(&marker)?;
            let hash = widget_extra(s, &widget)?;
            widgets.insert(widget, hash);
            return Ok(hash);
        }
    }
    Ok(fold([fold([])]))
}

fn inputs(s: &mut Session, name: &str, widgets: &mut BTreeMap<PathBuf, u64>) -> Result<Module> {
    let olean = s.olean(name)?;
    let location = s.lookup(name)?;
    let source = location["source"]
        .as_str()
        .map(Path::new)
        .filter(|p| p.is_file())
        .ok_or_else(|| format!("missing source for module: {name}"))?
        .canonicalize()?;
    let document = s.metadata(&olean.with_extension("trace"), true)?;
    s.track(&olean)?;
    let path = regular(&olean)?;
    let (modern, header) = match s.scoped.get(name) {
        Some((header, _)) => header.clone(),
        None => serde_json::from_value(s.query(json!(["header", path]))?)?,
    };
    let mut imports = Vec::new();
    for row in header {
        // Toolchain modules are not part of Lake's workspace import graph.
        if s.lookup(&row.0)?["workspace"]
            .as_bool()
            .ok_or("invalid workspace membership")?
        {
            imports.push(row);
        }
    }
    let parts = artifacts(&olean, &document["outputs"], modern)
        .ok_or_else(|| format!("invalid compiler output descriptors: {name}"))?;
    let (source_hash, extra, libraries, edges) = if document["synthetic"]
        .as_bool()
        .ok_or("invalid trace kind")?
    {
        // Lake archives omit the input tree. Recompute the same dependency
        // hash below, using the prepared source, header and configuration.
        (
            None,
            synthetic_extra(s, widgets, name, &source)?,
            fold([fold([]); 4]),
            None,
        )
    } else {
        let tree = &document["inputs"];
        let deps = section(tree, "deps")
            .ok_or_else(|| format!("invalid compiler dependencies: {name}"))?;
        let edges = read_edges(
            name,
            section(deps, "imports").ok_or("missing compiler imports")?,
            modern,
            &imports,
        )?;
        section(tree, &format!("Module.name: {name}"))
            .ok_or_else(|| format!("wrong module in compiler trace: {name}"))?;
        let source_hash = unique(tree, |caption| caption.ends_with(".lean"))
            .ok_or_else(|| format!("missing compiler source hash: {name}"))?;
        let extra = unique(deps, |label| label != "imports")
            .ok_or_else(|| format!("invalid compiler extras: {name}"))?;
        let libraries = section(tree, "libs").ok_or("missing compiler libraries")?;
        (
            Some(leaf(source_hash)?),
            prerequisite(extra)?,
            prerequisite(libraries)?,
            Some(edges),
        )
    };
    Ok(Module {
        source,
        source_hash,
        compiler_hash: leaf(&document["depHash"])?,
        extra,
        libraries,
        parts,
        imports,
        edges,
    })
}

impl Module {
    fn modern(&self) -> bool {
        self.parts.len() > 1
    }

    fn exports(&self, name: &str, verified: &BTreeMap<&str, Exports>) -> Result<Exports> {
        let mut public = Vec::new();
        let mut meta = Vec::new();
        let mut all = Vec::new();
        let mut legacy = Vec::new();
        for (i, (dep, exported, is_meta, import_all)) in self.imports.iter().enumerate() {
            let d = verified
                .get(dep.as_str())
                .ok_or("missing compiler dependency")?;
            let ordinary = if *is_meta { d.meta } else { d.public };
            let declared = if *import_all { d.all } else { ordinary };
            let built = match import_kind(self.modern(), *is_meta, *import_all) {
                ImportKind::Legacy => d.legacy,
                ImportKind::Public => d.public,
                ImportKind::Meta => d.meta,
                ImportKind::All => d.all,
            };
            if self
                .edges
                .as_ref()
                .is_some_and(|edges| edges.get(i) != Some(&built))
            {
                return Err(format!("stale compiler import trace: {name}").into());
            }
            if *exported {
                public.extend(ordinary);
            }
            meta.extend(d.meta);
            all.extend(declared);
            legacy.extend(d.legacy);
        }
        let first = self.parts[0].1;
        let meta_parts = std::iter::once(first).chain(self.parts.iter().skip(3).map(|p| p.1));
        let full = fold(self.parts.iter().map(|p| p.1));
        Ok(Exports {
            public: [fold(public), fold([first])],
            meta: [fold(meta), fold(meta_parts)],
            all: [fold(all), full],
            legacy: [fold(legacy), full],
        })
    }

    fn check_config(
        &self,
        s: &mut Session,
        name: &str,
        source: u64,
        exports: &Exports,
    ) -> Result<()> {
        // The build uses exactly the "all" sequence for modern modules, and
        // the "legacy" sequence for single-part modules.
        let imports = if self.modern() {
            exports.all[0]
        } else {
            exports.legacy[0]
        };
        let (platform, config) = match s.scoped.get(name) {
            Some(((modern, _), config)) if *modern == self.modern() => config.clone(),
            _ => {
                serde_json::from_value(s.query(json!(["compiler-config", name, self.modern()]))?)?
            }
        };
        let mut current = vec![fold([self.extra, imports]), self.libraries];
        if let Some(platform) = platform {
            current.push(digest(&platform)?);
        }
        let [lean, options, mode, module, package, args] = config;
        current.extend([
            digest(&lean)?,
            source,
            digest(&options)?,
            digest(&mode)?,
            digest(&module)?,
            digest(&package)?,
            digest(&args)?,
        ]);
        if fold(current) != self.compiler_hash {
            return Err(
                format!("compiler input hash differs from prepared configuration: {name}").into(),
            );
        }
        Ok(())
    }
}

type Graph = BTreeMap<String, Module>;

// Keep one reading per path in each hash domain, in discovery order.
fn batch<'a>(paths: impl Iterator<Item = &'a PathBuf>) -> Result<Vec<PathBuf>> {
    let mut seen = BTreeSet::new();
    let mut files = Vec::new();
    for path in paths {
        if seen.insert(path) {
            regular(path)?;
            files.push(path.clone());
        }
    }
    Ok(files)
}

fn readings(files: Vec<PathBuf>, hashes: Vec<String>) -> Result<BTreeMap<PathBuf, u64>> {
    files
        .into_iter()
        .zip(hashes)
        .map(|(path, hash)| Ok((path, digest(&hash)?)))
        .collect()
}

// Schedule prerequisites before users, in first-seen order within a
// frontier. Repeated imports count once per occurrence on both sides.
fn schedule<'a>(graph: &'a Graph, order: &'a [String]) -> Result<Vec<&'a str>> {
    let mut remaining = BTreeMap::new();
    let mut users: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    let mut ready = Vec::with_capacity(graph.len());
    for name in order {
        let imports = &graph[name].imports;
        for key in std::iter::once(name.as_str()).chain(imports.iter().map(|i| i.0.as_str())) {
            let count = graph[key].imports.len();
            if remaining.insert(key, count).is_none() && count == 0 {
                ready.push(key);
            }
        }
        for (dep, ..) in imports {
            users.entry(dep).or_default().push(name);
        }
    }

    let mut next = 0;
    while next < ready.len() {
        if let Some(waiting) = users.get(ready[next]) {
            for &user in waiting {
                let count = remaining.get_mut(user).ok_or("unknown compiler module")?;
                *count -= 1;
                if *count == 0 {
                    ready.push(user);
                }
            }
        }
        next += 1;
    }
    if ready.len() != graph.len() {
        return Err("cycle in compiler imports".into());
    }
    Ok(ready)
}

struct Verified<'a> {
    binaries: BTreeMap<PathBuf, u64>,
    exports: BTreeMap<&'a str, Exports>,
}

fn prepare<'a>(
    s: &mut Session,
    graph: &'a Graph,
    order: &'a [String],
    files: &[PathBuf],
) -> Result<Verified<'a>> {
    let binaries = batch(
        order
            .iter()
            .flat_map(|name| graph[name].parts.iter().map(|p| &p.0))
            .chain(files),
    )?;
    let texts = batch(order.iter().map(|name| &graph[name].source))?;
    let (binary_hashes, text_hashes) = s.hashes(&binaries, &texts)?;
    let binaries = readings(binaries, binary_hashes)?;
    let texts = readings(texts, text_hashes)?;
    let mut verified = BTreeMap::new();
    for name in schedule(graph, order)? {
        let module = &graph[name];
        let source = texts[&module.source];
        if module
            .source_hash
            .is_some_and(|expected| source != expected)
        {
            return Err(format!("stale compiler source: {name}").into());
        }
        for (path, expected) in &module.parts {
            if binaries[path] != *expected {
                return Err(
                    format!("compiler artifact differs from trace: {}", path.display()).into(),
                );
            }
        }
        let exports = module.exports(name, &verified)?;
        module.check_config(s, name, source, &exports)?;
        verified.insert(name, exports);
    }
    Ok(Verified {
        binaries,
        exports: verified,
    })
}

// Native link order is a postorder traversal per executable, not the
// verification order. Only this traversal deduplicates the declared imports.
fn collect(graph: &Graph, root: &str) -> Vec<String> {
    let mut seen = BTreeSet::new();
    let mut result = Vec::new();
    let mut stack = vec![(root, false)];
    while let Some((name, finished)) = stack.pop() {
        if finished {
            if name != root {
                result.push(name.to_owned());
            }
        } else if seen.insert(name) {
            stack.push((name, true));
            for (dep, ..) in graph[name].imports.iter().rev() {
                stack.push((dep.as_str(), false));
            }
        }
    }
    result
}

fn graph(s: &mut Session, roots: &[&str]) -> Result<(Graph, Vec<String>)> {
    let mut pending: Vec<_> = roots.iter().map(|name| (*name).to_owned()).collect();
    let mut widgets = BTreeMap::new();
    let mut graph = Graph::new();
    let mut order = Vec::new();
    while let Some(name) = pending.pop() {
        if graph.contains_key(&name) {
            continue;
        }
        let module = inputs(s, &name, &mut widgets)?;
        pending.extend(module.imports.iter().map(|row| row.0.clone()));
        order.push(name.clone());
        graph.insert(name, module);
    }
    Ok((graph, order))
}

pub(super) struct Report {
    pub files: BTreeMap<PathBuf, u64>,
    // Ordered importAllArts tree for each requested root.
    pub inputs: BTreeMap<String, Value>,
}

pub(super) fn report(
    s: &mut Session,
    roots: &[&str],
    sources: &BTreeMap<&str, PathBuf>,
    files: &[PathBuf],
) -> Result<Report> {
    let (graph, order) = graph(s, roots)?;
    let verified = prepare(s, &graph, &order, files)?;
    let mut inputs = BTreeMap::new();
    for &name in roots {
        if inputs.contains_key(name) {
            continue;
        }
        let module = &graph[name];
        let mut rows = Vec::new();
        let stem = name.replace('.', "/");
        for (suffix, (_, digest)) in PARTS.iter().zip(&module.parts) {
            rows.push(json!([
                format!("{stem}.{suffix}"),
                format!("{digest:016x}")
            ]));
        }
        // A claim may be a separate target with no report row.
        let expected = sources.get(name).unwrap_or(&module.source).canonicalize()?;
        if !crate::policy::complete_export(
            expected.as_os_str().as_encoded_bytes(),
            module.source.as_os_str().as_encoded_bytes(),
            module.parts.len(),
            rows.len(),
        ) {
            return Err(format!("inconsistent report source or incomplete export: {name}").into());
        }
        let legacy = verified.exports[name].legacy[0];
        rows.push(json!([
            format!("{name} transitive imports (legacy)"),
            format!("{legacy:016x}")
        ]));
        let tree = json!([format!("{name}:importAllArts"), rows]);
        inputs.insert(name.to_owned(), tree);
    }
    Ok(Report {
        files: verified.binaries,
        inputs,
    })
}

pub(crate) fn verify(s: &mut Session, roots: &[&str]) -> Result<BTreeMap<String, Vec<String>>> {
    if roots.is_empty()
        || roots
            .iter()
            .any(|r| r.contains('/') || r.split('.').any(str::is_empty))
    {
        return Err("invalid executable roots".into());
    }
    let (graph, order) = graph(s, roots)?;
    prepare(s, &graph, &order, &[])?;

    let mut result = BTreeMap::new();
    for &root in roots {
        let expected = s
            .root
            .join("tools/lean-inspector")
            .join(format!("{}.lean", root.replace('.', "/")));
        if !expected
            .canonicalize()
            .is_ok_and(|path| path == graph[root].source)
        {
            return Err(format!("unexpected executable source for {root}").into());
        }
        result.insert(root.to_owned(), collect(&graph, root));
    }
    Ok(result)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn module(names: &[&str]) -> Module {
        Module {
            source: "A.lean".into(),
            source_hash: None,
            compiler_hash: 0,
            extra: 0,
            libraries: 0,
            parts: vec![("A.olean".into(), 1)],
            imports: names
                .iter()
                .map(|name| (name.to_string(), true, false, false))
                .collect(),
            edges: None,
        }
    }

    #[test]
    fn repeated_imports_preserve_compiler_order_but_link_once() {
        let graph = Graph::from([
            ("A".to_string(), module(&["B", "C", "B"])),
            ("B".to_string(), module(&["D"])),
            ("C".to_string(), module(&["D"])),
            ("D".to_string(), module(&[])),
        ]);
        assert_eq!(collect(&graph, "A"), ["D", "B", "C"]);
        let mut computed = BTreeMap::new();
        for name in ["D", "B", "C"] {
            computed.insert(name, graph[name].exports(name, &computed).unwrap());
        }
        let a = graph["A"].exports("A", &computed).unwrap();
        assert_eq!(
            a.legacy[0],
            fold(
                [
                    computed["B"].legacy,
                    computed["C"].legacy,
                    computed["B"].legacy
                ]
                .into_iter()
                .flatten()
            )
        );
        assert_ne!(
            a.legacy[0],
            fold(
                [computed["B"].legacy, computed["C"].legacy]
                    .into_iter()
                    .flatten()
            )
        );
    }

    #[test]
    fn import_modes_bind_both_labels_and_each_ordered_edge() {
        for (modern, meta, all, kind, suffix, pair) in [
            (false, true, true, "legacy", ":importAllArts", [7, 8]),
            (true, false, false, "public", ":importArts", [1, 2]),
            (true, true, false, "meta", ":importArts (meta)", [3, 4]),
            (true, true, true, "all", ":importAllArts", [5, 6]),
        ] {
            let mut m = module(&[]);
            m.imports.push(("Dep".into(), true, meta, all));
            if modern {
                m.parts.resize(5, ("part".into(), 1));
            }
            let known = BTreeMap::from([(
                "Dep",
                Exports {
                    public: [1, 2],
                    meta: [3, 4],
                    all: [5, 6],
                    legacy: [7, 8],
                },
            )]);
            let mut tree = json!([
                [
                    format!("Dep transitive imports ({kind})"),
                    format!("{:016x}", pair[0])
                ],
                [format!("Dep{suffix}"), format!("{:016x}", pair[1])]
            ]);
            m.edges = Some(read_edges("A", &tree, modern, &m.imports).unwrap());
            assert!(m.exports("A", &known).is_ok());
            m.edges.as_mut().unwrap()[0][1] += 1;
            assert!(m.exports("A", &known).is_err());
            tree[1][0] = json!("Dep:wrong");
            assert!(read_edges("A", &tree, modern, &m.imports).is_err());
        }
    }
}
