//! Module discovery and staging order for the frozen Inspector read.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(next => ensures
    (next is None) <==> (remaining == 0),
    next is Some ==> next.unwrap() + 1 == remaining,
    (next == Some(0usize)) <==> (remaining == 1)
))]
fn consume_edge(remaining: usize) -> Option<usize> {
    if remaining == 0 {
        None
    } else {
        Some(remaining - 1)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (seen == total)))]
fn complete(seen: usize, total: usize) -> bool {
    seen == total
}

#[cfg_attr(verus_keep_ghost, verus_spec(active => ensures
    active == (foundation || commands || inherited)
))]
fn propagates(foundation: bool, commands: bool, inherited: bool) -> bool {
    foundation || commands || inherited
}

#[cfg_attr(verus_keep_ghost, verus_spec(selected => ensures
    (selected is None) <==> (duplicate || (d5 && !present)),
    (selected == Some(true)) <==> (!duplicate && present && touched && !basis && !build && (!checks || portable)),
    (selected == Some(false)) <==> (!duplicate && (!d5 || present) &&
        (!present || !touched || basis || build || (checks && !portable)))
))]
fn admission(
    duplicate: bool,
    d5: bool,
    present: bool,
    touched: bool,
    basis: bool,
    build: bool,
    checks: bool,
    portable: bool,
) -> Option<bool> {
    if duplicate || (d5 && !present) {
        return None;
    }
    Some(present && touched && !basis && !build && (!checks || portable))
}

#[cfg_attr(verus_keep_ghost, verus_spec(route => ensures
    route.0 == (external && !foundation),
    route.1 == (external && omega && !foundation),
    route.1 ==> route.0
))]
fn hosted(external: bool, omega: bool, foundation: bool) -> (bool, bool) {
    (external && !foundation, external && omega && !foundation)
}

#[cfg(not(verus_keep_ghost))]
pub(super) use native::*;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::*;
    use crate::workspace::native::Result;
    use serde::Deserialize;
    use std::collections::{BTreeMap, BTreeSet, VecDeque};
    use std::path::PathBuf;

    pub(in crate::frozen) type Names = BTreeSet<String>;
    pub(in crate::frozen) type Graph = BTreeMap<String, Names>;
    pub(in crate::frozen) type Sources = BTreeMap<String, PathBuf>;

    pub(in crate::frozen) fn root(name: &str) -> &str {
        name.split_once('.').map_or(name, |x| x.0)
    }

    pub(in crate::frozen) fn basis(n: &str) -> bool {
        matches!(root(n), "OmegaInit" | "OmegaMathlib")
    }
    pub(in crate::frozen) fn foundation(n: &str) -> bool {
        basis(n) || root(n) == "OmegaMath"
    }

    #[derive(Deserialize)]
    struct Output {
        imports: Vec<Reading>,
    }
    #[derive(Deserialize)]
    struct Reading {
        errors: Vec<serde_json::Value>,
        result: Option<Header>,
    }
    #[derive(Deserialize)]
    struct Header {
        imports: Vec<Import>,
    }
    #[derive(Deserialize)]
    struct Import {
        module: String,
    }

    pub(in crate::frozen) fn headers(
        graph: &mut Graph,
        files: &Sources,
        bytes: &[u8],
    ) -> Result<()> {
        let out: Output = serde_json::from_slice(bytes)?;
        if !complete(out.imports.len(), files.len()) {
            return Err("unexpected Lean header count".into());
        }
        for (name, row) in files.keys().zip(out.imports) {
            if !row.errors.is_empty() {
                return Err(format!("{name}: {:?}", row.errors).into());
            }
            let info = row
                .result
                .ok_or_else(|| format!("missing imports for {name}"))?;
            let mut imports = Names::new();
            for import in info.imports {
                if import.module.is_empty() {
                    return Err(format!("empty import for {name}").into());
                }
                imports.insert(import.module);
            }
            if graph.insert(name.clone(), imports).is_some() {
                return Err(format!("shadowed module {name}").into());
            }
        }
        Ok(())
    }

    // Initial ties follow the first occurrence of a node or prerequisite in
    // the sorted adjacency lists. Subsequent ties follow FIFO successor order.
    fn order<'a>(graph: &'a Graph, modules: BTreeSet<&'a str>) -> Result<Vec<&'a str>> {
        let mut remaining = BTreeMap::new();
        let mut successors: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
        let mut first = Vec::new();
        let mut observed = BTreeSet::new();
        for &name in &modules {
            if observed.insert(name) {
                first.push(name);
            }
            let mut count = 0;
            for dep in &graph[name] {
                if modules.contains(dep.as_str()) {
                    if observed.insert(dep.as_str()) {
                        first.push(dep);
                    }
                    successors.entry(dep).or_default().push(name);
                    count += 1;
                }
            }
            remaining.insert(name, count);
        }
        let mut ready: VecDeque<_> = first.into_iter().filter(|n| remaining[n] == 0).collect();
        let mut result = Vec::with_capacity(modules.len());
        while let Some(name) = ready.pop_front() {
            result.push(name);
            for &child in successors.get(name).into_iter().flatten() {
                let count = remaining.get_mut(child).ok_or("missing child")?;
                *count = consume_edge(*count).ok_or("invalid import count")?;
                if *count == 0 {
                    ready.push_back(child);
                }
            }
        }
        if !complete(result.len(), modules.len()) {
            return Err("cyclic module graph".into());
        }
        Ok(result)
    }

    pub(in crate::frozen) fn closure<'a>(
        graph: &Graph,
        roots: impl IntoIterator<Item = &'a str>,
    ) -> Result<Vec<String>> {
        let mut pending = roots
            .into_iter()
            .map(|n| {
                graph
                    .get_key_value(n)
                    .map(|(k, _)| k.as_str())
                    .ok_or_else(|| format!("missing source for {n}"))
            })
            .collect::<std::result::Result<Vec<_>, _>>()?;
        let mut seen = BTreeSet::new();
        while let Some(n) = pending.pop() {
            if seen.insert(n) {
                pending.extend(
                    graph[n]
                        .iter()
                        .filter(|d| graph.contains_key(*d))
                        .map(String::as_str),
                );
            }
        }
        Ok(order(graph, seen)?.into_iter().map(str::to_owned).collect())
    }

    pub(in crate::frozen) fn select(graph: &Graph, request: &[String]) -> Result<Vec<String>> {
        let mut touched = BTreeSet::new();
        for n in order(graph, graph.keys().map(String::as_str).collect())? {
            // Names without source files can seed selection but must remain
            // external in the graph used by staging and host classification.
            let inherited = graph[n].iter().any(|d| {
                touched.contains(d.as_str())
                    || (!graph.contains_key(d)
                        && propagates(foundation(d), d == "OmegaBuild.Commands", false))
            });
            if propagates(foundation(n), n == "OmegaBuild.Commands", inherited) {
                touched.insert(n);
            }
        }
        let mut seen = BTreeSet::new();
        let mut selected = Vec::new();
        for n in request {
            let owner = root(n);
            match admission(
                !seen.insert(n),
                owner == "D5",
                graph.contains_key(n),
                touched.contains(n.as_str()),
                basis(n),
                owner == "OmegaBuild",
                owner == "OmegaChecks",
                n.starts_with("OmegaChecks.Portable."),
            ) {
                None => return Err(format!("duplicate request or missing D5 source: {n}").into()),
                Some(true) => selected.push(n.clone()),
                Some(false) => {}
            }
        }
        selected.sort_unstable();
        Ok(selected)
    }

    pub(in crate::frozen) fn hosts(graph: &Graph, ordered: &[String]) -> (Names, Names) {
        let (mut external, mut omega) = (BTreeSet::new(), BTreeSet::new());
        let (mut host, mut mixed) = (Names::new(), Names::new());
        for name in ordered {
            let deps = &graph[name];
            let has_omega = root(name) == "OmegaInit" || deps.iter().any(|d| omega.contains(d));
            let has_host = deps
                .iter()
                .any(|d| !graph.contains_key(d) || external.contains(d));
            if has_omega {
                omega.insert(name);
            }
            if has_host {
                external.insert(name);
            }
            let (ordinary, witness) = hosted(has_host, has_omega, foundation(name));
            if ordinary {
                host.insert(name.clone());
            }
            if witness {
                mixed.insert(name.clone());
            }
        }
        (host, mixed)
    }
}
