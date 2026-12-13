//! Build compiler units and immutable checkpoint addresses before worker recovery.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(available => ensures
    available >= 1,
    workers > 1 && reserved ==> available == workers - 1,
    workers > 0 && !reserved ==> available == workers,
    workers <= 1 ==> available == 1
))]
fn slots(workers: usize, reserved: bool) -> usize {
    if workers <= 1 {
        1
    } else if reserved {
        workers - 1
    } else {
        workers
    }
}

#[cfg_attr(verus_keep_ghost,verus_spec(keep => ensures
    keep == (!same && !indirect)
))]
fn direct_edge(same: bool, indirect: bool) -> bool {
    !same && !indirect
}

#[cfg_attr(verus_keep_ghost,verus_spec(flush => ensures flush == (count >= 32)))]
fn full(count: usize) -> bool {
    count >= 32
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::*;
    use crate::staged_compiler::runtime::fingerprint;
    use base64::{Engine, engine::general_purpose::STANDARD};
    use flate2::{Compression, write::ZlibEncoder};
    use serde::Deserialize;
    use serde_json::{Value, json};
    use std::{
        collections::{BTreeMap, BTreeSet},
        error::Error,
        ffi::OsStr,
        fs,
        io::Write,
        process::ExitCode,
    };

    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    type Rows = BTreeMap<String, Value>;
    type Names = BTreeSet<String>;
    type Graph = BTreeMap<String, Names>;

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Selection {
        plan: Value,
        graph: Graph,
        cold: Names,
        seeds: Value,
        foundation: Names,
        basis: Names,
    }
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Request {
        selection: Selection,
        modules: Rows,
        workers: usize,
    }

    fn fronts(graph: &Graph) -> Result<Vec<Names>> {
        let mut counts = BTreeMap::new();
        let mut children: BTreeMap<_, Vec<_>> = BTreeMap::new();
        let mut ready = Names::new();
        for (n, deps) in graph {
            counts.insert(n, deps.len());
            if deps.is_empty() {
                ready.insert(n.clone());
            }
            for dep in deps {
                if !graph.contains_key(dep) {
                    return Err("unknown compiler dependency".into());
                }
                children.entry(dep).or_default().push(n);
            }
        }
        let mut levels = Vec::new();
        let mut visited = 0;
        while !ready.is_empty() {
            let level = std::mem::take(&mut ready);
            visited += level.len();
            for n in &level {
                if let Some(next) = children.get(n) {
                    for child in next {
                        let count = counts.get_mut(child).ok_or("missing child")?;
                        *count -= 1;
                        if *count == 0 {
                            ready.insert((*child).clone());
                        }
                    }
                }
            }
            levels.push(level);
        }
        if visited != graph.len() {
            return Err("cyclic compiler schedule".into());
        }
        Ok(levels)
    }

    fn groups(sel: &Selection, parents: &Graph, workers: usize) -> Result<Vec<Names>> {
        let foundation: Names = sel.foundation.intersection(&sel.cold).cloned().collect();
        let anchor = foundation.first();
        let owner = |n: &String| {
            if foundation.contains(n) {
                anchor.unwrap().clone()
            } else {
                n.clone()
            }
        };
        let mut edges = Graph::new();
        for n in &sel.cold {
            let key = owner(n);
            edges
                .entry(key.clone())
                .or_default()
                .extend(parents[n].iter().map(owner).filter(|d| d != &key));
        }
        let mut result = Vec::new();
        let mut narrow = Names::new();
        for mut ready in fronts(&edges)? {
            let reserved = anchor.is_some_and(|n| ready.remove(n));
            if reserved {
                if !narrow.is_empty() {
                    result.push(std::mem::take(&mut narrow));
                }
                result.push(foundation.clone());
            }
            if ready.len() == 1 {
                narrow.extend(ready);
                if full(narrow.len()) {
                    result.push(std::mem::take(&mut narrow));
                }
                continue;
            }
            if !narrow.is_empty() {
                result.push(std::mem::take(&mut narrow));
            }
            if ready.is_empty() {
                continue;
            }
            let count = ready
                .len()
                .min(slots(workers, reserved))
                .max(ready.len().div_ceil(32));
            let (size, extra) = (ready.len() / count, ready.len() % count);
            let mut it = ready.into_iter();
            for i in 0..count {
                result.push(it.by_ref().take(size + usize::from(i < extra)).collect());
            }
        }
        if !narrow.is_empty() {
            result.push(narrow);
        }
        Ok(result)
    }

    #[derive(Default)]
    struct Mask(Vec<u8>);
    impl Mask {
        fn add(&mut self, i: usize) {
            if self.0.len() <= i / 8 {
                self.0.resize(i / 8 + 1, 0);
            }
            self.0[i / 8] |= 1 << (i % 8);
        }
        fn contains(&self, i: usize) -> bool {
            self.0.get(i / 8).is_some_and(|v| v & (1 << (i % 8)) != 0)
        }
        fn merge(&mut self, other: &Self) {
            if self.0.len() < other.0.len() {
                self.0.resize(other.0.len(), 0);
            }
            for (a, b) in self.0.iter_mut().zip(&other.0) {
                *a |= b;
            }
        }
        fn encode(mut self) -> Result<String> {
            while self.0.last() == Some(&0) {
                self.0.pop();
            }
            let mut z = ZlibEncoder::new(Vec::new(), Compression::fast());
            z.write_all(&self.0)?;
            Ok(STANDARD.encode(z.finish()?))
        }
    }

    pub(crate) fn scheduled(selection: Value, modules: &Value, workers: usize) -> Result<Value> {
        schedule(Request {
            selection: serde_json::from_value(selection)?,
            modules: serde_json::from_value(modules.clone())?,
            workers,
        })
    }

    fn schedule(req: Request) -> Result<Value> {
        let Request {
            selection: sel,
            modules,
            workers,
        } = req;
        let targets = sel.plan["targets"]
            .as_object()
            .ok_or("missing compiler targets")?;
        let mathlib = sel.plan["mathlib"].as_str().ok_or("missing mathlib")?;
        let names: Vec<_> = sel.graph.keys().collect();
        if workers == 0
            || sel.plan["kind"] != "compiler"
            || !targets.keys().eq(sel.graph.keys())
            || names
                .iter()
                .any(|n| !modules.contains_key(*n) || !targets[*n]["key"].is_string())
            || !sel.basis.is_subset(&sel.foundation)
            || sel.cold.iter().any(|n| !sel.graph.contains_key(n))
        {
            return Err("invalid compiler schedule inputs".into());
        }
        let ordinal: BTreeMap<_, _> = names.iter().enumerate().map(|(i, n)| (*n, i)).collect();
        let mut closure = BTreeMap::<String, Mask>::new();
        let mut parents = Graph::new();
        let mut identities = BTreeMap::<String, String>::new();
        let mut foundation = Names::new();
        let mut scope = Mask::default();
        for n in fronts(&sel.graph)?.into_iter().flatten() {
            let mut mask = Mask::default();
            mask.add(ordinal[&n]);
            let mut cold = Names::new();
            for d in &sel.graph[&n] {
                mask.merge(&closure[d]);
                if sel.cold.contains(d) {
                    cold.insert(d.clone());
                } else {
                    cold.extend(parents[d].iter().cloned());
                }
            }
            let archive = if let Some(addr) = sel.seeds["owners"].get(&n) {
                let addr = addr.as_str().ok_or("invalid seed address")?;
                Some(
                    sel.seeds["rows"][addr]["sha256"]
                        .as_str()
                        .ok_or("missing seed archive digest")?,
                )
            } else {
                None
            };
            let inputs: Vec<_> = sel.graph[&n].iter().map(|d| (d, &identities[d])).collect();
            let identity = fingerprint(&json!([targets[&n]["key"], archive, inputs]))?;
            identities.insert(n.clone(), identity);
            if sel.basis.contains(&n) {
                scope.merge(&mask);
            }
            closure.insert(n.clone(), mask);
            parents.insert(n, cold);
        }
        for n in &names {
            if scope.contains(ordinal[n]) {
                foundation.insert((*n).clone());
            }
        }
        if foundation != sel.foundation {
            return Err("compiler foundation differs from closure".into());
        }
        let basis_context = fingerprint(&json!(
            foundation
                .iter()
                .map(|n| (n, &identities[n]))
                .collect::<Vec<_>>()
        ))?;
        let groups = groups(&sel, &parents, workers)?;
        let mut units = Rows::new();
        let mut catalog = Rows::new();
        let mut keys = Vec::<String>::new();
        let mut owners = BTreeMap::<&String, usize>::new();
        let mut ancestors = Vec::<Mask>::new();
        let mut successors = vec![Names::new(); groups.len()];
        for (i, members) in groups.iter().enumerate() {
            let include_basis = !sel.basis.is_disjoint(members);
            let inputs: BTreeMap<_, _> = members.iter().map(|n| (n, &targets[n]["key"])).collect();
            let context = fingerprint(&json!([
                members
                    .iter()
                    .map(|n| (n, &identities[n]))
                    .collect::<Vec<_>>(),
                include_basis.then_some(&basis_context)
            ]))?;
            let key = fingerprint(&json!([
                "lean-compiler-unit-v3",
                mathlib,
                inputs.iter().collect::<Vec<_>>(),
                context
            ]))?;
            let asset = format!("compiler-unit-{key}.tar.gz");
            let mut restore = Mask::default();
            if include_basis {
                restore.merge(&scope);
            }
            let mut roots = members.clone();
            let extra = members.iter().any(|n| {
                modules[n]["extra_builds"]
                    .as_array()
                    .is_some_and(|a| !a.is_empty())
            });
            for n in members {
                owners.insert(n, i);
                restore.merge(&closure[n]);
                if !extra {
                    for d in &sel.graph[n] {
                        roots.remove(d);
                    }
                }
            }
            let mut candidates = BTreeSet::new();
            for n in members {
                let j = ordinal[n];
                restore.0[j / 8] &= !(1 << (j % 8));
                for d in &parents[n] {
                    candidates.insert(
                        *owners
                            .get(d)
                            .ok_or("compiler prerequisite scheduled too late")?,
                    );
                }
            }
            let mut indirect = Mask::default();
            for &d in &candidates {
                if d != i {
                    indirect.merge(&ancestors[d]);
                }
            }
            let mut deps = Names::new();
            for &d in &candidates {
                if direct_edge(d == i, indirect.contains(d)) {
                    deps.insert(keys[d].clone());
                    successors[d].insert(key.clone());
                }
            }
            for d in candidates {
                if d != i {
                    indirect.add(d);
                }
            }
            ancestors.push(indirect);
            units.insert(key.clone(),json!({"key":asset,"asset":asset,"fingerprint":key,"members":members,
                "artifact_kind":"compiler","context":context,"restore":restore.encode()?,"deps":deps,"roots":roots}));
            catalog.insert(
                key.clone(),
                json!({"inputs":inputs,"context":context,"deps":deps}),
            );
            keys.push(key);
        }
        for (key, next) in keys.into_iter().zip(successors).rev() {
            let rank = 1 + next
                .iter()
                .filter_map(|k| units[k]["rank"].as_u64())
                .max()
                .unwrap_or(0);
            let unit = units.get_mut(&key).ok_or("missing compiler unit")?;
            unit["rank"] = json!(rank);
            unit["next"] = json!(next);
        }
        let checkpoint = (!catalog.is_empty())
            .then(|| json!({"format":"compiler-checkpoints-v3","mathlib":mathlib,"units":catalog}));
        Ok(
            json!({"coherent":true,"names":names,"units":units,"seeds":sel.seeds,"catalog":checkpoint}),
        )
    }
    pub fn run(path: &OsStr) -> ExitCode {
        let request = || -> Result<Value> { schedule(serde_json::from_slice(&fs::read(path)?)?) };
        match request() {
            Ok(v) => {
                println!("{v}");
                ExitCode::SUCCESS
            }
            Err(e) => {
                eprintln!("compiler schedule: {e}");
                ExitCode::FAILURE
            }
        }
    }
}
