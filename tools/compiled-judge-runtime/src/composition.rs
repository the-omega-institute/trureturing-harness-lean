#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result <==> (raw && ready == parents),
))]
pub fn compose_report(raw: bool, ready: usize, parents: usize) -> bool {
    raw && ready == parents
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::*;

#[cfg(not(verus_keep_ghost))]
mod native {
    use crate::inputs;
    use serde_json::json;
    use std::collections::{BTreeMap, BTreeSet};
    use std::error::Error;
    use std::io::{self, BufRead, Write};

    type Names = BTreeSet<String>;
    type Graph = BTreeMap<String, Names>;

    pub fn run() -> Result<(), Box<dyn Error>> {
        let mut input = io::stdin().lock().lines();
        let mut output = io::stdout().lock();
        let (roots, graph, raw, pull, recover): (Names, Graph, Names, bool, bool) =
            serde_json::from_str(&input.next().ok_or("missing composition graph")??)?;
        let ready = compose(&roots, &graph, raw, pull, recover, |op, names| {
            if names.is_empty() {
                return Ok(Names::new());
            }
            writeln!(output, "{}", json!({(op): names}))?;
            output.flush()?;
            let reply: Names =
                serde_json::from_str(&input.next().ok_or("missing composition reply")??)?;
            if !reply.is_subset(names) {
                return Err("unrequested report in composition reply".into());
            }
            Ok(reply)
        })?;
        writeln!(output, "{}", json!({"ready":ready}))?;
        Ok(())
    }

    pub(crate) fn compose(
        roots: &Names,
        graph: &Graph,
        mut raw: Names,
        pull: bool,
        recover: bool,
        mut ask: impl FnMut(&str, &Names) -> Result<Names, Box<dyn Error>>,
    ) -> Result<Names, Box<dyn Error>> {
        // Only descend through misses. A restored archive can supply raw rows
        // without a usable fact, so recheck the protected key independently.
        let mut pending = roots.clone();
        let mut ready = Names::new();
        let mut needed = Graph::new();
        while !pending.is_empty() {
            ready.extend(ask("available", &pending)?);
            if pull {
                let parents = pending
                    .difference(&ready)
                    .filter(|name| !roots.contains(*name))
                    .cloned()
                    .collect();
                raw.extend(ask("parents", &parents)?);
                ready.extend(ask("available", &parents)?);
            }
            let mut next = Names::new();
            for name in pending.difference(&ready) {
                if let Some(deps) = graph.get(name) {
                    next.extend(deps.iter().cloned());
                    needed.insert(name.clone(), deps.clone());
                }
            }
            next.retain(|name| !needed.contains_key(name) && !ready.contains(name));
            pending = next;
        }

        let ordered = inputs::order(&needed);
        if ordered.len() != needed.len() {
            return Err("cycle in report composition".into());
        }
        if recover {
            let missing = needed
                .keys()
                .filter(|n| !raw.contains(*n))
                .cloned()
                .collect();
            raw.extend(ask("raw", &missing)?);
        }

        // Keep independent work in a single round trip per dependency level.
        let mut depths = BTreeMap::new();
        let mut waves = BTreeMap::<usize, Names>::new();
        for name in ordered {
            let depth = needed[name]
                .iter()
                .filter_map(|dep| depths.get(dep.as_str()))
                .max()
                .map_or(0, |n| n + 1);
            depths.insert(name, depth);
            waves.entry(depth).or_default().insert(name.to_owned());
        }
        for mut wave in waves.into_values() {
            wave.retain(|name| {
                let deps = &needed[name];
                super::compose_report(
                    raw.contains(name),
                    deps.intersection(&ready).count(),
                    deps.len(),
                )
            });
            ready.extend(ask("compose", &wave)?);
        }
        Ok(ready)
    }
}
