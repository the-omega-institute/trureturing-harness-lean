#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result <==> (member && !visited && !covered),
))]
pub fn request_report(member: bool, visited: bool, covered: bool) -> bool {
    member && !visited && !covered
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result <==> (requested && includes_self),
))]
pub fn report_hit(requested: bool, includes_self: bool) -> bool {
    requested && includes_self
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::*;

#[cfg(not(verus_keep_ghost))]
mod native {
    use serde_json::json;
    use std::collections::{BTreeMap, BTreeSet};
    use std::error::Error;
    use std::io::{self, BufRead, Write};

    type Names = BTreeSet<String>;
    type Graph = BTreeMap<String, Names>;

    // The runtime owns the traversal. Only the existing transport can authenticate
    // a hit and expand it to the set of modules covered by that protected report.
    pub fn run() -> Result<(), Box<dyn Error>> {
        let mut input = io::stdin().lock().lines();
        let mut output = io::stdout().lock();
        let (roots, members, parents): (Names, Names, Graph) =
            serde_json::from_str(&input.next().ok_or("missing report graph")??)?;
        let (visited, covered) = traverse(&roots, &members, &parents, |pending| {
            writeln!(output, "{}", json!({"request":pending}))?;
            output.flush()?;
            Ok(serde_json::from_str(
                &input.next().ok_or("missing report lookup reply")??,
            )?)
        })?;
        writeln!(output, "{}", json!({"visited":visited,"covered":covered}))?;
        Ok(())
    }

    pub(crate) fn traverse(
        roots: &Names,
        members: &Names,
        parents: &Graph,
        mut fetch: impl FnMut(&Names) -> Result<Graph, Box<dyn Error>>,
    ) -> Result<(Names, Names), Box<dyn Error>> {
        let mut pending: Names = roots.intersection(members).cloned().collect();
        let mut visited = Names::new();
        let mut covered = Names::new();
        while !pending.is_empty() {
            let hits = fetch(&pending)?;
            for (name, rows) in &hits {
                if !super::report_hit(pending.contains(name), rows.contains(name)) {
                    return Err("unexpected or incomplete report cache hit".into());
                }
                covered.extend(rows.iter().cloned());
            }
            let wave = std::mem::take(&mut pending);
            visited.extend(wave.iter().cloned());
            for name in wave.iter().filter(|name| !hits.contains_key(*name)) {
                for child in parents.get(name).into_iter().flatten() {
                    if super::request_report(
                        members.contains(child),
                        visited.contains(child),
                        covered.contains(child),
                    ) {
                        pending.insert(child.clone());
                    }
                }
            }
            if pending.is_empty() {
                // Explicit utility inputs can be disconnected from the import DAG.
                // A cycle has no top member, so start at its first remaining name.
                let extra: Names = members
                    .difference(&visited)
                    .filter(|name| !covered.contains(*name))
                    .cloned()
                    .collect();
                pending = extra.clone();
                for name in &extra {
                    for child in parents.get(name).into_iter().flatten() {
                        pending.remove(child);
                    }
                }
                if pending.is_empty() {
                    pending.extend(extra.into_iter().take(1));
                }
            }
        }
        Ok((visited, covered))
    }
}
