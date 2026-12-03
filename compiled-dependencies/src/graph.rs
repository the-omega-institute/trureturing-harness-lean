#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Breadth-first discovery records each reachable non-origin vertex once.
#[cfg_attr(verus_keep_ghost, verus_spec(visit => ensures visit == (!is_origin && !already_reached)))]
fn visit_neighbor(is_origin: bool, already_reached: bool) -> bool {
    !is_origin && !already_reached
}

#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::collections::{BTreeMap, BTreeSet, VecDeque};

#[cfg(not(verus_keep_ghost))]
pub type Adjacency = BTreeMap<String, Vec<String>>;

#[cfg(not(verus_keep_ghost))]
pub struct Relations {
    direct: Adjacency,
    parents: BTreeMap<String, BTreeMap<String, String>>,
    direct_reverse: Adjacency,
    transitive_reverse: Adjacency,
}

#[cfg(not(verus_keep_ghost))]
impl Relations {
    pub fn new(mut direct: Adjacency) -> Self {
        let mut direct_reverse: Adjacency = BTreeMap::new();
        let mut transitive_reverse: Adjacency = BTreeMap::new();
        let mut parents = BTreeMap::new();
        for outgoing in direct.values_mut() {
            outgoing.sort();
            outgoing.dedup();
        }
        for (root, neighbors) in &direct {
            for neighbor in neighbors {
                direct_reverse
                    .entry(neighbor.clone())
                    .or_default()
                    .push(root.clone());
            }
            let mut pred = BTreeMap::new();
            let mut queue = VecDeque::from([root.as_str()]);
            while let Some(node) = queue.pop_front() {
                for next in direct.get(node).into_iter().flatten() {
                    if visit_neighbor(next == root, pred.contains_key(next)) {
                        pred.insert(next.clone(), node.to_owned());
                        transitive_reverse
                            .entry(next.clone())
                            .or_default()
                            .push(root.clone());
                        queue.push_back(next);
                    }
                }
            }
            parents.insert(root.clone(), pred);
        }
        Self {
            direct,
            parents,
            direct_reverse,
            transitive_reverse,
        }
    }

    pub fn report(&self, name: &str) -> Value {
        json!({
            "forward": {
                "direct": self.direct[name],
                "transitive": self.parents[name].keys().collect::<Vec<_>>()
            },
            "reverse": {
                "direct": self.direct_reverse.get(name).map(Vec::as_slice).unwrap_or_default(),
                "transitive": self.transitive_reverse.get(name).map(Vec::as_slice).unwrap_or_default()
            }
        })
    }

    pub fn path<'a>(&'a self, root: &'a str, target: &'a str) -> Option<Vec<&'a str>> {
        let parents = &self.parents[root];
        let mut node = target;
        let mut path = vec![target];
        while node != root {
            node = parents.get(node)?;
            path.push(node);
        }
        path.reverse();
        Some(path)
    }

    pub fn boundary<'a>(&'a self, names: &BTreeSet<&str>) -> impl Iterator<Item = &'a str> {
        self.direct
            .values()
            .flatten()
            .map(String::as_str)
            .filter(|name| !names.contains(name))
    }
}
