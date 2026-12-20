//! Historical Actions cache grouping for protected cold-release checkpoints.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (same_package && same_users && left > 0 && right > 0 && left + right <= 4)
))]
fn joinable(same_package: bool, same_users: bool, left: usize, right: usize) -> bool {
    same_package && same_users && left > 0 && right > 0 && left < 4 && right <= 4 - left
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (overlap > 0 && overlap <= union && union <= 2 * overlap)
))]
fn neighbors(overlap: usize, union: usize) -> bool {
    overlap > 0 && overlap <= union && union - overlap <= overlap
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::staged_compiler::runtime::fingerprint;
    use serde::Deserialize;
    use serde_json::{Value, json};
    use std::{
        collections::{BTreeMap, BTreeSet},
        path::Path,
        process::Command,
    };
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    type Modules = BTreeMap<String, Value>;
    type Graph = BTreeMap<String, BTreeSet<String>>;
    type Shard = Vec<String>;
    type Group = Vec<Shard>;

    fn find(parent: &mut [usize], mut node: usize) -> usize {
        while parent[node] != node {
            parent[node] = parent[parent[node]];
            node = parent[node];
        }
        node
    }

    fn logical(
        names: &[&str],
        modules: &Modules,
        deps: &[Vec<usize>],
        users: &[Vec<usize>],
    ) -> Result<Vec<Shard>> {
        // A bit per terminal identifies the exact set of terminal users of a module.
        let mut pending: Vec<_> = users.iter().map(Vec::len).collect();
        let mut ready: Vec<_> = (0..names.len()).filter(|&i| pending[i] == 0).collect();
        let mut signatures = vec![vec![0u64; ready.len().div_ceil(64)]; names.len()];
        for (bit, &i) in ready.iter().enumerate() {
            signatures[i][bit / 64] |= 1u64 << (bit % 64);
        }
        let mut visited = 0;
        let mut edges = Vec::new();
        while let Some(i) = ready.pop() {
            visited += 1;
            for &dep in &deps[i] {
                for word in 0..signatures[i].len() {
                    let bits = signatures[i][word];
                    signatures[dep][word] |= bits;
                }
                pending[dep] -= 1;
                if pending[dep] == 0 {
                    ready.push(dep);
                }
                edges.push((users[dep].len(), deps[i].len(), i, dep));
            }
        }
        if visited != names.len() {
            return Err("cyclic checkpoint module graph".into());
        }
        edges.sort_unstable();
        let mut parent: Vec<_> = (0..names.len()).collect();
        let mut sizes = vec![1; names.len()];
        for (_, _, i, dep) in edges {
            let a = find(&mut parent, i);
            let b = find(&mut parent, dep);
            if a != b
                && joinable(
                    modules[names[i]]["package"] == modules[names[dep]]["package"],
                    signatures[i] == signatures[dep],
                    sizes[a],
                    sizes[b],
                )
            {
                parent[b] = a;
                sizes[a] += sizes[b];
            }
        }
        let mut by_owner: BTreeMap<usize, Shard> = BTreeMap::new();
        for (i, name) in names.iter().enumerate() {
            by_owner
                .entry(find(&mut parent, i))
                .or_default()
                .push((*name).to_owned());
        }
        let mut shards: Vec<_> = by_owner.into_values().collect();
        shards.sort();
        Ok(shards)
    }

    fn is_pr(subject: &str) -> bool {
        let number =
            |s: &str| !s.is_empty() && !s.starts_with('0') && s.bytes().all(|b| b.is_ascii_digit());
        subject
            .strip_prefix("Merge pull request #")
            .and_then(|s| s.split_once(" from "))
            .is_some_and(|(s, _)| number(s))
            || subject
                .strip_suffix(')')
                .and_then(|s| s.rsplit_once("(#"))
                .is_some_and(|(_, s)| number(s))
    }

    fn history(
        anchor: &str,
        modules: &Modules,
        ids: &BTreeMap<&str, usize>,
        deps: &[Vec<usize>],
        users: &[Vec<usize>],
        shards: &[Shard],
    ) -> Result<Vec<BTreeSet<usize>>> {
        let mut marks = vec![BTreeSet::new(); shards.len()];
        let mut owners = vec![0; ids.len()];
        for (i, shard) in shards.iter().enumerate() {
            for name in shard {
                owners[ids[name.as_str()]] = i;
            }
        }
        let sources: BTreeMap<_, _> = modules
            .iter()
            .map(|(name, row)| (row["source"].as_str().unwrap(), ids[name.as_str()]))
            .collect();
        let output = Command::new("git")
            .args([
                "log",
                "--first-parent",
                "--diff-merges=first-parent",
                "--no-renames",
                "--format=%x1e%s%x00",
                "--name-only",
                "-z",
                "-n2000",
                anchor,
                "--",
            ])
            .output()?;
        if !output.status.success() {
            return Err("cannot read checkpoint anchor history".into());
        }
        for (ordinal, record) in std::str::from_utf8(&output.stdout)?
            .split('\x1e')
            .skip(1)
            .enumerate()
        {
            let Some((subject, diff)) = record.split_once('\0') else {
                continue;
            };
            if !is_pr(subject) {
                continue;
            }
            let mut changed = Vec::new();
            for path in diff.split('\0').map(|p| p.trim_start_matches('\n')) {
                if matches!(
                    Path::new(path).file_name().and_then(|s| s.to_str()),
                    Some(
                        "lakefile.toml" | "lakefile.lean" | "lake-manifest.json" | "lean-toolchain"
                    )
                ) {
                    changed.clear();
                    break;
                }
                if let Some(&i) = sources.get(path) {
                    changed.push(i);
                }
            }
            if changed.is_empty() {
                continue;
            }
            for (direction, edges) in [deps, users].into_iter().enumerate() {
                let mut pending = changed.clone();
                let mut seen = vec![false; ids.len()];
                while let Some(i) = pending.pop() {
                    if std::mem::replace(&mut seen[i], true) {
                        continue;
                    }
                    marks[owners[i]].insert(ordinal * 2 + direction);
                    pending.extend_from_slice(&edges[i]);
                }
            }
        }
        Ok(marks)
    }

    fn groups(modules: &Modules, shards: &[Shard], marks: &[BTreeSet<usize>]) -> Vec<Group> {
        let mut packages: BTreeMap<_, Vec<_>> = BTreeMap::new();
        for (i, shard) in shards.iter().enumerate() {
            packages
                .entry(modules[&shard[0]]["package"].as_str().unwrap())
                .or_default()
                .push(i);
        }
        let mut out = Vec::new();
        for mut package in packages.into_values() {
            let mut marked = BTreeMap::<usize, BTreeSet<usize>>::new();
            for &i in &package {
                for &mark in &marks[i] {
                    marked.entry(mark).or_default().insert(i);
                }
            }
            let mut left: BTreeSet<_> = package.iter().copied().collect();
            let unseen: Vec<_> = package
                .iter()
                .copied()
                .filter(|&i| marks[i].is_empty())
                .collect();
            package.sort_by_key(|&i| (std::cmp::Reverse(marks[i].len()), i));
            for i in package {
                if marks[i].is_empty() || !left.remove(&i) {
                    continue;
                }
                let mut hits = BTreeMap::<usize, usize>::new();
                for mark in &marks[i] {
                    for &other in marked[mark].intersection(&left) {
                        *hits.entry(other).or_default() += 1;
                    }
                }
                let mut pairs: Vec<_> = hits
                    .into_iter()
                    .filter_map(|(j, count)| {
                        let union = marks[i].len() + marks[j].len() - count;
                        neighbors(count, union).then_some((j, count, union))
                    })
                    .collect();
                pairs.sort_by(|&(i, a, b), &(j, c, d)| (c * b).cmp(&(a * d)).then(i.cmp(&j)));
                let mut group = vec![shards[i].clone()];
                for (j, _, _) in pairs.into_iter().take(7) {
                    left.remove(&j);
                    group.push(shards[j].clone());
                }
                group.sort();
                out.push(group);
            }
            out.extend(
                unseen
                    .chunks(8)
                    .map(|chunk| chunk.iter().map(|&i| shards[i].clone()).collect()),
            );
        }
        out.sort();
        out
    }

    pub(crate) fn layout(
        anchor: &str,
        modules: &Modules,
        graph: &Graph,
        prior: &Value,
    ) -> Result<Vec<(String, Group)>> {
        let groups = if !prior.is_null() {
            let mut owned = BTreeSet::new();
            let mut kept = Vec::new();
            // make_layout sorts groups before assigning their digest keys.
            // Recover that order from a key-sorted Value before dropping modules.
            let mut previous = prior["layout"]
                .as_object()
                .ok_or("missing checkpoint layout")?
                .values()
                .map(Group::deserialize)
                .collect::<std::result::Result<Vec<_>, _>>()?;
            previous.sort_unstable();
            for mut group in previous {
                for shard in &mut group {
                    shard.retain(|n| modules.contains_key(n));
                    owned.extend(shard.iter().cloned());
                }
                group.retain(|s| !s.is_empty());
                if !group.is_empty() {
                    kept.push(group);
                }
            }
            kept.extend(
                modules
                    .keys()
                    .filter(|n| !owned.contains(*n))
                    .map(|name| vec![vec![name.clone()]]),
            );
            kept
        } else {
            let names: Vec<_> = modules.keys().map(String::as_str).collect();
            let ids: BTreeMap<_, _> = names.iter().enumerate().map(|(i, &n)| (n, i)).collect();
            let deps: Vec<Vec<_>> = names
                .iter()
                .map(|&name| graph[name].iter().map(|s| ids[s.as_str()]).collect())
                .collect();
            let mut users = vec![Vec::new(); names.len()];
            for (i, deps) in deps.iter().enumerate() {
                for &dep in deps {
                    users[dep].push(i);
                }
            }
            let shards = logical(&names, modules, &deps, &users)?;
            let marks = history(anchor, modules, &ids, &deps, &users, &shards)?;
            groups(modules, &shards, &marks)
        };
        groups
            .into_iter()
            .map(|group| Ok((fingerprint(&json!(group))?, group)))
            .collect()
    }

    #[test]
    fn resume_keeps_original_group_order_before_filtering_and_appends_new_names() -> Result<()> {
        let modules = ["A", "C", "Y"]
            .into_iter()
            .map(|s| (s.to_string(), json!({})))
            .collect();
        let first = json!([["B", "Y"]]);
        let second = json!([["C"]]);
        let (left, right) = (fingerprint(&first)?, fingerprint(&second)?);
        assert!(left > right);
        let prior = json!({"layout":{(left):first,(right):second}});
        let got = layout("", &modules, &Graph::new(), &prior)?;
        assert_eq!(
            json!(got.into_iter().map(|(_, group)| group).collect::<Vec<_>>()),
            json!([[["Y"]], [["C"]], [["A"]]])
        );
        Ok(())
    }

    #[test]
    fn pr_history_and_resume_keep_the_previous_groups() {
        assert!(is_pr("merge (#17)"));
        assert!(is_pr("Merge pull request #4 from a/b"));
        assert!(!is_pr("merge (#0)"));
        assert!(!is_pr("merge (#1) follow-up"));
        let modules = Modules::from([("A".into(), json!({})), ("C".into(), json!({}))]);
        let prior = json!({"layout":{"id":[["A","B"],["D"]]}});
        let got = layout("", &modules, &Graph::new(), &prior).unwrap();
        assert_eq!(
            json!(got.into_iter().map(|(_, group)| group).collect::<Vec<_>>()),
            json!([[["A"]], [["C"]]])
        );
    }
}
