//! Pure shard planning shared by report and compiler publication.
use std::collections::BTreeMap;
#[cfg(verus_keep_ghost)]
use vstd::{laws_cmp::obeys_cmp, prelude::*};

#[cfg_attr(verus_keep_ghost, verus_spec(split => ensures
    split == (count > 1 && size > capacity)
))]
pub(crate) fn split_required(count: usize, size: u64, capacity: u64) -> bool {
    count > 1 && size > capacity
}

#[cfg_attr(verus_keep_ghost, verus_spec(limit => ensures
    limit <= capacity,
    total > 0 ==> limit < total,
    total > capacity ==> limit == capacity,
    total > 0 && total <= capacity ==> limit == total - 1
))]
fn measured_limit(capacity: u64, total: u64) -> u64 {
    if total == 0 {
        0
    } else if total <= capacity {
        total - 1
    } else {
        capacity
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (child > 0 && child < parent)
))]
fn smaller_group(child: usize, parent: usize) -> bool {
    child > 0 && child < parent
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == (length <= 512 && !duplicate && !empty)
))]
fn valid_group(length: usize, duplicate: bool, empty: bool) -> bool {
    length <= 512 && !duplicate && !empty
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (compiler && version && source@ == checkout@ && mathlib@ == revision@)
))]
fn same_compiler(
    compiler: bool,
    version: bool,
    source: &[u8],
    checkout: &[u8],
    mathlib: &[u8],
    revision: &[u8],
) -> bool {
    use crate::publication_policy::equal_bytes;
    compiler && version && equal_bytes(source, checkout) && equal_bytes(mathlib, revision)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (input@.len() > 0 && input@ == published@ && group@ == owner@)
))]
fn report_member(input: &[u8], published: &[u8], group: &[u8], owner: &[u8]) -> bool {
    use crate::publication_policy::equal_bytes;
    !input.is_empty() && equal_bytes(input, published) && equal_bytes(group, owner)
}

// Only Report targets participate. An earlier shard and an earlier position
// in this shard are both conflicts, even if the declared owner is correct.
#[cfg(verus_keep_ghost)]
verus! {
    spec fn unique_owners<K>(prior: Set<&K>, selected: Set<K>, members: Seq<K>, end: int) -> bool {
        forall|i: int| 0 <= i < end && selected.contains(#[trigger] members[i]) ==>
            !prior.contains(&members[i]) && !members.take(i).contains(members[i])
    }

    spec fn recorded<K>(
        prior: Map<&K, &K>, owners: Map<&K, &K>, selected: Set<K>, members: Seq<K>, shard: &K,
    ) -> bool {
        forall|k: &K| {
            let added = selected.contains(*k) && members.contains(*k);
            (owners.dom().contains(k) == (#[trigger] prior.dom().contains(k) || added))
            && (prior.dom().contains(k) ==> owners[k] == prior[k])
            && (added ==> owners[k] == shard)
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok =>
    requires obeys_cmp::<K>(), obeys_cmp::<&K>(),
    ensures
        ok == unique_owners(old(owners)@.dom(), targets@.dom(), members@, members@.len() as int),
        ok ==> recorded(old(owners)@, owners@, targets@.dom(), members@, shard),
))]
fn record_owners<'a, K: Ord, T>(
    owners: &mut BTreeMap<&'a K, &'a K>,
    targets: &BTreeMap<K, T>,
    members: &'a [K],
    shard: &'a K,
) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            obeys_cmp::<K>(), obeys_cmp::<&K>(), i <= members.len(),
            unique_owners(old(owners)@.dom(), targets@.dom(), members@, i as int),
            recorded(old(owners)@, owners@, targets@.dom(), members@.take(i as int), shard),
        decreases members.len() - i,
    ))]
    while i < members.len() {
        let member = &members[i];
        #[cfg(verus_keep_ghost)]
        proof! {
            members@.lemma_take_succ_push(i as int);
            let prefix = members@.take(i as int);
            assert forall|k: K| #[trigger] members@.take(i + 1).contains(k)
                == (prefix.contains(k) || k == *member) by {
                if k == *member {
                    assert(members@.take(i + 1)[i as int] == k);
                }
            }
            assert(owners@.dom().contains(member) == (old(owners)@.dom().contains(member)
                || (targets@.dom().contains(*member) && members@.take(i as int).contains(*member))));
        }
        if targets.contains_key(member) && owners.insert(member, shard).is_some() {
            return false;
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(members@.take(i as int) =~= members@); }
    true
}

#[path = "../../tools/compiled-judge-runtime/src/lane_distribution.rs"]
mod lane_distribution;

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    pub(crate) use super::lane_distribution::distribute;
    use super::*;
    use crate::staged_compiler::runtime::fingerprint;
    use serde::Deserialize;
    use serde_json::{Value, json};
    use std::{cmp::Reverse, collections::BTreeSet, error::Error};

    type Result<T> = std::result::Result<T, Box<dyn Error>>;
    type Groups = BTreeMap<String, Vec<String>>;
    type Sizes = BTreeMap<String, u64>;

    #[derive(Deserialize)]
    struct Previous {
        members: Vec<String>,
        bytes: u64,
        #[serde(default)]
        module_sizes: Sizes,
    }

    #[derive(Deserialize)]
    struct Target {
        key: String,
        compiler_input: Option<String>,
    }

    #[derive(Deserialize)]
    struct CompilerTarget {
        shard: String,
        key: String,
        compiler_input: Option<String>,
    }

    #[derive(Deserialize)]
    struct CompilerShard {
        key: String,
        members: Vec<String>,
    }

    #[derive(Deserialize)]
    struct CompilerIndex {
        schema: String,
        kind: Option<String>,
        version: String,
        source: String,
        mathlib: String,
        targets: BTreeMap<String, CompilerTarget>,
        shards: BTreeMap<String, CompilerShard>,
    }

    #[derive(Deserialize)]
    struct ReportRequest {
        source: String,
        compiler_index: CompilerIndex,
        #[serde(flatten)]
        request: Request,
    }

    #[derive(Deserialize)]
    struct Measured {
        bytes: u64,
    }

    #[derive(Deserialize)]
    struct Legacy {
        targets: BTreeMap<String, Measured>,
    }

    #[derive(Deserialize)]
    struct Request {
        kind: String,
        capacity: u64,
        workers: usize,
        mathlib: String,
        mathlib_version: String,
        targets: BTreeMap<String, Target>,
        #[serde(default)]
        previous: BTreeMap<String, Previous>,
        legacy: Option<Legacy>,
        groups: Option<Groups>,
        #[serde(default)]
        confirmed: BTreeSet<String>,
    }

    pub(crate) use crate::publication_bytes::valid_name;

    fn estimates(req: &Request) -> Result<Sizes> {
        let mut sizes = Sizes::new();
        for name in req.targets.keys() {
            if !valid_name(name) {
                return Err("invalid module name".into());
            }
            let measurement = req.legacy.as_ref().and_then(|l| l.targets.get(name));
            sizes.insert(name.clone(), measurement.map_or(712650, |row| row.bytes));
        }
        let mut seen = BTreeSet::new();
        for row in req.previous.values() {
            let average = row
                .bytes
                .checked_div(row.members.len() as u64)
                .ok_or("empty prior shard")?
                .max(1);
            for member in &row.members {
                if let Some(value) = sizes.get_mut(member) {
                    if !seen.insert(member) {
                        return Err("overlapping prior shards".into());
                    }
                    *value = row.module_sizes.get(member).copied().unwrap_or(average);
                }
            }
        }
        Ok(sizes)
    }

    fn weight(sizes: &Sizes, names: &[String]) -> Result<u64> {
        let mut total = 0u64;
        for name in names {
            total = total
                .checked_add(*sizes.get(name).ok_or("unknown module")?)
                .ok_or("shard size overflow")?;
        }
        Ok(total)
    }

    fn partition(sizes: &Sizes, capacity: u64, previous: impl Fn(&str) -> bool) -> Result<Groups> {
        let mut initial = Groups::new();
        for name in sizes.keys() {
            let mut prefix = name.as_str();
            while !previous(prefix) {
                let Some((parent, _)) = prefix.rsplit_once('.') else {
                    break;
                };
                prefix = parent;
            }
            initial
                .entry(prefix.to_owned())
                .or_default()
                .push(name.clone());
        }
        // Separate the heaviest children until the remainder fits its old prefix.
        let mut pending: Vec<_> = initial.into_iter().collect();
        let mut groups = Groups::new();
        while let Some((prefix, names)) = pending.pop() {
            let mut bytes = weight(sizes, &names)?;
            let (key, mut retained) = if split_required(names.len(), bytes, capacity) {
                let mut branches = Groups::new();
                let mut keep = Vec::new();
                for name in names {
                    if name == prefix {
                        keep.push(name);
                        continue;
                    }
                    let rest = &name[prefix.len() + 1..];
                    let child = rest.split_once('.').map_or(rest, |(part, _)| part);
                    branches
                        .entry(format!("{prefix}.{child}"))
                        .or_default()
                        .push(name);
                }
                let mut ranked = Vec::new();
                for (child, branch) in branches {
                    ranked.push((Reverse(weight(sizes, &branch)?), child, branch));
                }
                ranked.sort_unstable();
                for (Reverse(size), child, branch) in ranked {
                    if bytes > capacity {
                        pending.push((child, branch));
                        bytes -= size;
                    } else {
                        keep.extend(branch);
                    }
                }
                (prefix, keep)
            } else if bytes > capacity {
                (names[0].clone(), names)
            } else {
                (prefix, names)
            };
            if !retained.is_empty() {
                retained.sort_unstable();
                if groups.insert(key, retained).is_some() {
                    return Err("colliding namespace groups".into());
                }
            }
        }
        Ok(groups)
    }

    pub(crate) fn measured_children(
        parent: &str,
        mut sizes: Sizes,
        capacity: u64,
    ) -> Result<Groups> {
        let mut total = 0u64;
        for bytes in sizes.values_mut() {
            *bytes = (*bytes).max(1);
            total = total.checked_add(*bytes).ok_or("measured size overflow")?;
        }
        // The archive header can be the sole reason a shard exceeds capacity.
        let groups = partition(&sizes, measured_limit(capacity, total), |prefix| {
            prefix == parent
        })?;
        let count = sizes.len();
        for members in groups.values() {
            if !smaller_group(members.len(), count)
                || members.iter().any(|name| sizes.remove(name).is_none())
            {
                return Err("invalid measured compiler partition".into());
            }
        }
        if !sizes.is_empty() || groups.is_empty() {
            return Err("incomplete measured compiler partition".into());
        }
        Ok(groups)
    }

    #[test]
    fn measured_header_forces_progress() {
        let sizes = Sizes::from([("A".into(), 0), ("A.B".into(), 0), ("A.C".into(), 2)]);
        let children = measured_children("A", sizes, 1024).unwrap();
        assert_eq!(children["A"], ["A", "A.B"]);
        assert_eq!(children["A.C"], ["A.C"]);
        let overflow = Sizes::from([("A".into(), u64::MAX), ("A.B".into(), 0)]);
        assert!(measured_children("A", overflow, u64::MAX).is_err());
    }

    fn plan(mut req: Request, compiler: Option<&CompilerIndex>) -> Result<Value> {
        match (req.kind.as_str(), compiler) {
            ("compiler", None) | ("report", Some(_)) => (),
            _ => return Err("invalid publication kind".into()),
        }
        if req.capacity == 0 || req.workers == 0 {
            return Err("invalid planning limits".into());
        }
        let sizes = estimates(&req)?;
        let groups = match req.groups.take() {
            Some(g) => g,
            None if compiler.is_some() => return Err("missing compiler groups".into()),
            None => partition(&sizes, req.capacity, |prefix| {
                req.previous.contains_key(prefix)
            })?,
        };
        if !req.confirmed.iter().all(|g| groups.contains_key(g)) {
            return Err("unknown confirmed group".into());
        }
        let mut covered = BTreeSet::new();
        let mut shards = BTreeMap::new();
        let mut missing = Vec::new();
        for (name, mut members) in groups {
            members.sort_unstable();
            let key = if let Some(index) = compiler {
                format!(
                    "{}-report",
                    index
                        .shards
                        .get(&name)
                        .map(|shard| shard.key.as_str())
                        .filter(|key| !key.is_empty())
                        .ok_or("missing compiler shard key")?
                )
            } else {
                format!("{}-{name}.tar.gz", req.mathlib_version)
            };
            let duplicate = members.iter().any(|m| !covered.insert(m.clone()));
            if !valid_name(&name)
                || !valid_group(key.chars().count(), duplicate, members.is_empty())
            {
                return Err("invalid shard group".into());
            }
            let size = weight(&sizes, &members)?;
            let inputs: Vec<_> = members
                .iter()
                .map(|m| json!([m, req.targets[m].key]))
                .collect();
            let digest = fingerprint(&json!([
                ["lean-module-shards-v1", req.kind],
                req.mathlib,
                inputs
            ]))?;
            if compiler.is_some() && !req.confirmed.contains(&name) {
                missing.push((Reverse(size), name.clone()));
            }
            shards.insert(name,json!({"key":key,"asset":key,"members":members,"fingerprint":digest,"artifact_kind":req.kind}));
        }
        if covered.len() != sizes.len() {
            return Err("incomplete shard layout".into());
        }
        if compiler.is_some() {
            let lanes = distribute(missing, req.workers)?;
            Ok(json!({"shards":shards,"lanes":lanes}))
        } else {
            // The compiler writer schedules after import selection and measured splits.
            Ok(json!({"shards":shards,"sizes":sizes}))
        }
    }

    pub(crate) fn compiler_groups(request: Value) -> Result<Value> {
        plan(serde_json::from_value(request)?, None)
    }

    pub(crate) fn cold_groups(owner: &str, members: &[Value], capacity: u64) -> Result<Value> {
        let mut sizes = Sizes::new();
        for member in members {
            let name = member.as_str().ok_or("invalid cold member")?;
            if sizes.insert(name.to_string(), 1).is_some() {
                return Err("duplicate cold member".into());
            }
        }
        Ok(json!(partition(&sizes, capacity, |prefix| prefix == owner)?))
    }

    pub(crate) fn bind_report(request: Value) -> Result<Value> {
        report_plan(serde_json::from_value(request)?)
    }

    fn report_plan(input: ReportRequest) -> Result<Value> {
        use crate::publication_policy::addressed_tag;
        let ReportRequest {
            source,
            compiler_index: index,
            request: mut req,
        } = input;
        if req.kind != "report"
            || index.schema != "lean-module-shards-v1"
            || !same_compiler(
                index.kind.as_deref().unwrap_or("compiler") == "compiler",
                addressed_tag(index.version.as_bytes(), source.as_bytes(), false),
                index.source.as_bytes(),
                source.as_bytes(),
                index.mathlib.as_bytes(),
                req.mathlib.as_bytes(),
            )
        {
            return Err("report requires the compiler publication for this checkout".into());
        }
        let mut ownership = BTreeMap::new();
        for (name, shard) in &index.shards {
            if !record_owners(&mut ownership, &req.targets, &shard.members, name) {
                return Err("ambiguous compiler shard membership".into());
            }
        }
        let mut groups = Groups::new();
        for (name, row) in &req.targets {
            let published = index.targets.get(name).ok_or("missing compiler target")?;
            let owner = *ownership.get(name).ok_or("missing compiler shard member")?;
            if !report_member(
                row.compiler_input
                    .as_deref()
                    .ok_or("missing compiler input")?
                    .as_bytes(),
                published
                    .compiler_input
                    .as_ref()
                    .unwrap_or(&published.key)
                    .as_bytes(),
                published.shard.as_bytes(),
                owner.as_bytes(),
            ) {
                return Err(
                    format!("compiler publication differs from report target {name}").into(),
                );
            }
            groups.entry(owner.clone()).or_default().push(name.clone());
        }
        if req.groups.as_ref().is_some_and(|saved| saved != &groups) {
            return Err("saved report layout differs from compiler groups".into());
        }
        req.groups = Some(groups);
        let mut value = plan(req, Some(&index))?;
        value["compiler_version"] = Value::String(index.version);
        Ok(value)
    }
}
