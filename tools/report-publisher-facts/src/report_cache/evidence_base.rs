//! Coordinator evidence and worker baselines from published Report indexes.
use crate::publication_policy::{equal_bytes, group_matches, joined};
use crate::report_pair::compiler_key;
use std::collections::BTreeMap;
#[cfg(verus_keep_ghost)]
use vstd::{laws_cmp::obeys_cmp, prelude::*, string::StringSliceAdditionalSpecFns};

enum CompilerOrigin<T> {
    Published(T),
    CurrentCombined,
    Missing,
}

// Follow a historical pointer even on a combined index.
#[cfg_attr(verus_keep_ghost, verus_spec(origin => ensures
    match linked {
        Some(version) => origin == CompilerOrigin::Published(version),
        None => (origin is CurrentCombined) == combined && (origin is Missing) == !combined,
    },
))]
fn compiler_origin<T>(linked: Option<T>, combined: bool) -> CompilerOrigin<T> {
    if let Some(version) = linked {
        CompilerOrigin::Published(version)
    } else if combined {
        CompilerOrigin::CurrentCombined
    } else {
        CompilerOrigin::Missing
    }
}

// The independent read has priority. A present independent index is a
// decision even if pairing fails or its Mathlib makes it ineligible.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires match &independent {
        Ok(Some(index)) => pair.requires((context, index)),
        Ok(None) => combined.requires((context,)),
        Err(_) => true,
    },
    ensures match &independent {
        Err(error) => result == Err::<Option<(I, bool)>, E>(*error),
        Ok(Some(index)) => match result {
            Ok(Some((selected, separate))) =>
                separate && selected == *index && pair.ensures((context, index), Ok::<bool, E>(true)),
            Ok(None) => pair.ensures((context, index), Ok::<bool, E>(false)),
            Err(error) => pair.ensures((context, index), Err::<bool, E>(error)),
        },
        Ok(None) => match result {
            Ok(Some((selected, separate))) =>
                !separate && combined.ensures((context,), Ok::<Option<I>, E>(Some(selected))),
            Ok(None) => combined.ensures((context,), Ok::<Option<I>, E>(None)),
            Err(error) => combined.ensures((context,), Err::<Option<I>, E>(error)),
        },
    },
))]
fn select_publication<I, E, C>(
    independent: Result<Option<I>, E>,
    context: C,
    pair: impl FnOnce(C, &I) -> Result<bool, E>,
    combined: impl FnOnce(C) -> Result<Option<I>, E>,
) -> Result<Option<(I, bool)>, E> {
    if let Some(index) = independent? {
        return if pair(context, &index)? {
            Ok(Some((index, true)))
        } else {
            Ok(None)
        };
    }
    match combined(context)? {
        Some(index) => Ok(Some((index, false))),
        None => Ok(None),
    }
}

// A different Mathlib is a clean miss. A compatible declaration must
// resolve its exact compiler and pass the complete pair check.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        declared@ == mathlib@ ==> load.requires(()),
        declared@ == mathlib@ && load.ensures((), Ok::<Option<P>, E>(None)) ==> missing.requires(()),
        forall|p: P| declared@ == mathlib@ && #[trigger] load.ensures((), Ok::<Option<P>, E>(Some(p)))
            ==> validate.requires((p,)),
    ensures match result {
        Ok(false) => declared@ != mathlib@,
        Ok(true) => declared@ == mathlib@ &&
            exists|p: P| #[trigger] load.ensures((), Ok::<Option<P>, E>(Some(p)))
                && validate.ensures((p,), Ok::<(), E>(())),
        Err(error) => declared@ == mathlib@ && {
            ||| load.ensures((), Err::<Option<P>, E>(error))
            ||| load.ensures((), Ok::<Option<P>, E>(None)) && missing.ensures((), error)
            ||| exists|p: P| #[trigger] load.ensures((), Ok::<Option<P>, E>(Some(p)))
                && validate.ensures((p,), Err::<(), E>(error))
        },
    },
))]
fn pair_independent<P, E>(
    declared: &[u8],
    mathlib: &[u8],
    load: impl FnOnce() -> Result<Option<P>, E>,
    missing: impl FnOnce() -> E,
    validate: impl FnOnce(P) -> Result<(), E>,
) -> Result<bool, E> {
    if !equal_bytes(declared, mathlib) {
        return Ok(false);
    }
    let Some(compiler) = load()? else {
        return Err(missing());
    };
    validate(compiler)?;
    Ok(true)
}

#[cfg_attr(verus_keep_ghost, verus_spec(hit => ensures
    hit == (report_inputs && match published {
        Some(key) => key@ == current@,
        None => false,
    }),
))]
fn matching_target(report_inputs: bool, published: Option<&[u8]>, current: &[u8]) -> bool {
    report_inputs
        && match published {
            Some(key) => equal_bytes(key, current),
            None => false,
        }
}

// An absent key field and a present non-string key have different meanings.
// An absent field is an error only when the target declares Report inputs.
enum Target<'a, K> {
    Invalid,
    Published(bool, Option<Option<&'a [u8]>>, Option<K>),
}

enum InvalidTarget {
    Row,
    Key,
    Owner,
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn admission<K>(row: Target<K>, current: Seq<u8>) -> Result<Option<K>, InvalidTarget> {
        match row {
            Target::Invalid => Err(InvalidTarget::Row),
            Target::Published(false, _, _) => Ok(None),
            Target::Published(true, None, _) => Err(InvalidTarget::Key),
            Target::Published(true, Some(Some(saved)), owner) if saved@ == current => match owner {
                Some(group) => Ok(Some(group)),
                None => Err(InvalidTarget::Owner),
            },
            _ => Ok(None),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == admission(row, current@),
))]
fn selected_owner<K>(row: Target<K>, current: &[u8]) -> Result<Option<K>, InvalidTarget> {
    match row {
        Target::Invalid => Err(InvalidTarget::Row),
        Target::Published(false, None, _) => Ok(None),
        Target::Published(true, None, _) => Err(InvalidTarget::Key),
        Target::Published(inputs, Some(key), owner) => {
            if !matching_target(inputs, key, current) {
                return Ok(None);
            }
            match owner {
                Some(group) => Ok(Some(group)),
                None => Err(InvalidTarget::Owner),
            }
        }
    }
}

struct WorkerPlan {
    compiler: bool,
    seed: bool,
}

// Both workers use the same history. Only seed projects target rows, and
// the namespace for subsequent reads follows the selected publication.
#[cfg_attr(verus_keep_ghost, verus_spec(plan => ensures
    plan.compiler == !separate,
    plan.seed == (mode@ == "seed".spec_bytes()),
))]
fn worker_plan(mode: &[u8], separate: bool) -> WorkerPlan {
    WorkerPlan {
        compiler: !separate,
        seed: equal_bytes(mode, "seed".as_bytes()),
    }
}

// Append a matching member to its physical group. The first match fixes the
// group's position. A miss reserves neither a group nor a member.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires obeys_cmp::<K>(),
    ensures
        order@ == match owner {
            Some(group) if !old(groups)@.dom().contains(group) => old(order)@.push(group),
            _ => old(order)@,
        },
        groups@.dom() == match owner {
            None => old(groups)@.dom(),
            Some(group) => old(groups)@.dom().insert(group),
        },
        groups@.map_values(|names: Vec<M>| names@) == match owner {
            None => old(groups)@.map_values(|names: Vec<M>| names@),
            Some(group) => {
                let before = if old(groups)@.dom().contains(group) { old(groups)@[group]@ }
                    else { Seq::empty() };
                old(groups)@.map_values(|names: Vec<M>| names@).insert(group, before.push(name))
            },
        },
))]
fn seed_member<K: Ord + Copy, M>(
    groups: &mut BTreeMap<K, Vec<M>>,
    order: &mut Vec<K>,
    owner: Option<K>,
    name: M,
) {
    let Some(owner) = owner else {
        return;
    };
    let mut members = match groups.remove(&owner) {
        Some(members) => members,
        None => {
            order.push(owner);
            Vec::new()
        }
    };
    members.push(name);
    groups.insert(owner, members);
    #[cfg(verus_keep_ghost)]
    proof! {
        let projected = old(groups)@.map_values(|names: Vec<M>| names@);
        let before = if projected.dom().contains(owner) { projected[owner] } else { Seq::empty() };
        assert(groups@.map_values(|names: Vec<M>| names@)
            =~= projected.insert(owner, before.push(name)));
        assert(groups@.dom() =~= old(groups)@.dom().insert(owner));
    }
}

// Keep the wire projection in first-hit order, not in the map's key order.
#[cfg_attr(verus_keep_ghost, verus_spec(rows =>
    requires
        obeys_cmp::<K>(),
        order@.to_set() == groups@.dom(),
        forall|i:int| 0 <= i < order.len() ==>
            #[trigger] encode.requires((order@[i], &groups@[order@[i]])),
    ensures match rows {
        None => order.len() == 0 && groups@.dom().is_empty(),
        Some(rows) => rows.len() == order.len() && rows.len() > 0 &&
            forall|i:int| 0 <= i < order.len() ==>
                #[trigger] encode.ensures((order@[i], &groups@[order@[i]]), rows@[i]),
    },
))]
fn ordered_groups<'g, K: Ord + Copy, M, V>(
    order: &[K],
    groups: &'g BTreeMap<K, Vec<M>>,
    encode: impl Fn(K, &'g Vec<M>) -> V,
) -> Option<Vec<V>> {
    if order.is_empty() {
        return None;
    }
    let mut rows = Vec::with_capacity(order.len());
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            obeys_cmp::<K>(), order@.to_set() == groups@.dom(),
            i <= order.len(), 0 < order.len(), rows.len() == i,
            forall|j:int| 0 <= j < order.len() ==>
                #[trigger] encode.requires((order@[j], &groups@[order@[j]])),
            forall|j:int| 0 <= j < i ==>
                #[trigger] encode.ensures((order@[j], &groups@[order@[j]]), rows@[j]),
        decreases order.len() - i,
    ))]
    while i < order.len() {
        let owner = order[i];
        #[cfg(verus_keep_ghost)]
        proof! { assert(order@.contains(owner)); }
        let members = groups.get(&owner).expect("missing seed group");
        rows.push(encode(owner, members));
        i += 1;
    }
    Some(rows)
}

// Model the fold by its prefix, including misses. The observations below
// are ghost-only: the executable scan neither materializes a target table
// nor retains a log of the queried names.
#[cfg(verus_keep_ghost)]
verus! {
    spec fn prefix<'n, K>(
        keys: Seq<(String, String)>, hits: Seq<Option<K>>,
    ) -> (Seq<K>, Map<K, Seq<&'n String>>)
        recommends hits.len() <= keys.len()
        decreases hits.len(),
    {
        if hits.len() == 0 {
            (Seq::empty(), Map::empty())
        } else {
            let (order, groups) = prefix(keys, hits.drop_last());
            match hits.last() {
                None => (order, groups),
                Some(group) => {
                    let known = groups.dom().contains(group);
                    let members = if known { groups[group] } else { Seq::empty() };
                    (if known { order } else { order.push(group) },
                        groups.insert(group, members.push(&keys[hits.len() - 1].0)))
                },
            }
        }
    }

    spec fn accepted<'n, 'a, K, F: Fn(&'n String) -> Target<'a, K>>(
        keys: Seq<(String, String)>, read: F, hits: Seq<Option<K>>,
    ) -> bool {
        hits.len() <= keys.len() && forall|j: int|
            #![trigger hits[j]]
            0 <= j < hits.len() ==> observed(&keys[j].0, vstd::utf8::encode_utf8(keys[j].1@), read, hits[j])
    }

    spec fn observed<'n, 'a, K, F: Fn(&'n String) -> Target<'a, K>>(
        name: &'n String, key: Seq<u8>, read: F, hit: Option<K>,
    ) -> bool {
        exists|row: Target<'a, K>| #[trigger] read.ensures((name,), row)
            && admission(row, key) == Ok::<Option<K>, InvalidTarget>(hit)
    }
}

type SeedGroups<'n, K> = (Vec<K>, BTreeMap<K, Vec<&'n String>>);

#[cfg_attr(verus_keep_ghost, verus_spec(answer =>
    requires obeys_cmp::<K>(),
        forall|i: int| 0 <= i < keys.len() ==> #[trigger] read.requires((&keys@[i].0,)),
    ensures match answer {
        Ok((order, groups)) => order@.to_set() == groups@.dom() &&
            exists|hits: Seq<Option<K>>| hits.len() == keys.len()
            && #[trigger] accepted(keys@, read, hits)
            && (order@, groups@.map_values(|names: Vec<&String>| names@))
                == prefix(keys@, hits),
        Err(error) => exists|hits: Seq<Option<K>>, row: Target<'a, K>| hits.len() < keys.len()
            && #[trigger] accepted(keys@, read, hits)
            && #[trigger] read.ensures((&keys@[hits.len() as int].0,), row)
            && admission(row, vstd::utf8::encode_utf8(keys@[hits.len() as int].1@))
                == Err::<Option<K>, InvalidTarget>(error),
    },
))]
fn project_seed<'n, 'a, K: Ord + Copy>(
    keys: &'n [(String, String)],
    read: impl Fn(&'n String) -> Target<'a, K>,
) -> Result<SeedGroups<'n, K>, InvalidTarget> {
    let mut groups = BTreeMap::new();
    let mut order = Vec::new();
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mut hits: Seq<Option<K>> = Seq::empty();
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(groups@.map_values(|names: Vec<&String>| names@) =~= Map::empty()); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            obeys_cmp::<K>(), i <= keys.len(), hits.len() == i,
            order@.to_set() == groups@.dom(),
            forall|j: int| 0 <= j < keys.len() ==> #[trigger] read.requires((&keys@[j].0,)),
            accepted(keys@, read, hits),
            (order@, groups@.map_values(|names: Vec<&String>| names@)) == prefix(keys@, hits),
        decreases keys.len() - i,
    ))]
    while i < keys.len() {
        let (name, key) = &keys[i];
        let row = read(name);
        let owner = selected_owner(row, key.as_str().as_bytes())?;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost prior_order = order@;
            let ghost prior_groups = groups@;
            let ghost prior_hits = hits;
        }
        seed_member(&mut groups, &mut order, owner, name);
        #[cfg(verus_keep_ghost)]
        proof! {
            if let Some(group) = owner {
                if !prior_groups.dom().contains(group) {
                    prior_order.lemma_push_to_set_commute(group);
                }
            }
            hits = hits.push(owner);
            assert(hits.drop_last() =~= prior_hits);
            assert(hits.last() == owner);
            assert(accepted(keys@, read, hits));
            reveal_with_fuel(prefix, 2);
        }
        i += 1;
    }
    Ok((order, groups))
}

struct Identity<'a> {
    version: &'a [u8],
    source: &'a [u8],
    mathlib: &'a [u8],
}

#[cfg_attr(verus_keep_ghost, verus_spec(paired => ensures
    paired == (declared.version@ == compiler.version@ && declared.source@ == compiler.source@
        && declared.mathlib@ == compiler.mathlib@),
))]
fn paired_publications(declared: Identity<'_>, compiler: Identity<'_>) -> bool {
    equal_bytes(declared.version, compiler.version)
        && equal_bytes(declared.source, compiler.source)
        && equal_bytes(declared.mathlib, compiler.mathlib)
}

#[cfg_attr(verus_keep_ghost, verus_spec(paired => ensures
    paired == (match (input, compiler_owner) {
        (Some(input), Some(group)) => owner@ == group@ && match declared {
            Some(Some(key)) => input@ == key@,
            Some(None) => false,
            None => match legacy_key {
                Some(key) => input@ == key@,
                None => false,
            },
        },
        _ => false,
    }),
))]
fn paired_target(
    input: Option<&[u8]>,
    owner: &[u8],
    declared: Option<Option<&[u8]>>,
    legacy_key: Option<&[u8]>,
    compiler_owner: Option<&[u8]>,
) -> bool {
    let (Some(input), Some(group), Some(key)) =
        (input, compiler_owner, compiler_key(declared, legacy_key))
    else {
        return false;
    };
    equal_bytes(owner, group) && equal_bytes(input, key)
}

// The saved Report row binds the complete member list and its fingerprint to
// the paired compiler shard's Report address.
#[cfg_attr(verus_keep_ghost, verus_spec(paired => ensures
    paired == (members && fingerprint && key@ == asset@
        && key@.len() == compiler@.len() + "-report".spec_bytes().len()
        && key@.subrange(0, compiler@.len() as int) == compiler@
        && key@.subrange(compiler@.len() as int, key@.len() as int) == "-report".spec_bytes()
        && kind@ == "report".spec_bytes()),
))]
fn paired_shard(
    members: bool,
    fingerprint: bool,
    key: &[u8],
    asset: &[u8],
    compiler: &[u8],
    kind: &[u8],
) -> bool {
    group_matches(members, fingerprint)
        && equal_bytes(key, asset)
        && joined(key, compiler, "-report".as_bytes())
        && equal_bytes(kind, "report".as_bytes())
}

enum Evidence {
    Missing,
    Names,
    NamesAndHeader,
}

#[cfg_attr(verus_keep_ghost, verus_spec(evidence => ensures
    (evidence is Missing) == !confirmed,
    (evidence is Names) == (confirmed && !separate),
    (evidence is NamesAndHeader) == (confirmed && separate),
))]
fn confirmed_evidence(confirmed: bool, separate: bool) -> Evidence {
    if !confirmed {
        Evidence::Missing
    } else if separate {
        Evidence::NamesAndHeader
    } else {
        Evidence::Names
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{baseline, worker_baseline};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{
        compiler_origin, confirmed_evidence, ordered_groups, pair_independent, paired_publications,
        paired_shard, paired_target, project_seed, select_publication, selected_owner, worker_plan,
        BTreeMap, CompilerOrigin, Evidence, Identity, InvalidTarget, Target,
    };
    use crate::inputs::member_digest;
    use crate::report_cache::evidence::{Header, History, Result};
    use serde::Deserialize;
    use serde_json::{json, Map, Value};
    use std::collections::BTreeSet;

    fn required<'a>(row: &'a Value, field: &str) -> Result<&'a str> {
        row[field]
            .as_str()
            .ok_or_else(|| format!("missing publication field {field}").into())
    }

    fn bytes(value: &Value) -> Option<&[u8]> {
        value.as_str().map(str::as_bytes)
    }

    fn published_target(row: &Map<String, Value>) -> Target<'_, &str> {
        Target::Published(
            row.contains_key("report_inputs"),
            row.get("key").map(bytes),
            row.get("shard").and_then(Value::as_str),
        )
    }

    impl InvalidTarget {
        fn message(self) -> &'static str {
            match self {
                InvalidTarget::Row => "invalid published target",
                InvalidTarget::Key => "missing published target key",
                InvalidTarget::Owner => "missing published target shard",
            }
        }
    }

    fn seed_target<'a>(targets: &'a Map<String, Value>, name: &str) -> Target<'a, &'a str> {
        match targets.get(name) {
            Some(Value::Object(fields)) => published_target(fields),
            None => Target::Published(false, None, None),
            Some(Value::String(value)) if !value.contains("report_inputs") => {
                Target::Published(false, None, None)
            }
            Some(Value::Array(items)) if !items.iter().any(|value| value == "report_inputs") => {
                Target::Published(false, None, None)
            }
            _ => Target::Invalid,
        }
    }

    fn published_targets(index: &Value) -> Result<&Map<String, Value>> {
        index["targets"]
            .as_object()
            .ok_or_else(|| "missing published targets".into())
    }

    fn validate_report_pair(report: &Value, compiler: &Value, mathlib: &str) -> Result<()> {
        if !paired_publications(
            Identity {
                version: required(report, "compiler_version")?.as_bytes(),
                source: required(report, "source")?.as_bytes(),
                mathlib: mathlib.as_bytes(),
            },
            Identity {
                version: required(compiler, "version")?.as_bytes(),
                source: required(compiler, "source")?.as_bytes(),
                mathlib: required(compiler, "mathlib")?.as_bytes(),
            },
        ) {
            return Err("report publication differs from compiler release".into());
        }
        let targets = report["targets"]
            .as_object()
            .ok_or("missing Report targets")?;
        let shards = report["shards"]
            .as_object()
            .ok_or("missing Report shards")?;
        let compiler_targets = compiler["targets"]
            .as_object()
            .ok_or("missing compiler targets")?;
        let compiler_shards = compiler["shards"]
            .as_object()
            .ok_or("missing compiler shards")?;
        let mut owners: BTreeMap<&str, Vec<(String, String)>> = BTreeMap::new();
        for (name, row) in targets {
            let owner = required(row, "shard")?;
            let published = compiler_targets.get(name).unwrap_or(&Value::Null);
            if !paired_target(
                bytes(&row["compiler_input"]),
                owner.as_bytes(),
                published.get("compiler_input").map(bytes),
                bytes(&published["key"]),
                bytes(&published["shard"]),
            ) {
                return Err(
                    format!("report publication differs from compiler target {name}").into(),
                );
            }
            owners
                .entry(owner)
                .or_default()
                .push((name.clone(), required(row, "key")?.to_owned()));
        }
        if owners.len() != shards.len() {
            return Err("report publication shard owners differ from targets".into());
        }
        for (name, mut members) in owners {
            let row = shards.get(name).ok_or("missing paired Report shard")?;
            let compiled = compiler_shards
                .get(name)
                .ok_or("missing paired compiler shard")?;
            members.sort_unstable_by(|a, b| a.0.cmp(&b.0));
            let saved = Vec::<&str>::deserialize(&row["members"])?;
            let parent = BTreeSet::<&str>::deserialize(&compiled["members"])?;
            let same_members = members.iter().map(|(name, _)| name.as_str()).eq(saved)
                && members
                    .iter()
                    .all(|(name, _)| parent.contains(name.as_str()));
            let fingerprint = member_digest(mathlib, &members)?;
            if !paired_shard(
                same_members,
                row["fingerprint"] == fingerprint,
                required(row, "key")?.as_bytes(),
                required(row, "asset")?.as_bytes(),
                required(compiled, "key")?.as_bytes(),
                required(row, "artifact_kind")?.as_bytes(),
            ) {
                return Err(
                    format!("report shard differs from paired compiler shard {name}").into(),
                );
            }
        }
        Ok(())
    }

    // The history reader binds each index to its publication. A received
    // independent index owns the choice, including when its Mathlib differs.
    fn published_report_index(
        remote: &mut impl History,
        mathlib: &str,
    ) -> Result<Option<(Value, bool)>> {
        let independent = remote.latest(false);
        select_publication(
            independent,
            remote,
            |remote, report| {
                pair_independent(
                    required(report, "mathlib")?.as_bytes(),
                    mathlib.as_bytes(),
                    || {
                        if report["kind"] != "report" {
                            return Err("invalid independent Report publication".into());
                        }
                        remote.published(required(report, "compiler_version")?)
                    },
                    || "published report lacks its paired compiler index".into(),
                    |compiler| validate_report_pair(report, &compiler, mathlib),
                )
            },
            |remote| combined_report(remote, mathlib),
        )
    }

    fn combined_report(remote: &mut impl History, mathlib: &str) -> Result<Option<Value>> {
        let Some(index) = remote.latest(true)? else {
            return Ok(None);
        };
        let linked = match &index["combined_report_version"] {
            Value::Null => None,
            Value::String(version) => Some(version.as_str()).filter(|s| !s.is_empty()),
            _ => return Err("invalid historical combined publication version".into()),
        };
        let combined = match compiler_origin(linked, index["kind"].is_null()) {
            CompilerOrigin::Published(version) => remote.published(version)?,
            CompilerOrigin::CurrentCombined => Some(index),
            CompilerOrigin::Missing => None,
        };
        if let Some(index) = combined {
            if index["kind"].is_null() && required(&index, "mathlib")? == mathlib {
                return Ok(Some(index));
            }
        }
        Ok(None)
    }

    /// Return the original worker baseline and any requested seed groups.
    /// The command validates the mode and keys before calling this function.
    pub(crate) fn worker_baseline(
        remote: &mut impl History,
        mode: &str,
        mathlib: &str,
        keys: &[(String, String)],
    ) -> Result<Value> {
        let Some((index, separate)) = published_report_index(remote, mathlib)? else {
            return Ok(json!({}));
        };
        let plan = worker_plan(mode.as_bytes(), separate);
        let groups = if plan.seed {
            let targets = published_targets(&index)?;
            let (order, groups) = project_seed(keys, |name| seed_target(targets, name))
                .map_err(InvalidTarget::message)?;
            let Some(rows) = ordered_groups(&order, &groups, |owner, names| json!([owner, names]))
            else {
                return Ok(json!({}));
            };
            rows
        } else {
            Vec::new()
        };
        Ok(Value::Object(Map::from_iter([
            ("index".into(), index),
            ("compiler".into(), Value::Bool(plan.compiler)),
            ("groups".into(), Value::Array(groups)),
        ])))
    }

    /// Return confirmed previous names and the confirmed independent Report headers.
    pub(crate) fn baseline(
        remote: &mut impl History,
        mathlib: &str,
        keys: &BTreeMap<String, String>,
    ) -> Result<(BTreeSet<String>, BTreeSet<Header>)> {
        let (mut names, mut headers) = (BTreeSet::new(), BTreeSet::new());
        let Some((index, separate)) = published_report_index(remote, mathlib)? else {
            return Ok((names, headers));
        };
        let targets = published_targets(&index)?;
        let mut groups: BTreeMap<&str, Vec<&String>> = BTreeMap::new();
        for (name, key) in keys {
            let Some(row) = targets.get(name) else {
                continue;
            };
            let row = row.as_object().ok_or("invalid published target")?;
            if let Some(owner) = selected_owner(published_target(row), key.as_bytes())
                .map_err(InvalidTarget::message)?
            {
                groups.entry(owner).or_default().push(name);
            }
        }
        let shards = groups
            .into_iter()
            .map(|(group, members)| {
                let row = index["shards"]
                    .get(group)
                    .ok_or("missing published shard")?;
                Ok((group, members, row))
            })
            .collect::<Result<Vec<_>>>()?;
        for (group, members, row) in shards {
            match confirmed_evidence(remote.confirmed(!separate, group, row)?, separate) {
                Evidence::Missing => continue,
                Evidence::Names => (),
                Evidence::NamesAndHeader => {
                    headers.insert((
                        group.to_owned(),
                        required(row, "sha256")?.to_owned(),
                        row["bytes"]
                            .as_u64()
                            .ok_or("missing published shard size")?,
                        required(row, "fingerprint")?.to_owned(),
                    ));
                }
            }
            names.extend(members.into_iter().cloned());
        }
        Ok((names, headers))
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use serde_json::json;

        #[derive(Default)]
        struct ReadHistory {
            report: Option<Value>,
            fail_report_read: bool,
            compiler: Option<Value>,
            publications: BTreeMap<String, Value>,
            calls: Vec<String>,
        }

        impl History for ReadHistory {
            fn latest(&mut self, compiler: bool) -> Result<Option<Value>> {
                self.calls.push(format!("latest:{compiler}"));
                if !compiler && self.fail_report_read {
                    return Err("independent index unavailable".into());
                }
                Ok(if compiler {
                    self.compiler.take()
                } else {
                    self.report.take()
                })
            }

            fn published(&mut self, version: &str) -> Result<Option<Value>> {
                self.calls.push(format!("published:{version}"));
                Ok(self.publications.remove(version))
            }

            fn confirmed(&mut self, compiler: bool, group: &str, row: &Value) -> Result<bool> {
                self.calls.push(format!("confirmed:{compiler}:{group}"));
                Ok(row["version"] == "physical-part-2")
            }
        }

        #[test]
        fn linked_combined_version_takes_precedence_and_never_prefills_headers() -> Result<()> {
            let latest = json!({"combined_report_version":"history", "mathlib":"old"});
            let combined = json!({"mathlib":"math",
                "targets":{
                    "A":{"key":"a","shard":"G","report_inputs":[]},
                    "B":{"key":"b","shard":"G"},
                    "C":{"key":"c","shard":"H","report_inputs":[]},
                },
                "shards":{"G":{"version":"physical-part-2"},"H":{"version":"missing"}}
            });
            let keys = BTreeMap::from([
                ("A".into(), "a".into()),
                ("B".into(), "b".into()),
                ("C".into(), "c".into()),
            ]);
            let mut remote = ReadHistory {
                compiler: Some(latest),
                publications: BTreeMap::from([("history".into(), combined.clone())]),
                ..Default::default()
            };
            assert_eq!(
                baseline(&mut remote, "math", &keys)?,
                (BTreeSet::from(["A".into()]), BTreeSet::new())
            );
            assert_eq!(
                remote.calls,
                [
                    "latest:false",
                    "latest:true",
                    "published:history",
                    "confirmed:true:G",
                    "confirmed:true:H"
                ]
            );

            let mut missing = combined.clone();
            missing["combined_report_version"] = json!("missing");
            remote.compiler = Some(missing);
            remote.calls.clear();
            assert_eq!(baseline(&mut remote, "math", &keys)?, Default::default());
            assert_eq!(
                remote.calls,
                ["latest:false", "latest:true", "published:missing"]
            );

            remote.compiler = Some(combined.clone());
            remote.calls.clear();
            assert_eq!(
                baseline(&mut remote, "math", &keys)?.0,
                BTreeSet::from(["A".into()])
            );
            assert_eq!(
                remote.calls,
                [
                    "latest:false",
                    "latest:true",
                    "confirmed:true:G",
                    "confirmed:true:H"
                ]
            );

            let mut malformed = combined;
            malformed["targets"]["C"] = json!({"report_inputs":[]});
            remote.compiler = Some(malformed);
            remote.calls.clear();
            assert!(baseline(&mut remote, "math", &keys).is_err());
            assert_eq!(remote.calls, ["latest:false", "latest:true"]);
            Ok(())
        }

        fn separate() -> Result<(ReadHistory, String)> {
            let fingerprint = member_digest(
                "math",
                &[
                    ("A".into(), "a".into()),
                    ("B".into(), "b".into()),
                    ("C".into(), "c".into()),
                ],
            )?;
            let report = json!({"kind":"report", "compiler_version":"compiler", "source":"old-src", "mathlib":"math",
                "targets":{
                    "A":{"key":"a","shard":"G","compiler_input":"in-a","report_inputs":[]},
                    "B":{"key":"b","shard":"G","compiler_input":"in-b","report_inputs":[]},
                    "C":{"key":"c","shard":"G","compiler_input":"in-c"},
                },
                "shards":{"G":{"key":"g-report","asset":"g-report","artifact_kind":"report",
                    "members":["A","B","C"],"version":"physical-part-2","fingerprint":fingerprint,
                    "sha256":"digest","bytes":17}}
            });
            let compiler = json!({"kind":"compiler", "version":"compiler", "source":"old-src", "mathlib":"math",
                "targets":{
                    "A":{"key":"stale","shard":"G","compiler_input":"in-a"},
                    "B":{"key":"in-b","shard":"G"},
                    "C":{"key":"in-c","shard":"G"},
                },
                "shards":{"G":{"key":"g","members":["A","B","C","CompilerOnly"]}}
            });
            Ok((
                ReadHistory {
                    report: Some(report),
                    publications: BTreeMap::from([("compiler".into(), compiler)]),
                    ..Default::default()
                },
                fingerprint,
            ))
        }

        #[test]
        fn worker_uses_the_original_paired_report_index() -> Result<()> {
            for (mode, keys, groups) in [
                ("paired", vec![], json!([])),
                (
                    "seed",
                    vec![("B".into(), "b".into()), ("A".into(), "a".into())],
                    json!([["G", ["B", "A"]]]),
                ),
            ] {
                let (mut remote, _) = separate()?;
                let report = remote.report.clone().unwrap();
                assert_eq!(
                    worker_baseline(&mut remote, mode, "math", &keys)?,
                    json!({"index": report, "compiler": false, "groups": groups})
                );
                assert_eq!(remote.calls, ["latest:false", "published:compiler"]);
            }
            Ok(())
        }

        #[test]
        fn worker_does_not_bypass_an_incompatible_or_unpaired_report() -> Result<()> {
            for (mode, keys) in [("paired", vec![]), ("seed", vec![("A".into(), "a".into())])] {
                let mut remote = ReadHistory {
                    fail_report_read: true,
                    compiler: Some(json!({"mathlib":"math"})),
                    ..Default::default()
                };
                let failure = worker_baseline(&mut remote, mode, "math", &keys).unwrap_err();
                assert_eq!(failure.to_string(), "independent index unavailable");
                assert_eq!(remote.calls, ["latest:false"]);

                let (mut remote, _) = separate()?;
                remote.compiler = Some(json!({"mathlib":"other", "targets":{}}));
                assert_eq!(
                    worker_baseline(&mut remote, mode, "other", &keys)?,
                    json!({})
                );
                assert_eq!(remote.calls, ["latest:false"]);

                let (mut remote, _) = separate()?;
                remote.publications.clear();
                let error = worker_baseline(&mut remote, mode, "math", &keys).unwrap_err();
                assert_eq!(
                    error.to_string(),
                    "published report lacks its paired compiler index"
                );
                assert_eq!(remote.calls, ["latest:false", "published:compiler"]);

                let (mut remote, _) = separate()?;
                remote.compiler = Some(json!({"mathlib":"math"}));
                remote.publications.get_mut("compiler").unwrap()["source"] = json!("wrong");
                let failure = worker_baseline(&mut remote, mode, "math", &keys).unwrap_err();
                assert_eq!(
                    failure.to_string(),
                    "report publication differs from compiler release"
                );
                assert_eq!(remote.calls, ["latest:false", "published:compiler"]);
            }
            Ok(())
        }

        #[test]
        fn worker_seeds_in_request_order_without_opening_shards() -> Result<()> {
            let combined = json!({
                "mathlib":"math", "metadata":{"retained":[1,2,3]},
                "targets":{
                    "A":{"key":"a","shard":"G","report_inputs":[]},
                    "B":{"key":"b","shard":"G","report_inputs":null},
                    "C":{"key":"c","shard":"H","report_inputs":[]},
                    "Changed":{"key":"old","shard":"G","report_inputs":[]},
                    "CompilerOnly":{"key":"d","shard":"B"},
                    "NullKey":{"key":null,"report_inputs":[]},
                    "Unrequested":{"report_inputs":[]}
                }
            });
            let mut remote = ReadHistory {
                compiler: Some(json!({
                    "mathlib":"math", "combined_report_version":"older", "targets":{},
                })),
                publications: BTreeMap::from([("older".into(), combined.clone())]),
                ..Default::default()
            };
            let keys = [
                ("Changed".into(), "changed".into()),
                ("Unknown".into(), "unknown".into()),
                ("C".into(), "c".into()),
                ("CompilerOnly".into(), "d".into()),
                ("B".into(), "b".into()),
                ("NullKey".into(), "null".into()),
                ("A".into(), "a".into()),
            ];
            assert_eq!(
                worker_baseline(&mut remote, "seed", "math", &keys)?,
                json!({"index":combined,"compiler":true,"groups":[["H",["C"]],["G",["B","A"]]]})
            );
            assert_eq!(
                remote.calls,
                ["latest:false", "latest:true", "published:older"]
            );
            Ok(())
        }

        #[test]
        fn worker_combined_pointer_takes_precedence_even_when_its_index_is_missing() -> Result<()> {
            let combined = json!({"mathlib":"math","targets":{"A":null}});
            for (link, selected) in [(None, true), (Some("missing"), false)] {
                let mut index = combined.clone();
                if let Some(link) = link {
                    index["combined_report_version"] = json!(link);
                }
                let mut remote = ReadHistory {
                    compiler: Some(index),
                    ..Default::default()
                };
                let reply = worker_baseline(&mut remote, "paired", "math", &[])?;
                if selected {
                    assert_eq!(reply, json!({"index":combined,"compiler":true,"groups":[]}));
                    assert_eq!(remote.calls, ["latest:false", "latest:true"]);
                } else {
                    assert_eq!(reply, json!({}));
                    assert_eq!(
                        remote.calls,
                        ["latest:false", "latest:true", "published:missing"]
                    );
                }
            }
            Ok(())
        }

        #[test]
        fn worker_rejects_invalid_history_and_skips_unavailable_indexes() -> Result<()> {
            let mut remote = ReadHistory::default();
            for index in [
                None,
                Some(json!({"kind":"compiler", "mathlib":"math"})),
                Some(json!({"mathlib":"other"})),
            ] {
                remote.compiler = index;
                assert_eq!(
                    worker_baseline(&mut remote, "paired", "math", &[])?,
                    json!({})
                );
                assert_eq!(remote.calls, ["latest:false", "latest:true"]);
                remote.calls.clear();
            }
            remote.compiler = Some(json!({"combined_report_version":7}));
            assert!(worker_baseline(&mut remote, "paired", "math", &[]).is_err());
            assert_eq!(remote.calls, ["latest:false", "latest:true"]);
            Ok(())
        }

        #[test]
        fn seed_stops_at_the_first_bad_row_after_a_matching_prefix() {
            let keys = [
                ("M".into(), "k".into()),
                ("B".into(), "b".into()),
                ("A".into(), "a".into()),
            ];
            let result = project_seed(&keys, |name| match name.as_str() {
                "M" => Target::Published(true, Some(Some(b"k")), Some("H")),
                "B" => Target::Published(true, None, None),
                _ => panic!("read beyond the first invalid row"),
            });
            assert!(matches!(result, Err(InvalidTarget::Key)));
        }

        #[test]
        fn worker_seed_requires_an_owner_only_for_an_exact_report_hit() -> Result<()> {
            for (row, diagnostic) in [
                (json!({"key":"wrong","report_inputs":[]}), None),
                (json!({"key":"a"}), None),
                (json!({"key":false,"report_inputs":[]}), None),
                (
                    json!({"report_inputs":[]}),
                    Some("missing published target key"),
                ),
                (
                    json!({"key":"a","shard":null,"report_inputs":[]}),
                    Some("missing published target shard"),
                ),
                (json!(null), Some("invalid published target")),
            ] {
                let mut remote = ReadHistory {
                    compiler: Some(json!({"mathlib":"math","targets":{"A":row}})),
                    ..Default::default()
                };
                let reply =
                    worker_baseline(&mut remote, "seed", "math", &[("A".into(), "a".into())]);
                match diagnostic {
                    Some(message) => assert_eq!(reply.unwrap_err().to_string(), message),
                    None => assert_eq!(reply?, json!({})),
                }
                assert_eq!(remote.calls, ["latest:false", "latest:true"]);
            }
            Ok(())
        }

        #[test]
        fn separate_report_confirms_each_selected_group_once_and_prefills_its_header() -> Result<()>
        {
            let (mut remote, fingerprint) = separate()?;
            let keys = BTreeMap::from([
                ("A".into(), "a".into()),
                ("B".into(), "b".into()),
                ("C".into(), "c".into()),
            ]);
            assert_eq!(
                baseline(&mut remote, "math", &keys)?,
                (
                    BTreeSet::from(["A".into(), "B".into()]),
                    BTreeSet::from([("G".into(), "digest".into(), 17, fingerprint)]),
                )
            );
            assert_eq!(
                remote.calls,
                ["latest:false", "published:compiler", "confirmed:false:G"]
            );

            let (mut remote, _) = separate()?;
            assert_eq!(
                baseline(&mut remote, "different-mathlib", &keys)?,
                Default::default()
            );
            assert_eq!(remote.calls, ["latest:false"]);
            Ok(())
        }

        #[test]
        fn independent_pair_is_validated_before_confirming_any_group() -> Result<()> {
            for invalid in [
                "parent",
                "source",
                "compiler_input",
                "owner",
                "members",
                "asset",
                "kind",
                "fingerprint",
                "coverage",
            ] {
                let (mut remote, _) = separate()?;
                let report = remote.report.as_mut().unwrap();
                let compiler = remote.publications.get_mut("compiler").unwrap();
                match invalid {
                    "parent" => remote.publications.clear(),
                    "source" => compiler["source"] = json!("different-src"),
                    "compiler_input" => compiler["targets"]["C"]["compiler_input"] = Value::Null,
                    "owner" => compiler["targets"]["C"]["shard"] = json!("H"),
                    "members" => compiler["shards"]["G"]["members"] = json!(["A", "B"]),
                    "asset" => report["shards"]["G"]["asset"] = json!("another-report"),
                    "kind" => report["shards"]["G"]["artifact_kind"] = json!("compiler"),
                    "fingerprint" => report["shards"]["G"]["fingerprint"] = json!("different"),
                    "coverage" => report["shards"]["H"] = json!({}),
                    _ => unreachable!(),
                }
                let keys = BTreeMap::from([("A".into(), "a".into())]);
                assert!(baseline(&mut remote, "math", &keys).is_err(), "{invalid}");
                assert_eq!(remote.calls, ["latest:false", "published:compiler"]);
            }
            Ok(())
        }
    }
}
