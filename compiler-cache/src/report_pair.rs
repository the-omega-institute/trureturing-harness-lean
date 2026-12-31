//! Bind Report targets to their compiler publication before planning or reading shards.
use crate::publication_policy::equal_bytes;
use std::collections::BTreeMap;
#[cfg(verus_keep_ghost)]
use vstd::{laws_cmp::obeys_cmp, prelude::*};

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
    compiler && version && equal_bytes(source, checkout) && equal_bytes(mathlib, revision)
}

// Both the checkout and the published index use this three-way rule.
// An explicitly null input never permits the historical key fallback.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == match declared {
        Some(input) => input,
        None => key,
    }
))]
pub(crate) fn compiler_key<T>(declared: Option<Option<T>>, key: Option<T>) -> Option<T> {
    match declared {
        Some(input) => input,
        None => key,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (input@.len() > 0 && group@ == owner@ && match published {
        Some(Some(value)) => input@ == value@,
        Some(None) => false,
        None => input@ == key@,
    })
))]
fn report_member(
    input: &[u8],
    published: Option<Option<&[u8]>>,
    key: &[u8],
    group: &[u8],
    owner: &[u8],
) -> bool {
    let Some(expected) = compiler_key(published, Some(key)) else {
        return false;
    };
    !input.is_empty() && equal_bytes(input, expected) && equal_bytes(group, owner)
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

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::publication_policy::addressed_tag;
    use serde::Deserialize;

    pub(crate) type Groups = BTreeMap<String, Vec<String>>;

    #[derive(Deserialize)]
    pub(crate) struct Target {
        pub(crate) key: String,
        compiler_input: Option<String>,
    }

    #[derive(Deserialize)]
    pub(crate) struct CompilerTarget {
        pub(crate) shard: String,
        pub(crate) key: String,
        #[serde(default, deserialize_with = "declared_input")]
        pub(crate) compiler_input: Option<Option<String>>,
    }

    // Serde's default Option decoder merges null with a missing field.
    // Defer rejection until after ownership checks, for selected targets only.
    fn declared_input<'de, D: serde::Deserializer<'de>>(
        decoder: D,
    ) -> Result<Option<Option<String>>, D::Error> {
        Option::<String>::deserialize(decoder).map(Some)
    }

    // Keep the physical address on the paired row. An inherited shard may
    // live in a different release. Only decode it when its turn arrives.
    #[derive(Deserialize, serde::Serialize)]
    pub(crate) struct CompilerShard {
        pub(crate) key: String,
        pub(crate) members: Vec<String>,
        #[serde(flatten)]
        physical: serde_json::Map<String, serde_json::Value>,
    }

    #[derive(Deserialize)]
    pub(crate) struct CompilerIndex {
        schema: String,
        pub(crate) kind: Option<String>,
        pub(crate) version: String,
        source: String,
        mathlib: String,
        pub(crate) targets: BTreeMap<String, CompilerTarget>,
        pub(crate) shards: BTreeMap<String, CompilerShard>,
    }

    impl CompilerIndex {
        pub(crate) fn shard_key(&self, name: &str) -> Option<&str> {
            self.shards.get(name).map(|shard| shard.key.as_str())
        }

        // Check every selected owner first. Input mismatches come after
        // duplicate membership and before any saved-layout mismatch.
        pub(crate) fn groups(
            &self,
            kind: &str,
            source: &str,
            mathlib: &str,
            targets: &BTreeMap<String, Target>,
            saved: Option<&Groups>,
        ) -> Result<Groups, Box<dyn std::error::Error>> {
            if kind != "report"
                || self.schema != "lean-module-shards-v1"
                || !same_compiler(
                    self.kind.as_deref().unwrap_or("compiler") == "compiler",
                    addressed_tag(self.version.as_bytes(), source.as_bytes(), false),
                    self.source.as_bytes(),
                    source.as_bytes(),
                    self.mathlib.as_bytes(),
                    mathlib.as_bytes(),
                )
            {
                return Err("report requires the compiler publication for this checkout".into());
            }
            let mut ownership = BTreeMap::new();
            for (name, shard) in &self.shards {
                if !record_owners(&mut ownership, targets, &shard.members, name) {
                    return Err("ambiguous compiler shard membership".into());
                }
            }
            let mut groups = Groups::new();
            for (name, row) in targets {
                let published = self.targets.get(name).ok_or("missing compiler target")?;
                let owner = *ownership.get(name).ok_or("missing compiler shard member")?;
                if !report_member(
                    row.compiler_input
                        .as_deref()
                        .ok_or("missing compiler input")?
                        .as_bytes(),
                    published
                        .compiler_input
                        .as_ref()
                        .map(|v| v.as_deref().map(str::as_bytes)),
                    published.key.as_bytes(),
                    published.shard.as_bytes(),
                    owner.as_bytes(),
                ) {
                    return Err(
                        format!("compiler publication differs from report target {name}").into(),
                    );
                }
                groups.entry(owner.clone()).or_default().push(name.clone());
            }
            if saved.is_some_and(|saved| saved != &groups) {
                return Err("saved report layout differs from compiler groups".into());
            }
            Ok(groups)
        }
    }
}
