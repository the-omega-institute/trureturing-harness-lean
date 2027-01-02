//! Bounded, independently ready Inspector batches for one Report lane.
use std::collections::BTreeSet;
#[cfg(verus_keep_ghost)]
use vstd::{laws_cmp::obeys_cmp, prelude::*};

// A report without a cache ID can still use a Release. Only an absent
// dependency or the precise failed cache key disqualifies a report.
enum Input<'a> {
    Absent,
    Release,
    Cache(&'a [u8]),
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn usable(source: Input, lost: Option<&[u8]>) -> bool {
        match source {
            Input::Absent => false,
            Input::Release => true,
            Input::Cache(key) => lost.is_none() || key@ != lost.unwrap()@,
        }
    }

    spec fn admitted<'a, F: Fn(usize) -> Input<'a>>(read: F, i: usize, lost: Option<&[u8]>) -> bool {
        exists|source:Input| #[trigger] read.ensures((i,), source) && usable(source, lost)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(keep =>
    ensures keep == usable(source, lost),
))]
fn retain(source: Input<'_>, lost: Option<&[u8]>) -> bool {
    match (source, lost) {
        (Input::Absent, _) => false,
        (Input::Cache(key), Some(failed)) => !crate::inspector_rows::equal_bytes(key, failed),
        _ => true,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ready =>
    requires forall|i:usize| i < count ==> #[trigger] read.requires((i,)),
    ensures ready ==> forall|i:usize| i < count ==> #[trigger] admitted(read, i, lost),
        !ready ==> exists|i:usize, source:Input| i < count &&
            #[trigger] read.ensures((i,), source) && !usable(source, lost),
))]
fn eligible<'a>(count: usize, lost: Option<&[u8]>, read: impl Fn(usize) -> Input<'a>) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= count,
            forall|j:usize| j < count ==> #[trigger] read.requires((j,)),
            forall|j:usize| j < i ==> #[trigger] admitted(read, j, lost),
        decreases count - i,
    ))]
    while i < count {
        let input = read(i);
        if !retain(input, lost) {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(read.ensures((i,), input) && usable(input, lost));
            assert(admitted(read, i, lost));
        }
        i += 1;
    }
    true
}

// Compiler cache evictions and prebuilt misses have different retry owners.
// Any other failure, including cancellation, must leave this batch immediately.
enum Attempt<K, E> {
    Built,
    PrebuiltMiss,
    Evicted(BTreeSet<K>, E),
}

trait Driver<K, E> {
    fn attempt(&mut self, batch: &[K]) -> Result<Attempt<K, E>, E>;
}

#[cfg(verus_keep_ghost)]
verus! {
    // An execution consumes the exact attempts made for this batch. Only a
    // Built leaf adds reports. A failed left subtree has no right sibling.
    type History<K, E> = Seq<(Seq<K>, Result<Attempt<K, E>, E>)>;
    type State<K, E> = (History<K, E>, Set<K>);

    spec fn extends<K, E>(start: State<K, E>, end: State<K, E>) -> bool {
        start.0.len() < end.0.len() && start.0.is_prefix_of(end.0) && start.1.subset_of(end.1)
    }

    spec fn processed<K, E>(
        batch: Seq<K>, start: State<K, E>, end: State<K, E>, result: Result<(), E>,
    ) -> bool
        decreases batch.len(),
    {
        &&& start.0.len() < end.0.len()
        &&& {
            let (reports, answer) = end.0[start.0.len() as int];
            let next = start.0.push((batch, answer));
            &&& reports == batch
            &&& next.is_prefix_of(end.0)
            &&& match answer {
                Err(e) => end == (next, start.1) && result == Err::<(), E>(e),
                Ok(Attempt::Built) =>
                    end == (next, start.1 + batch.to_set()) && result == Ok::<(), E>(()),
                Ok(Attempt::Evicted(blocked, error)) => {
                    let keep = batch.filter(|k: K| !blocked@.contains(k));
                    if keep.len() >= batch.len() {
                        end == (next, start.1) && result == Err::<(), E>(error)
                    } else if keep.len() == 0 {
                        end == (next, start.1) && result == Ok::<(), E>(())
                    } else {
                        processed(keep, (next, start.1), end, result)
                    }
                },
                Ok(Attempt::PrebuiltMiss) => if batch.len() <= 1 {
                    end == (next, start.1) && result == Ok::<(), E>(())
                } else {
                    let left = batch.take(batch.len() as int / 2);
                    let right = batch.skip(batch.len() as int / 2);
                    ||| result.is_err() && processed(left, (next, start.1), end, result)
                    ||| exists|middle: State<K, E>|
                        #[trigger] extends(middle, end)
                            && processed(left, (next, start.1), middle, Ok(()))
                            && processed(right, middle, end, result)
                },
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(keep =>
    requires obeys_cmp::<K>(),
    ensures keep@ == batch@.filter(|k:K| !blocked@.contains(k)),
        keep@.to_set().subset_of(batch@.to_set()),
))]
fn siblings<K: Copy + Ord>(batch: &[K], blocked: &BTreeSet<K>) -> Vec<K> {
    let mut keep = Vec::new();
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof! { reveal(Seq::filter); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant obeys_cmp::<K>(), i <= batch.len(),
            keep@ == batch@.take(i as int).filter(|k:K| !blocked@.contains(k)),
            keep@.to_set().subset_of(batch@.to_set()),
        decreases batch.len() - i,
    ))]
    while i < batch.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            let p = batch@.take(i as int);
            p.lemma_filter_push(batch@[i as int],|k:K| !blocked@.contains(k));
            assert(batch@.take(i as int + 1) =~= p.push(batch@[i as int]));
        }
        if !blocked.contains(&batch[i]) {
            #[cfg(verus_keep_ghost)]
            proof! { keep@.lemma_push_to_set_commute(batch@[i as int]); }
            keep.push(batch[i]);
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(batch@.take(i as int) =~= batch@); }
    keep
}

// Each batch starts with at most 64 reports. Eviction drops at least one,
// and a split partitions the rest. Count every driver call in the proof,
// including failed ones, without maintaining a second runtime counter.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires obeys_cmp::<K>(), 1 <= batch.len() <= 64,
    ensures history@.len() <= old(history)@.len() + 2 * batch.len() - 1,
        extends((old(history)@, old(built)@), (history@, built@)),
        processed(batch@, (old(history)@, old(built)@), (history@, built@), result),
        built@.subset_of(old(built)@ + batch@.to_set()),
    decreases batch.len(),
))]
fn extract<K: Copy + Ord, E>(
    driver: &mut impl Driver<K, E>,
    batch: &[K],
    built: &mut BTreeSet<K>,
    #[cfg(verus_keep_ghost)] history: &mut Ghost<History<K, E>>,
) -> Result<(), E> {
    let attempt = driver.attempt(batch);
    #[cfg(verus_keep_ghost)]
    proof! { history@ = history@.push((batch@, attempt)); }
    match attempt? {
        Attempt::Built => {
            let mut i = 0;
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant obeys_cmp::<K>(), i <= batch.len(),
                    built@ == old(built)@ + batch@.take(i as int).to_set(),
                decreases batch.len() - i,
            ))]
            while i < batch.len() {
                #[cfg(verus_keep_ghost)]
                proof! {
                    let p = batch@.take(i as int);
                    assert(batch@.take(i as int + 1) =~= p.push(batch@[i as int]));
                    p.lemma_push_to_set_commute(batch@[i as int]);
                }
                built.insert(batch[i]);
                i += 1;
            }
            #[cfg(verus_keep_ghost)]
            proof! { assert(batch@.take(i as int) =~= batch@); }
        }
        Attempt::PrebuiltMiss => {
            if batch.len() > 1 {
                let (left, right) = batch.split_at(batch.len() / 2);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(batch@ =~= left@ + right@);
                    assert(batch@.to_set() =~= left@.to_set() + right@.to_set());
                }
                let first = extract(
                    driver,
                    left,
                    built,
                    #[cfg(verus_keep_ghost)]
                    history,
                );
                #[cfg(verus_keep_ghost)]
                proof! { history@.lemma_prefix_index_eq(old(history)@.push((batch@, attempt))); }
                first?;
                let result = extract(
                    driver,
                    right,
                    built,
                    #[cfg(verus_keep_ghost)]
                    history,
                );
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(old(history)@.push((batch@, attempt)).is_prefix_of(history@));
                }
                return result;
            }
        }
        Attempt::Evicted(blocked, error) => {
            let keep = siblings(batch, &blocked);
            if keep.len() >= batch.len() {
                return Err(error);
            }
            if !keep.is_empty() {
                return extract(
                    driver,
                    &keep,
                    built,
                    #[cfg(verus_keep_ghost)]
                    history,
                );
            }
        }
    }
    Ok(())
}

// The JSON adapter may submit a smaller batch after an eviction. Reject an
// oversized request before making the first install or Inspector call.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires obeys_cmp::<K>(),
    ensures
        result.is_none() <==> batch.len() > 64,
        (batch.len() > 64 || batch.len() == 0) ==>
            old(built)@ == built@ && old(history)@ == history@,
        batch.len() == 0 ==> result == Some(Ok::<(), E>(())),
        1 <= batch.len() <= 64 ==> {
            &&& history@.len() <= old(history)@.len() + 2 * batch.len() - 1
            &&& extends((old(history)@, old(built)@), (history@, built@))
            &&& processed(batch@, (old(history)@, old(built)@),
                          (history@, built@), result.unwrap())
        },
        old(built)@.subset_of(built@),
        built@.subset_of(old(built)@ + batch@.to_set()),
))]
fn generate_batch<K: Copy + Ord, E>(
    driver: &mut impl Driver<K, E>,
    batch: &[K],
    built: &mut BTreeSet<K>,
    #[cfg(verus_keep_ghost)] history: &mut Ghost<History<K, E>>,
) -> Option<Result<(), E>> {
    if batch.len() > 64 {
        return None;
    }
    if batch.is_empty() {
        return Some(Ok(()));
    }
    Some(extract(
        driver,
        batch,
        built,
        #[cfg(verus_keep_ghost)]
        history,
    ))
}

#[cfg(not(verus_keep_ghost))]
pub(super) use native::{Builder, Inspection, Plan};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::super::{
        lane_restore::closure,
        publish_progress::line,
        reuse::{Names, Result},
    };
    use super::{eligible, generate_batch, retain, Attempt, Driver, Input};

    use serde::Deserialize;
    use serde_json::Value;
    use std::collections::{BTreeMap, BTreeSet};

    type Error = Box<dyn std::error::Error>;
    const REPORTS_PER_BUILD: usize = 64;

    pub(in crate::report_cache) enum Inspection {
        Built,
        PrebuiltMiss,
    }

    pub(in crate::report_cache) trait Builder {
        fn prepare(&mut self, dependencies: &Names, reports: usize) -> Result<()>;

        /// Assign the progress batch first, then require every dependency
        /// before any installation. Only a confirmed cache miss yields a key.
        fn install(
            &mut self,
            available: &Value,
            dependencies: &Names,
            reports: &Names,
        ) -> Result<Option<String>>;

        fn materialize(&mut self, reports: &Names, inputs: &Names) -> Result<Inspection>;
    }

    // Inspector consumes the direct imports only. Mathlib preparation, cache
    // admission and compiler installation all need their transitive closure.
    struct Scope<'a> {
        direct: Vec<&'a str>,
        dependencies: Vec<&'a str>,
    }

    fn source(row: &Value) -> Input<'_> {
        match row["cache_id"].as_str() {
            Some(key) => Input::Cache(key.as_bytes()),
            None => Input::Release,
        }
    }

    impl Scope<'_> {
        fn ready(&self, available: &Value, lost: Option<&[u8]>) -> bool {
            eligible(self.dependencies.len(), lost, |i| {
                match available.get(self.dependencies[i]) {
                    Some(row) => source(row),
                    None => Input::Absent,
                }
            })
        }
    }

    struct Preparation<'a, 'b, B> {
        scopes: BTreeMap<&'a str, Scope<'a>>,
        available: &'b mut Value,
        builder: &'b mut B,
    }

    impl<B> Preparation<'_, '_, B> {
        fn union(
            &self,
            batch: &[&str],
            select: impl for<'a> Fn(&'a Scope<'_>) -> &'a [&'a str],
        ) -> Names {
            let mut names = Names::new();
            for report in batch {
                for &name in select(&self.scopes[report]) {
                    if !names.contains(name) {
                        names.insert(name.to_owned());
                    }
                }
            }
            names
        }
    }

    impl<'a, B: Builder> Driver<&'a str, Error> for Preparation<'a, '_, B> {
        fn attempt(&mut self, batch: &[&'a str]) -> Result<Attempt<&'a str, Error>> {
            let reports = batch.iter().map(|n| (*n).to_owned()).collect();
            let dependencies = self.union(batch, |s| &s.dependencies);
            let miss = self
                .builder
                .install(self.available, &dependencies, &reports)?;
            // A left half can lose an input shared with its waiting right
            // half. That invalidates the request, unlike a later fresh batch.
            if !dependencies.iter().all(|n| self.available.get(n).is_some()) {
                return Err("lost compiler input while splitting Report batch".into());
            }
            if let Some(key) = miss {
                let blocked: BTreeSet<_> = batch
                    .iter()
                    .copied()
                    .filter(|n| !self.scopes[n].ready(self.available, Some(key.as_bytes())))
                    .collect();
                line(&format!(
                    "Compiler unit {key} unavailable; deferred {} reports.",
                    blocked.len()
                ))?;
                if !blocked.is_empty() {
                    self.available
                        .as_object_mut()
                        .ok_or("invalid Report compiler inventory")?
                        .retain(|_, row| retain(source(row), Some(key.as_bytes())));
                }
                return Ok(Attempt::Evicted(blocked, key.into()));
            }
            let inputs = self.union(batch, |s| &s.direct);
            Ok(match self.builder.materialize(&reports, &inputs)? {
                Inspection::Built => Attempt::Built,
                Inspection::PrebuiltMiss => Attempt::PrebuiltMiss,
            })
        }
    }

    /// Reuse one compiler graph when composition requests missing ancestors.
    pub(in crate::report_cache) struct Plan<'a> {
        targets: &'a Value,
        graph: BTreeMap<&'a str, Vec<&'a str>>,
    }

    impl<'a> Plan<'a> {
        pub(in crate::report_cache) fn new(targets: &'a Value) -> Result<Self> {
            let graph = targets
                .as_object()
                .ok_or("missing Report targets")?
                .iter()
                .map(|(name, row)| Ok((name.as_str(), Vec::<&str>::deserialize(&row["deps"])?)))
                .collect::<Result<_>>()?;
            Ok(Self { targets, graph })
        }

        pub(in crate::report_cache) fn generate(
            &self,
            available: &mut Value,
            missing: &Names,
            builder: &mut impl Builder,
        ) -> Result<Names> {
            let mut scopes = BTreeMap::new();
            for name in missing {
                let direct = Vec::<&str>::deserialize(&self.targets[name]["report_inputs"])?;
                let dependencies =
                    closure(&self.graph, direct.clone()).ok_or("unknown Report input")?;
                let scope = Scope {
                    direct,
                    dependencies: dependencies.into_iter().collect(),
                };
                if scope.ready(available, None) {
                    scopes.insert(name.as_str(), scope);
                }
            }
            let ready: Vec<_> = scopes.keys().copied().collect();
            if ready.is_empty() {
                return Ok(Names::new());
            }
            let mut stage = Preparation {
                scopes,
                available,
                builder,
            };
            stage
                .builder
                .prepare(&stage.union(&ready, |s| &s.dependencies), ready.len())?;
            let mut built = BTreeSet::new();
            // Preserve the original batch boundaries even if an earlier install
            // invalidated a cache ID used by several batches.
            for batch in ready.chunks(REPORTS_PER_BUILD) {
                let admitted: Vec<_> = batch
                    .iter()
                    .copied()
                    .filter(|n| stage.scopes[n].ready(stage.available, None))
                    .collect();
                generate_batch(&mut stage, &admitted, &mut built)
                    .ok_or("invalid Report batch size")??;
            }
            Ok(built.into_iter().map(str::to_owned).collect())
        }
    }
}

#[cfg(any(test, verus_keep_ghost))]
mod tests;
