//! Discover addressed publications on the protected dev first-parent chain.
use crate::publication_policy::equal_bytes;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// A peeled advertisement means the root is annotated, even when the peeled
// commit matches the name. Check every root of the requested kind before I/O
// on any candidate index.
#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid <==> (tag@ == plain@ && advertised@ == claimed@),
))]
fn direct_source(tag: &[u8], plain: &[u8], advertised: &[u8], claimed: &[u8]) -> bool {
    equal_bytes(tag, plain) && equal_bytes(advertised, claimed)
}

// Other merge parents can still be shallow after the first parent reaches
// its root. Only a shallow tail permits another fetch.
#[cfg_attr(verus_keep_ghost, verus_spec(next => ensures
    match next {
        Ok(None) => !shallow_tail,
        Ok(Some(n)) => shallow_tail && n == depth * 2,
        Err(()) => shallow_tail && depth > u64::MAX / 2,
    },
))]
fn next_depth(depth: u64, shallow_tail: bool) -> Result<Option<u64>, ()> {
    if !shallow_tail {
        return Ok(None);
    }
    if depth > u64::MAX / 2 {
        return Err(());
    }
    Ok(Some(depth * 2))
}

// Probe in first-parent order. Return the exact observation that selected
// the tag, and never skip an earlier failure to select an older publication.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires forall|i: int| 0 <= i < tags.len() ==> #[trigger] read.requires((tags@[i],)),
    ensures match result {
        Ok(None) => forall|i: int| 0 <= i < tags.len() ==>
            #[trigger] read.ensures((tags@[i],), Ok(None)),
        Ok(Some((tag, data))) => read.ensures((tag,), Ok(Some(data))) &&
            exists|i: int| 0 <= i < tags.len() && #[trigger] tags@[i] == tag &&
                (forall|j: int| 0 <= j < i ==> #[trigger] read.ensures((tags@[j],), Ok(None))),
        Err(e) => exists|i: int| 0 <= i < tags.len() &&
            #[trigger] read.ensures((tags@[i],), Err(e)) &&
                (forall|j: int| 0 <= j < i ==> #[trigger] read.ensures((tags@[j],), Ok(None))),
    },
))]
fn first<T: Copy, V, E>(
    tags: &[T],
    read: impl Fn(T) -> Result<Option<V>, E>,
) -> Result<Option<(T, V)>, E> {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= tags.len(),
            forall|j: int| 0 <= j < tags.len() ==> #[trigger] read.requires((tags@[j],)),
            forall|j: int| 0 <= j < i ==> #[trigger] read.ensures((tags@[j],), Ok(None)),
        decreases tags.len() - i,
    ))]
    while i < tags.len() {
        let tag = tags[i];
        if let Some(data) = read(tag)? {
            return Ok(Some((tag, data)));
        }
        i += 1;
    }
    Ok(None)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::latest;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{direct_source, first, next_depth};
    use crate::operation_budget::output_until;
    use crate::publication_policy::{addressed_tag, commit_id};
    use crate::report_cache::evidence::Result;
    use crate::report_cache::transport::REPORT_RELEASE_REPO;
    use std::{collections::BTreeMap, fs, process::Command, time::Instant};

    fn publications(refs: &str, compiler: bool) -> Result<BTreeMap<&str, &str>> {
        let mut tags = BTreeMap::new();
        for line in refs.lines() {
            let Some((target, name)) = line.split_once('\t') else {
                continue;
            };
            let Some(tag) = name.strip_prefix("refs/tags/") else {
                continue;
            };
            let plain = tag.strip_suffix("^{}").unwrap_or(tag);
            let Some(source) = plain
                .strip_prefix("lean-modules-")
                .and_then(|s| s.get(..40))
            else {
                continue;
            };
            if !addressed_tag(plain.as_bytes(), source.as_bytes(), !compiler) {
                continue;
            }
            if !direct_source(
                tag.as_bytes(),
                plain.as_bytes(),
                target.as_bytes(),
                source.as_bytes(),
            ) {
                return Err("module tag differs from its claimed source".into());
            }
            tags.insert(source, plain);
        }
        Ok(tags)
    }

    pub(crate) fn latest<V>(
        compiler: bool,
        deadline: Instant,
        tip: impl FnMut() -> Result<String>,
        accepted: impl Fn(&str) -> Result<Option<V>>,
    ) -> Result<Option<(String, V)>> {
        discover(compiler, tip, accepted, |command| {
            let output = output_until(command, deadline)?;
            if !output.status.success() {
                if let Some(signal) = crate::observation::read_signal(&output.stderr) {
                    return Err(crate::report_cache::transport::Failure::invalid(signal).into());
                }
                return Err(
                    format!("module history Git command failed ({})", output.status).into(),
                );
            }
            Ok(String::from_utf8(output.stdout)?)
        })
    }

    fn discover<V>(
        compiler: bool,
        mut tip: impl FnMut() -> Result<String>,
        accepted: impl Fn(&str) -> Result<Option<V>>,
        mut run: impl FnMut(&mut Command) -> Result<String>,
    ) -> Result<Option<(String, V)>> {
        let history = tempfile::tempdir()?;
        let mut git = |args: &[&str]| {
            run(Command::new("git")
                .current_dir(history.path())
                .env_remove("GIT_DIR")
                .env_remove("GIT_WORK_TREE")
                .args(args))
        };
        let endpoint = format!("https://github.com/{REPORT_RELEASE_REPO}.git");
        let refs = git(&[
            "-c",
            "protocol.version=2",
            "ls-remote",
            "--tags",
            &endpoint,
            "refs/tags/lean-modules-*",
        ])?;
        let mut tags = publications(&refs, compiler)?;
        if tags.is_empty() {
            return Ok(None);
        }
        let tip = tip()?;
        if !commit_id(tip.as_bytes()) {
            return Err("invalid protected dev tip".into());
        }
        git(&["init", "--bare", "--quiet"])?;
        let mut depth = 128;
        loop {
            git(&[
                "fetch",
                "--quiet",
                "--no-tags",
                "--filter=tree:0",
                &format!("--depth={depth}"),
                &endpoint,
                &tip,
            ])?;
            let parents = git(&["rev-list", "--first-parent", &tip])?;
            let mut chain = parents.lines().peekable();
            if chain.peek().copied() != Some(tip.as_str()) {
                return Err("first-parent history does not start at protected dev".into());
            }
            let mut tail = tip.as_str();
            // Deeper fetches repeat the prefix. Probe each publication once.
            let mut ordered = Vec::new();
            for source in chain {
                tail = source;
                if let Some(tag) = tags.remove(source) {
                    ordered.push(tag);
                }
            }
            if let Some((tag, index)) = first(&ordered, &accepted)? {
                return Ok(Some((tag.to_owned(), index)));
            }
            if tags.is_empty() {
                return Ok(None);
            }
            let shallow = history.path().join("shallow");
            let at_boundary = shallow.try_exists()?
                && fs::read_to_string(shallow)?.lines().any(|sha| sha == tail);
            let Some(next) =
                next_depth(depth, at_boundary).map_err(|()| "history depth overflow")?
            else {
                return Ok(None);
            };
            depth = next;
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn failed_read_stops_before_older_tags_then_the_next_read_selects_the_exact_index() {
            let tags = ["draft", "active", "stale"];
            let fail = std::cell::Cell::new(true);
            let read = |tag| match tag {
                "draft" => Ok(None),
                "active" if fail.replace(false) => Err(503),
                "active" => Ok(Some(21)),
                _ => panic!("attempted an older publication"),
            };
            assert_eq!(first(&tags, &read), Err(503));
            assert_eq!(first(&tags, &read), Ok(Some(("active", 21))));
        }

        #[test]
        fn depth_overflow_only_matters_at_the_first_parent_boundary() {
            assert_eq!(next_depth(u64::MAX, false), Ok(None));
            assert_eq!(next_depth(u64::MAX / 2, true), Ok(Some(u64::MAX - 1)));
            assert_eq!(next_depth(u64::MAX / 2 + 1, true), Err(()));
        }

        #[test]
        fn validate_all_matching_roots_before_consulting_dev() -> Result<()> {
            let sha = "a".repeat(40);
            let other = "b".repeat(40);
            let root = format!("refs/tags/lean-modules-{sha}");
            for compiler in [true, false] {
                let suffix = if compiler { "" } else { "-report" };
                let wrong = if compiler { "-report" } else { "" };
                let refs = format!("{other}\t{root}{wrong}^{{}}\n{other}\t{root}{suffix}-part-2\n");
                assert_eq!(
                    discover::<()>(compiler, || panic!(), |_| panic!(), |_| Ok(refs.clone()))?,
                    None
                );
                let valid = format!("{sha}\t{root}{suffix}\n");
                for invalid in [
                    format!("{other}\t{root}{suffix}"),
                    format!("{sha}\t{root}{suffix}^{{}}"),
                ] {
                    assert!(discover::<()>(
                        compiler,
                        || panic!(),
                        |_| panic!(),
                        |_| Ok(format!("{valid}{invalid}"))
                    )
                    .is_err());
                }
            }
            Ok(())
        }

        #[test]
        fn deepen_from_one_tip_and_probe_only_new_first_parent_candidates() -> Result<()> {
            let [tip, newer, older, oldest, side] = ["a", "b", "c", "d", "e"].map(|c| c.repeat(40));
            for compiler in [true, false] {
                let suffix = if compiler { "" } else { "-report" };
                let tag = |sha: &str| format!("lean-modules-{sha}{suffix}");
                let refs = [&side, &oldest, &older, &newer]
                    .map(|sha| format!("{sha}\trefs/tags/{}", tag(sha)))
                    .join("\n");
                let calls = std::cell::RefCell::new(Vec::new());
                let mut step = 0;
                let found = discover::<()>(
                    compiler,
                    || Ok(tip.clone()),
                    |version| {
                        calls.borrow_mut().push(version.to_owned());
                        Ok((version == tag(&older)).then_some(()))
                    },
                    |command| {
                        step += 1;
                        let args = command
                            .get_args()
                            .map(|s| s.to_str().unwrap())
                            .collect::<Vec<_>>();
                        match step {
                            1 => {
                                assert_eq!(args[2..4], ["ls-remote", "--tags"]);
                                Ok(refs.clone())
                            }
                            2 => {
                                assert_eq!(args, ["init", "--bare", "--quiet"]);
                                Ok(String::new())
                            }
                            3 | 5 => {
                                assert_eq!(args[3], "--filter=tree:0");
                                assert_eq!(
                                    args[4],
                                    if step == 3 {
                                        "--depth=128"
                                    } else {
                                        "--depth=256"
                                    }
                                );
                                assert_eq!(args[6], tip.as_str());
                                Ok(String::new())
                            }
                            4 | 6 => {
                                assert_eq!(args, ["rev-list", "--first-parent", tip.as_str()]);
                                let shallow = command.get_current_dir().unwrap().join("shallow");
                                fs::write(shallow, format!("{side}\n{newer}\n"))?;
                                Ok(if step == 4 {
                                    format!("{tip}\n{newer}")
                                } else {
                                    format!("{tip}\n{newer}\n{older}\n{oldest}")
                                })
                            }
                            _ => panic!("unexpected history fetch"),
                        }
                    },
                )?;
                assert_eq!(found, Some((tag(&older), ())));
                assert_eq!(calls.into_inner(), [tag(&newer), tag(&older)]);
            }
            Ok(())
        }

        #[test]
        fn shallow_side_branch_does_not_deepen_a_complete_first_parent_chain() -> Result<()> {
            let [tip, side] = ["a", "b"].map(|c| c.repeat(40));
            let mut step = 0;
            let found = discover::<()>(
                true,
                || Ok(tip.clone()),
                |_| panic!("off-chain tag was considered"),
                |command| {
                    step += 1;
                    match step {
                        1 => Ok(format!("{side}\trefs/tags/lean-modules-{side}\n")),
                        2 | 3 => Ok(String::new()),
                        4 => {
                            let shallow = command.get_current_dir().unwrap().join("shallow");
                            fs::write(shallow, format!("{side}\n"))?;
                            Ok(format!("{tip}\n"))
                        }
                        _ => panic!("unexpected history fetch"),
                    }
                },
            )?;
            assert_eq!(found, None);
            assert_eq!(step, 4);
            Ok(())
        }
    }
}
