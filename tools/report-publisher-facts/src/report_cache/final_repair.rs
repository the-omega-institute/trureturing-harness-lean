//! Adopt compiler prerequisites rejected by the final Report worker.
//! Only the caller that holds the checkout guard can request a replacement.
use std::collections::BTreeSet;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// A repair is an alternative to returning the first missing prerequisite.
// A failed adoption never consumes the owner or authorizes a second attempt.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires vstd::laws_cmp::obeys_cmp::<String>(), adopt.requires(()),
    ensures
        (result == Ok::<bool,E>(false)) <==> old(seen)@.contains(owner),
        result == Ok::<bool,E>(true) ==> !old(seen)@.contains(owner)
            && adopt.ensures((), Ok(())) && seen@ == old(seen)@.insert(owner),
        result != Ok::<bool,E>(true) ==> seen@ == old(seen)@,
        result is Err ==> !old(seen)@.contains(owner) && adopt.ensures((), Err(result->Err_0)),
))]
pub(crate) fn once<E>(
    seen: &mut BTreeSet<String>,
    owner: String,
    adopt: impl FnOnce() -> Result<(), E>,
) -> Result<bool, E> {
    if seen.contains(&owner) {
        return Ok(false);
    }
    adopt()?;
    seen.insert(owner);
    Ok(true)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{adopt, module, select};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::BTreeSet;
    use crate::compiler_install::runtime::{add_overlays, clean_path, Module};
    use crate::compiler_paths::runtime::declared_paths;
    use crate::report_cache::catalog_checkout::Sources;
    use crate::report_pair::runtime::CompilerIndex;
    use rustix::fs::{linkat, openat, renameat, statat, AtFlags, FileType, Mode, OFlags};
    use rustix::io::Errno;
    use serde_json::{json, Value};
    use std::{collections::BTreeMap, fs::File, io, os::unix::fs::MetadataExt, path::Path};

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    type Names = BTreeSet<String>;

    // Keep ineligible keys in the requested set. They must still count as
    // missing if the clean restore only returned their eligible siblings.
    pub(crate) fn select(
        missing: &str,
        required: &Names,
        index: &CompilerIndex,
    ) -> Option<(String, Names)> {
        let owner = &index.targets.get(missing)?.shard;
        let row = index.shards.get(owner)?;
        let mut observed = Names::new();
        let members = row
            .members
            .iter()
            .filter(|n| observed.insert((*n).clone()))
            .map(|n| {
                let needed = required.contains(n);
                let same = needed && index.targets.get(n).is_some_and(|t| t.shard == *owner);
                (n.clone(), needed, same)
            })
            .collect();
        let selected = crate::archives::repair_selection(missing.to_owned(), members)?;
        Some((owner.clone(), selected.into_iter().collect()))
    }

    pub(crate) fn module(sources: &Sources, name: &str) -> Result<Value> {
        let source = sources.get(name).ok_or("missing compiler worker module")?;
        let mut fields = source.layout.clone();
        fields.insert("source".into(), json!(source.source));
        let module: Module = serde_json::from_value(Value::Object(fields))?;
        module.check()?;
        Ok(json!(module))
    }

    // The previous layout may have optional outputs absent from the
    // selected archive. Keep these names in the displacement set only.
    fn layout(name: &str, module: &Value, paths: &Names) -> Result<(Names, Names)> {
        let mut allowed = declared_paths(name, module, false, false)?;
        // Every verified build variant has a trace. A conditional archive
        // that omitted all extra builds has only the primary trace set.
        // Only that layout can contribute additional plugin output names.
        if module["conditional_backends"] == true
            && module["plugin_input"] == true
            && module["extra_builds"]
                .as_array()
                .is_some_and(|v| !v.is_empty())
        {
            let mut plain = module.clone();
            plain["extra_builds"] = json!([]);
            let primary = declared_paths(name, &plain, false, false)?;
            if paths.is_subset(&primary) {
                allowed.extend(primary);
            }
        }
        if paths.is_empty() || !paths.is_subset(&allowed) {
            return Err("unexpected staged compiler paths".into());
        }
        let mut overlays = BTreeMap::new();
        add_overlays(&mut overlays, module, &json!(allowed))?;
        let mut incoming = paths.clone();
        for (target, source) in overlays {
            let target = target.to_str().ok_or("invalid shared output")?.to_owned();
            if !allowed.insert(target.clone()) {
                return Err("overlapping compiler repair paths".into());
            }
            if paths.contains(source.to_str().ok_or("invalid shared source")?) {
                incoming.insert(target);
            }
        }
        Ok((allowed, incoming))
    }

    fn directory(anchor: &File, path: &Path) -> Result<Option<File>> {
        let mut dir = anchor.try_clone()?;
        let flags = OFlags::RDONLY | OFlags::DIRECTORY | OFlags::NOFOLLOW | OFlags::CLOEXEC;
        for component in path {
            dir = match openat(&dir, component, flags, Mode::empty()) {
                Ok(fd) => File::from(fd),
                Err(Errno::NOENT) => return Ok(None),
                Err(e) => return Err(e.into()),
            };
        }
        Ok(Some(dir))
    }

    fn displace(build: &File, old: &File, relative: &Path, slot: &str) -> Result<Option<File>> {
        clean_path(relative)?;
        let Some(parent) = directory(
            build,
            relative.parent().ok_or("missing compiler directory")?,
        )?
        else {
            return Ok(None);
        };
        let leaf = relative.file_name().ok_or("missing compiler filename")?;
        match statat(&parent, leaf, AtFlags::SYMLINK_NOFOLLOW) {
            Err(Errno::NOENT) => return Ok(None),
            Err(e) => return Err(e.into()),
            Ok(st) if FileType::from_raw_mode(st.st_mode) != FileType::RegularFile => {
                return Err(
                    format!("unsafe local compiler prerequisite: {}", relative.display()).into(),
                );
            }
            Ok(_) => {}
        }
        renameat(&parent, leaf, old, slot)?;
        Ok(Some(parent))
    }

    fn check_build(build: &File, live: &Path) -> io::Result<()> {
        let expected = build.metadata()?;
        let actual = live.symlink_metadata()?;
        if !actual.is_dir() || (actual.dev(), actual.ino()) != (expected.dev(), expected.ino()) {
            return Err(io::Error::other(
                "compiler build directory changed during repair",
            ));
        }
        Ok(())
    }

    fn replace_member<'a>(
        build: &File,
        live: &Path,
        incoming: &Path,
        layout: &'a (Names, Names),
        checkpoint: &impl Fn() -> io::Result<()>,
    ) -> Result<Vec<&'a str>> {
        // Keep backups outside the incoming temporary tree. An unsuccessful
        // rollback must survive destruction of the clean stage.
        check_build(build, live)?;
        let backup = tempfile::tempdir_in(live.parent().ok_or("missing Lake directory")?)?;
        let old = File::open(backup.path())?;
        let mut displaced = Vec::new();
        let result = (|| -> Result<()> {
            for name in &layout.0 {
                checkpoint()?;
                let slot = displaced.len().to_string();
                let relative = Path::new(name);
                if let Some(parent) = displace(build, &old, relative, &slot)? {
                    displaced.push((name.as_str(), slot, parent));
                }
            }
            // Pin the original parent of every displaced file for this member.
            // Reject a directory move even if its replacement is a real directory.
            let check = || -> io::Result<()> {
                checkpoint()?;
                check_build(build, live)?;
                for (name, _, parent) in &displaced {
                    check_build(parent, &live.join(Path::new(name).parent().unwrap()))?;
                }
                Ok(())
            };
            check()?;
            // The scoped installer never overwrites a concurrent arrival and
            // removes only its own links in reverse order on interruption.
            crate::scoped_install::runtime::install_at(
                || Ok((build.try_clone()?.into(), None)),
                incoming,
                &layout.1,
                check,
            )?;
            Ok(())
        })();
        if let Err(error) = result {
            let mut failures = Vec::new();
            for (name, slot, parent) in displaced.into_iter().rev() {
                let relative = Path::new(name);
                let rollback = (|| -> Result<()> {
                    linkat(
                        &old,
                        slot.as_str(),
                        &parent,
                        relative.file_name().ok_or("missing compiler filename")?,
                        AtFlags::empty(),
                    )?;
                    Ok(())
                })();
                if let Err(reason) = rollback {
                    failures.push(format!("{} from slot {slot}: {reason}", relative.display()));
                }
            }
            if !failures.is_empty() {
                let reason = failures.join(", ");
                let retained = backup.keep();
                return Err(format!(
                    "{error}, rollback failed: {reason}, backups retained at {}",
                    retained.display()
                )
                .into());
            }
            return Err(error);
        }
        backup.close()?;
        Ok(displaced.into_iter().map(|(name, _, _)| name).collect())
    }

    pub(crate) fn adopt(
        guard: &File,
        live: &Path,
        incoming: &Path,
        sources: &Sources,
        verified: &BTreeMap<String, Names>,
        checkpoint: impl Fn() -> io::Result<()>,
        mut installed: impl FnMut(&str, &[&str]),
    ) -> Result<()> {
        let build = directory(guard, Path::new(".lake/build"))?.ok_or("missing compiler build")?;
        let stage = File::open(incoming)?;
        let mut members = Vec::new();
        let mut claimed = Names::new();
        for (name, paths) in verified {
            let selection = layout(name, &module(sources, name)?, paths)?;
            for path in &selection.0 {
                clean_path(Path::new(path))?;
                if !claimed.insert(path.clone()) {
                    return Err("overlapping compiler repair members".into());
                }
            }
            for path in &selection.1 {
                let path = Path::new(path);
                let parent = directory(&stage, path.parent().ok_or("invalid incoming path")?)?
                    .ok_or("missing incoming parent")?;
                let meta = statat(
                    &parent,
                    path.file_name().ok_or("invalid incoming name")?,
                    AtFlags::SYMLINK_NOFOLLOW,
                )?;
                if FileType::from_raw_mode(meta.st_mode) != FileType::RegularFile {
                    return Err("invalid staged compiler file".into());
                }
            }
            members.push((name, selection));
        }
        for (name, item) in members {
            let displaced = replace_member(&build, live, incoming, &item, &checkpoint)?;
            installed(name, &displaced);
        }
        Ok(())
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use std::{cell::Cell, fs, os::unix::fs::symlink, path::PathBuf};

        #[test]
        fn repair_requires_the_failed_member_and_keeps_mismatched_siblings() -> Result<()> {
            let index = serde_json::from_value(json!({
                "schema":"lean-module-shards-v1","kind":"compiler","source":"x","version":"v","mathlib":"m",
                "targets":{"A":{"key":"old","shard":"G"},"B":{"key":"new","shard":"G"},"C":{"key":"sibling","shard":"S"}},
                "shards":{"G":{"key":"K","members":["B","C","A","B","D"]},"S":{"key":"other","members":["X"]}}
            }))?;
            let required = Names::from(["A".into(), "B".into(), "C".into()]);
            assert_eq!(
                select("B", &required, &index),
                Some(("G".into(), Names::from(["A".into(), "B".into()])))
            );
            assert!(select("C", &required, &index).is_none());
            assert!(select("B", &Names::from(["A".into()]), &index).is_none());
            assert!(select("D", &required, &index).is_none());
            Ok(())
        }

        #[test]
        fn only_success_consumes_the_physical_owner() {
            let mut seen = Names::new();
            assert_eq!(
                super::super::once(&mut seen, "owner".into(), || Err("stop")),
                Err("stop")
            );
            assert!(seen.is_empty());
            assert_eq!(
                super::super::once(&mut seen, "owner".into(), || Ok::<_, ()>(())),
                Ok(true)
            );
            assert_eq!(
                super::super::once::<()>(&mut seen, "owner".into(), || panic!("repeat")),
                Ok(false)
            );
        }

        fn save(root: &Path, path: &str, data: &str) -> io::Result<PathBuf> {
            let file = root.join(path);
            fs::create_dir_all(file.parent().unwrap())?;
            fs::write(&file, data)?;
            Ok(file)
        }

        #[test]
        fn conflicts_replace_only_verified_members_and_rollback_one_at_a_time() -> Result<()> {
            let sources = serde_json::from_value(json!({
                "A":{"source":"A.lean","package":"p","build":".","extra_builds":[],"conditional_backends":false,"shared_builds":[],"plugin_input":false},
                "B":{"source":"B.lean","package":"p","build":".","extra_builds":[],"conditional_backends":false,"shared_builds":["shared"],"plugin_input":false}
            }))?;
            let a = "lib/lean/A.olean";
            let b = "lib/lean/B.olean";
            let overlay = "shared/lib/lean/B.olean";
            let inventory = BTreeMap::from([
                ("A".into(), Names::from([a.into()])),
                ("B".into(), Names::from([b.into()])),
            ]);
            for mode in [
                "ok",
                "incomplete",
                "interrupt",
                "symlink",
                "rollback-blocked",
            ] {
                let root = tempfile::tempdir()?;
                let guard = crate::report_cache::final_outputs::lock(root.path())?;
                let live = root.path().join(".lake/build");
                let stage = root.path().join("clean");
                let kept = save(&live, "unrelated", "keep")?;
                let first = save(&live, a, "old-a")?;
                let second = save(&live, b, "old-b")?;
                let extra = save(&live, "ir/B.bc", "stale")?;
                let old_copy = save(&live, overlay, "old-overlay")?;
                save(&stage, a, "new-a")?;
                save(&stage, b, "new-b")?;
                if mode != "incomplete" {
                    save(&stage, overlay, "new-b")?;
                }
                if mode == "symlink" {
                    fs::remove_file(&second)?;
                    symlink(&kept, &second)?;
                }
                let interrupted = Cell::new(false);
                let mut receipts = Vec::new();
                let result = adopt(
                    &guard,
                    &live,
                    &stage,
                    &sources,
                    &inventory,
                    || {
                        if matches!(mode, "interrupt" | "rollback-blocked")
                            && fs::read(&second).is_ok_and(|v| v == b"new-b")
                        {
                            interrupted.set(true);
                            if mode == "rollback-blocked" {
                                fs::remove_file(&second)?;
                                fs::write(&second, "concurrent")?;
                            }
                            return Err(io::ErrorKind::Interrupted.into());
                        }
                        Ok(())
                    },
                    |member, displaced| {
                        receipts.push((
                            member.to_owned(),
                            displaced.len(),
                            displaced[0].to_owned(),
                        ));
                    },
                );
                let mut expected = Vec::new();
                if mode != "incomplete" {
                    expected.push(("A".to_owned(), 1, a.to_owned()));
                }
                if mode == "ok" {
                    expected.push(("B".to_owned(), 3, "ir/B.bc".to_owned()));
                }
                assert_eq!(receipts, expected, "{mode}");
                assert_eq!(fs::read(kept)?, b"keep");
                assert_eq!(result.is_ok(), mode == "ok");
                assert_eq!(
                    interrupted.get(),
                    matches!(mode, "interrupt" | "rollback-blocked")
                );
                if mode == "incomplete" {
                    assert_eq!(fs::read(first)?, b"old-a");
                } else {
                    assert_eq!(fs::read(first)?, b"new-a");
                }
                match mode {
                    "ok" => {
                        assert_eq!(fs::read(second)?, b"new-b");
                        assert_eq!(fs::read(old_copy)?, b"new-b");
                        assert!(!extra.exists());
                        continue;
                    }
                    "rollback-blocked" => {
                        assert_eq!(fs::read(second)?, b"concurrent");
                        let error = result.unwrap_err().to_string();
                        let (_, backup) = error.rsplit_once("backups retained at ").unwrap();
                        assert!(fs::read_dir(backup)?
                            .any(|entry| fs::read(entry.unwrap().path())
                                .is_ok_and(|v| v == b"old-b")));
                    }
                    "symlink" => assert!(second.is_symlink()),
                    _ => assert_eq!(fs::read(second)?, b"old-b"),
                }
                assert_eq!(fs::read(extra)?, b"stale");
                assert_eq!(fs::read(old_copy)?, b"old-overlay");
            }
            Ok(())
        }

        #[test]
        fn replacing_a_directory_cannot_redirect_links_or_rollback() -> Result<()> {
            for nested in [false, true] {
                let root = tempfile::tempdir()?;
                let live = root.path().join("build");
                let stage = root.path().join("stage");
                let parked = root.path().join("original");
                let name = "lib/lean/A.olean";
                let file = save(&live, name, "old")?;
                save(&stage, name, "new")?;
                let build = File::open(&live)?;
                let paths = Names::from([name.to_owned()]);
                let layout = (paths.clone(), paths);
                let changed = Cell::new(false);
                let result = replace_member(&build, &live, &stage, &layout, &|| {
                    if !changed.get() && fs::read(&file).is_ok_and(|v| v == b"new") {
                        let moved = if nested {
                            live.join("lib/lean")
                        } else {
                            live.clone()
                        };
                        fs::rename(&moved, &parked)?;
                        save(&moved, "unrelated", "keep")?;
                        changed.set(true);
                    }
                    Ok(())
                });
                assert!(changed.get());
                assert!(result
                    .unwrap_err()
                    .to_string()
                    .contains("build directory changed"));
                let original = if nested { "A.olean" } else { name };
                let current = if nested {
                    live.join("lib/lean")
                } else {
                    live.clone()
                };
                assert_eq!(fs::read(parked.join(original))?, b"old");
                assert_eq!(fs::read(current.join("unrelated"))?, b"keep");
                assert!(!file.exists());
            }
            Ok(())
        }

        #[test]
        fn only_the_local_plugin_paths_enter_the_journal() -> Result<()> {
            let plugin = "OmegaChecks.InitCompiler";
            let host = format!(
                "lib/{}trureturing_OmegaChecks_InitCompiler.{}",
                std::env::consts::DLL_PREFIX,
                std::env::consts::DLL_EXTENSION
            );
            let m = json!({"build":".","extra_builds":[],"plugin_input":true,"shared_builds":[]});
            let paths = Names::from([host.clone()]);
            let (all, incoming) = layout(plugin, &m, &paths)?;
            assert_eq!(incoming, paths);
            assert!(all.contains(&format!("{host}.trace")));
            assert!(!all.contains("lean-inspector/modules/OmegaChecks.InitCompiler.zip"));
            let conditional = json!({"build":".","extra_builds":["strict"],"plugin_input":true,"shared_builds":[],"conditional_backends":true});
            let primary = "lib/lean/OmegaChecks/InitCompiler.trace";
            let variant = format!("strict/{primary}");
            let mut files = Names::from([primary.into(), variant.clone()]);
            assert!(!layout(plugin, &conditional, &files)?.0.contains(&host));
            files.insert(host.clone());
            assert!(layout(plugin, &conditional, &files).is_err());
            files.remove(&variant);
            assert!(layout(plugin, &conditional, &files)?.0.contains(&host));
            let extra = json!({"build":".","extra_builds":["strict"],"shared_builds":[],"conditional_backends":true});
            let (all, _) = layout("A", &extra, &Names::from(["lib/lean/A.olean".into()]))?;
            assert!(all.contains("strict/ir/A.bc"));
            Ok(())
        }
    }
}
