//! Exercise the issued install protocol with controlled external effects.
//! No invocation of the observer or real external commands in these tests.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(any(test, verus_keep_ghost))]
mod marker;
#[cfg(any(test, verus_keep_ghost))]
mod stage;

use crate::actions_stage::guard::invalidate_before_plan;

enum StageAccess {
    Empty,
    Acquire,
    Held,
}

#[cfg_attr(verus_keep_ghost, verus_spec(access => ensures
    (access is Empty) == (selected == 0),
    (access is Acquire) == (selected > 0 && complete),
    (access is Held) == (selected > 0 && !complete),
))]
fn stage_access(complete: bool, selected: usize) -> StageAccess {
    if crate::legacy_seed::install_readers(selected) == 0 {
        StageAccess::Empty
    } else if invalidate_before_plan(complete) {
        StageAccess::Held
    } else {
        StageAccess::Acquire
    }
}

#[cfg(test)]
const CONTEXT: &str = "\n\nDuring handling of the above exception, another exception occurred:\n\n";

#[cfg(test)]
type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

#[cfg(test)]
fn finish<T>(first: Result<T>, last: Result<()>) -> Result<T> {
    match (first, last) {
        (Err(a), Err(b)) => Err(format!("{a}{CONTEXT}{b}").into()),
        (Err(e), _) | (_, Err(e)) => Err(e),
        (Ok(value), Ok(())) => Ok(value),
    }
}

#[cfg(test)]
mod tests {
    use super::{StageAccess, invalidate_before_plan, stage_access};
    use crate::actions_identity::runtime::{file_error, install_guard};
    use crate::actions_index::runtime::{Plan, read_checked};
    use crate::actions_stage::guard;
    use crate::legacy_seed::runtime::{Fields, PlanInputs, decide_install};
    use serde_json::{Value, json};
    use std::collections::BTreeSet;
    use std::fs;
    use std::io::ErrorKind;
    use std::path::{Path, PathBuf};

    use super::Result;
    const MARKER: &str = "build/lean-cache/shards/resumed.json";

    #[derive(Debug)]
    struct ControllerError(Box<dyn std::error::Error>);

    impl std::fmt::Display for ControllerError {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            std::fmt::Display::fmt(&self.0, f)
        }
    }

    impl std::error::Error for ControllerError {}

    struct Request<'a> {
        root: &'a Path,
        home: &'a Path,
        index: &'a Path,
        complete: bool,
        strict: bool,
        semantics: guard::Resolve,
    }

    impl Request<'_> {
        // The caller has read targets and registered the resolved workspace.
        // Keep index validation separate from plan decoding, including wire errors.
        fn run<Cleanup: FnOnce() -> Result<()>>(
            &self,
            binding: impl FnOnce() -> Result<Value>,
            scope: impl FnOnce() -> Result<Option<BTreeSet<String>>>,
            observe: impl FnOnce(&Fields<String>) -> Result<Fields<Option<String>>>,
            finish_stage: impl FnOnce(bool) -> Result<Value>,
            begin_stage: impl FnOnce() -> Result<Cleanup>,
            refresh_owner_and_write: impl FnOnce(&Path, &Value) -> Result<()>,
        ) -> Result<(Value, Value)> {
            self.execute(
                binding,
                scope,
                || Ok(((), begin_stage()?)),
                |_, selected, _, _| observe(selected),
                |_, commit| finish_stage(commit),
                refresh_owner_and_write,
            )
        }

        fn execute<S, Cleanup: FnOnce() -> Result<()>>(
            &self,
            binding: impl FnOnce() -> Result<Value>,
            scope: impl FnOnce() -> Result<Option<BTreeSet<String>>>,
            begin: impl FnOnce() -> Result<(S, Cleanup)>,
            observe: impl FnOnce(
                &mut S,
                &Fields<String>,
                &Value,
                bool,
            ) -> Result<Fields<Option<String>>>,
            finish: impl FnOnce(S, bool) -> Result<Value>,
            refresh_owner_and_write: impl FnOnce(&Path, &Value) -> Result<()>,
        ) -> Result<(Value, Value)> {
            let _shared = install_guard(self.root)?;
            self.execute_guarded(
                binding()?,
                scope,
                begin,
                observe,
                finish,
                refresh_owner_and_write,
            )
        }

        fn execute_guarded<S, Cleanup: FnOnce() -> Result<()>>(
            &self,
            binding: Value,
            scope: impl FnOnce() -> Result<Option<BTreeSet<String>>>,
            begin: impl FnOnce() -> Result<(S, Cleanup)>,
            observe: impl FnOnce(
                &mut S,
                &Fields<String>,
                &Value,
                bool,
            ) -> Result<Fields<Option<String>>>,
            finish: impl FnOnce(S, bool) -> Result<Value>,
            refresh_owner_and_write: impl FnOnce(&Path, &Value) -> Result<()>,
        ) -> Result<(Value, Value)> {
            let state = if self.complete { "complete" } else { "resume" };
            let mut record = read_checked(
                self.index,
                &binding,
                state,
                self.semantics.is_file(self.index)?,
            )?;
            let marker = self.root.join(MARKER);
            let _continuation = if invalidate_before_plan(self.complete) {
                let writer = guard::acquire(self.root, self.home, self.semantics)?;
                match fs::remove_file(&marker) {
                    Ok(()) => (),
                    Err(e) if e.kind() == ErrorKind::NotFound => (),
                    Err(e) => return Err(file_error(marker.as_os_str(), e).into()),
                }
                Some(writer)
            } else {
                None
            };
            let scope = scope()?;
            let scoped = scope.is_some();
            let (required, quoted) = record.take_required();
            let plan: PlanInputs = match record.plan(scope)? {
                Plan::Values(value) => serde_json::from_value(value)?,
                Plan::Wire(wire) => {
                    // The controller decodes the whole exchange first. A bare plan
                    // would omit the eight-byte prefix from the diagnostic column.
                    let request =
                        format!(r#"{{"plan":{wire},"require_complete":{}}}"#, self.strict);
                    let mut message = crate::observer_io::receive(&mut request.as_bytes())
                        .map_err(ControllerError)?;
                    serde_json::from_value(message["plan"].take())?
                }
            };
            let selected = plan.select();
            let (decision, timing) = match stage_access(self.complete, selected.len()) {
                StageAccess::Empty => {
                    let decision = decide_install(
                        &selected,
                        &Fields::new(),
                        self.strict,
                        self.complete,
                        scoped,
                    )?;
                    (decision, json!({"extract_seconds":0, "install_seconds":0}))
                }
                access => {
                    let _snapshot = match access {
                        StageAccess::Acquire => {
                            Some(guard::acquire(self.root, self.home, self.semantics)?)
                        }
                        _ => None,
                    };
                    // Registration, build checks and directory creation can fail
                    // before the installer owns any temporary state.
                    let (mut private, cleanup) = begin()?;
                    let result = (|| -> Result<_> {
                        let verified = observe(&mut private, &selected, &required, quoted)?;
                        let decision = decide_install(
                            &selected,
                            &verified,
                            self.strict,
                            self.complete,
                            scoped,
                        )?;
                        let timing = finish(private, decision.outcome.commit)?;
                        Ok((decision, timing))
                    })();
                    // TemporaryDirectory exits before marker publication and lock release.
                    // Keep the primary error if cleanup also fails.
                    super::finish(result, cleanup())?
                }
            };
            if decision.outcome.write_marker {
                refresh_owner_and_write(&marker, &binding)?;
            }
            Ok(decision.finish(timing))
        }
    }

    // Use a real index and both filesystem locks. External observations and
    // product writes are controlled independently of the decision under test.
    struct Fixture {
        _process: std::sync::RwLockReadGuard<'static, ()>,
        root: PathBuf,
        home: PathBuf,
        marker: PathBuf,
        index: PathBuf,
        tools: PathBuf,
        binding: Value,
    }

    impl Fixture {
        fn new(complete: bool) -> Result<Self> {
            let path = std::env::temp_dir().join(uuid::Uuid::new_v4().to_string());
            fs::create_dir(&path)?;
            let root = path.canonicalize()?;
            let f = Self {
                _process: crate::TEST_PROCESS.read().unwrap(),
                home: root.join("home"),
                marker: root.join(MARKER),
                index: root.join("index"),
                tools: root.join("build/tools-releases/install.lock"),
                binding: json!({"config":"c","execution":"e"}),
                root,
            };
            fs::create_dir_all(f.marker.parent().unwrap())?;
            fs::write(&f.marker, "stale")?;
            fs::create_dir(f.root.join("Meta"))?;
            fs::write(f.root.join("Meta/tools-release.json"), "{}")?;
            let key = "4048a291cf3657f0dead80002fe3461cda7ac52f5a88cc6e7fa739f29c6b2d69";
            let state = if complete { "complete" } else { "resume" };
            let required = if complete {
                json!({(key):["lib/A.olean"]})
            } else {
                json!({})
            };
            let record = json!({
                "state": state, "binding": f.binding,
                "owner":{"commit":"a".repeat(40),"ref":"refs/heads/dev","run":"21","attempt":"1"},
                "layout":{(key):[["D5.Thing"]]}, "entries":{(key):"b".repeat(64)},
                "fingerprints":{(key):"c".repeat(64)}, "sources":{"D5.Thing":"d".repeat(64)},
                "required":required
            });
            fs::write(&f.index, serde_json::to_vec(&record)?)?;
            Ok(f)
        }

        fn request(&self, complete: bool) -> Request<'_> {
            Request {
                root: &self.root,
                home: &self.home,
                index: &self.index,
                complete,
                strict: false,
                semantics: guard::Resolve::Python314,
            }
        }

        fn shared(&self) -> Result<()> {
            let peer = fs::File::open(&self.tools)?;
            assert!(matches!(peer.try_lock(), Err(fs::TryLockError::WouldBlock)));
            peer.try_lock_shared()?;
            Ok(())
        }

        fn held(&self) -> Result<()> {
            self.shared()?;
            let e = guard::acquire(&self.root, &self.home, guard::Resolve::Python314).unwrap_err();
            assert!(e.to_string().starts_with("BlockingIOError:"));
            Ok(())
        }

        fn released(&self) -> Result<()> {
            fs::File::open(&self.tools)?.try_lock()?;
            drop(guard::acquire(
                &self.root,
                &self.home,
                guard::Resolve::Python314,
            )?);
            Ok(())
        }
    }

    impl Drop for Fixture {
        fn drop(&mut self) {
            fs::remove_dir_all(&self.root).unwrap();
        }
    }

    fn no_stage() -> Result<fn() -> Result<()>> {
        panic!("no private stage")
    }

    #[test]
    fn zero_readers_still_decide_without_staging() -> Result<()> {
        for complete in [false, true] {
            let f = Fixture::new(complete)?;
            let marker = f.marker.with_file_name("original");
            fs::rename(&f.marker, &marker)?;
            std::os::unix::fs::symlink(&marker, &f.marker)?;
            let (result, receipt) = f.request(complete).run(
                || {
                    f.shared()?;
                    Ok(f.binding.clone())
                },
                || {
                    if complete {
                        assert!(!f.home.exists());
                        assert!(f.marker.is_symlink());
                    } else {
                        f.held()?;
                        assert!(!f.marker.is_symlink());
                    }
                    Ok(Some(BTreeSet::new()))
                },
                |_| panic!("empty selection entered staging"),
                |_| panic!("no staging to finish"),
                no_stage,
                |_, _| panic!("no products to publish"),
            )?;
            assert_eq!(
                result,
                json!({"available":0,"requested":0,"missing":[],"complete":false})
            );
            assert_eq!(receipt["extract_seconds"], 0);
            assert_eq!(receipt["install_seconds"], 0);
            assert_eq!(f.home.exists(), !complete);
            assert_eq!(f.marker.is_symlink(), complete);
            assert_eq!(fs::read(&marker)?, b"stale");
            f.released()?;
        }
        Ok(())
    }

    #[test]
    fn contention_respects_index_and_scope_precedence() -> Result<()> {
        for complete in [false, true] {
            let f = Fixture::new(complete)?;
            let request = f.request(complete);
            let peer = guard::acquire(&f.root, &f.home, guard::Resolve::Python314)?;
            let probe = |scope| {
                request.run(
                    || Ok(f.binding.clone()),
                    scope,
                    |_| panic!("busy writer"),
                    |_| unreachable!(),
                    no_stage,
                    |_, _| unreachable!(),
                )
            };
            let valid = fs::read(&f.index)?;
            fs::remove_file(&f.index)?;
            let all = || Ok(None);
            assert_eq!(
                probe(all).unwrap_err().to_string(),
                "ValueError: Actions shard index missing"
            );
            let exclusive = fs::File::open(&f.tools)?;
            exclusive.try_lock()?;
            assert!(
                probe(all)
                    .unwrap_err()
                    .to_string()
                    .ends_with("OSError: tools installation guard is busy")
            );
            drop(exclusive);
            fs::write(&f.index, b"{}")?;
            assert!(
                probe(all)
                    .unwrap_err()
                    .to_string()
                    .starts_with("ValueError:")
            );
            fs::write(&f.index, valid)?;
            let e = probe(all).unwrap_err().to_string();
            assert!(e.starts_with("BlockingIOError:"), "{e}");
            let empty = request.run(
                || Ok(f.binding.clone()),
                || Ok(Some(BTreeSet::new())),
                |_| unreachable!(),
                |_| unreachable!(),
                no_stage,
                |_, _| unreachable!(),
            );
            assert_eq!(empty.is_ok(), complete);
            let fail_plan = || {
                request
                    .run(
                        || Ok(f.binding.clone()),
                        || Err("scope".into()),
                        |_| unreachable!(),
                        |_| unreachable!(),
                        no_stage,
                        |_, _| unreachable!(),
                    )
                    .unwrap_err()
                    .to_string()
            };
            assert_eq!(fail_plan(), if complete { "scope" } else { &e });
            assert_eq!(fs::read(&f.marker)?, b"stale");
            drop(peer);
            assert_eq!(fail_plan(), "scope");
            assert_eq!(f.marker.exists(), complete);
            f.released()?;
        }
        Ok(())
    }

    #[test]
    fn complete_waits_for_selection_and_locks_workspace_even_for_preparation() -> Result<()> {
        let f = Fixture::new(true)?;
        let native = f.root.join("preparation/native");
        fs::create_dir_all(&native)?;
        let _other = guard::acquire(&native, &f.home, guard::Resolve::Python314)?;
        let (result, _) = f.request(true).run(
            || Ok(f.binding.clone()),
            || {
                f.shared()?;
                drop(guard::acquire(&f.root, &f.home, guard::Resolve::Python314)?);
                Ok(None)
            },
            |selected| {
                f.held()?;
                Ok(selected
                    .iter()
                    .map(|(k, v)| (k.clone(), Some(v.clone())))
                    .collect())
            },
            |commit| {
                f.held()?;
                assert!(commit);
                fs::write(native.join("product"), "installed")?;
                Ok(json!({"extract_seconds":0.5,"install_seconds":0.125}))
            },
            || {
                f.held()?;
                Ok(|| f.held())
            },
            |_, _| panic!("complete published a marker"),
        )?;
        assert_eq!(result["complete"], true);
        assert_eq!(fs::read(native.join("product"))?, b"installed");
        assert_eq!(fs::read(&f.marker)?, b"stale");
        f.released()
    }

    #[test]
    fn missing_payloads_still_stage_but_never_publish() -> Result<()> {
        use crate::actions_stage::runtime::{Stage, observe_batch};
        let f = Fixture::new(false)?;
        for strict in [false, true] {
            fs::write(&f.marker, "stale")?;
            let mut request = f.request(false);
            request.strict = strict;
            let (result, receipt) = request.run(
                || Ok(f.binding.clone()),
                || Ok(None),
                |selected| {
                    f.held()?;
                    assert!(!f.marker.exists());
                    let stage = Stage {
                        workspace: &f.root,
                        preparation: None,
                        unpacked: &f.root.join("private"),
                        registrations: &[],
                        required: &json!({}),
                        quoted: false,
                        continuation: true,
                        semantics: request.semantics,
                    };
                    Ok(observe_batch(&stage, selected)?.verified)
                },
                |commit| {
                    f.held()?;
                    assert_eq!(commit, !strict);
                    Ok(json!({"extract_seconds":0.5,"install_seconds":0.125}))
                },
                || {
                    f.held()?;
                    Ok(|| f.held())
                },
                |_, _| panic!("missing payload published a marker"),
            )?;
            assert_eq!(
                result,
                json!({"complete":false,"available":0,"missing":["b".repeat(64)],"requested":1})
            );
            assert_eq!(receipt["extract_seconds"], 0.5);
            assert!(!f.marker.exists());
            f.released()?;
        }
        Ok(())
    }

    #[test]
    fn marker_directory_blocks_scope_and_the_same_request_recovers() -> Result<()> {
        let f = Fixture::new(false)?;
        fs::remove_file(&f.marker)?;
        fs::create_dir(&f.marker)?;
        let probe = || {
            f.request(false)
                .run(
                    || Ok(f.binding.clone()),
                    || Err("scope".into()),
                    |_| unreachable!(),
                    |_| unreachable!(),
                    no_stage,
                    |_, _| unreachable!(),
                )
                .unwrap_err()
                .to_string()
        };
        // Darwin uses EPERM and Linux uses EISDIR. Check the native unlink error.
        let expected = file_error(
            f.marker.as_os_str(),
            fs::remove_file(&f.marker).unwrap_err(),
        );
        assert_eq!(probe(), expected);
        f.released()?;
        fs::remove_dir(&f.marker)?;
        assert_eq!(probe(), "scope");
        assert!(!f.marker.exists());
        f.released()
    }

    #[test]
    fn failed_steps_release_both_locks_and_never_revive_the_old_marker() -> Result<()> {
        let f = Fixture::new(false)?;
        let product = f.root.join("product");
        let private = f.root.join(".shards-test");
        for fault in [
            "binding", "create", "observe", "both", "decision", "install", "cleanup", "owner",
            "write", "none",
        ] {
            fs::write(&f.marker, "stale")?;
            let probe = |step| -> Result<()> {
                if fault == step || (fault == "both" && matches!(step, "observe" | "cleanup")) {
                    return Err(step.into());
                }
                Ok(())
            };
            let result = f.request(false).run(
                || {
                    f.shared()?;
                    probe("binding")?;
                    Ok(f.binding.clone())
                },
                || {
                    f.held()?;
                    assert!(!f.marker.exists());
                    Ok(None)
                },
                |selected| {
                    f.held()?;
                    assert!(private.is_dir());
                    probe("observe")?;
                    if fault == "decision" {
                        return Ok(Fields::new());
                    }
                    Ok(selected
                        .iter()
                        .map(|(k, v)| (k.clone(), Some(v.clone())))
                        .collect())
                },
                |commit| {
                    f.held()?;
                    assert!(commit);
                    probe("install")?;
                    fs::write(&product, fault)?;
                    Ok(json!({"extract_seconds":0.5,"install_seconds":0.125}))
                },
                || {
                    f.held()?;
                    probe("create")?;
                    fs::create_dir(&private)?;
                    Ok(|| {
                        f.held()?;
                        fs::remove_dir(&private)?;
                        probe("cleanup")
                    })
                },
                |path, binding| {
                    assert!(!private.exists());
                    f.held()?;
                    assert_eq!(path, f.marker);
                    assert_eq!(binding, &f.binding);
                    assert_eq!(fs::read_to_string(&product)?, fault);
                    probe("owner")?;
                    probe("write")?;
                    fs::write(path, "fresh")?;
                    Ok(())
                },
            );
            f.released()?;
            assert!(!private.exists());
            if fault == "none" {
                let (summary, receipt) = result?;
                assert_eq!(summary["available"], 1);
                assert_eq!(receipt["install_seconds"], 0.125);
                assert_eq!(fs::read(&f.marker)?, b"fresh");
            } else {
                assert_eq!(
                    result.unwrap_err().to_string(),
                    if fault == "both" {
                        "observe\n\nDuring handling of the above exception, another exception occurred:\n\ncleanup"
                    } else if fault == "decision" {
                        "physical shard observations differ from the restore plan"
                    } else {
                        fault
                    }
                );
                if fault == "binding" {
                    assert_eq!(fs::read(&f.marker)?, b"stale");
                } else {
                    assert!(!f.marker.exists());
                }
            }
            if matches!(fault, "cleanup" | "owner" | "write" | "none") {
                assert_eq!(fs::read_to_string(&product)?, fault);
            } else {
                assert!(!product.exists());
            }
        }
        Ok(())
    }

    #[test]
    fn invalid_plan_wire_fails_after_invalidation_at_the_install_column() -> Result<()> {
        let f = Fixture::new(false)?;
        let bad = fs::read_to_string(&f.index)?
            .replace(
                "4048a291cf3657f0dead80002fe3461cda7ac52f5a88cc6e7fa739f29c6b2d69",
                "27b61a4369fa3318b3c328ce4f31c74a8720cffa395fdfe6cacdf40a7ad9d64c",
            )
            .replace("D5.Thing", r"D5.Thing\ud800");
        fs::write(&f.index, bad)?;
        let error = f
            .request(false)
            .run(
                || Ok(f.binding.clone()),
                || {
                    f.held()?;
                    assert!(!f.marker.exists());
                    Ok(None)
                },
                |_| panic!("invalid plan reached staging"),
                |_| unreachable!(),
                no_stage,
                |_, _| unreachable!(),
            )
            .unwrap_err();
        assert!(!f.marker.exists());
        f.released()?;
        assert_eq!(
            error.to_string(),
            "unexpected end of hex escape at line 1 column 250"
        );
        Ok(())
    }

    #[test]
    fn loop_precedence_and_empty_resume_follow_the_observed_interpreter() -> Result<()> {
        use guard::Resolve::{Python312, Python314};
        use std::os::unix::fs::symlink;
        let f = Fixture::new(false)?;
        let lake = f.root.join(".lake");
        symlink(".lake", &lake)?;
        let empty = |semantics| {
            let mut request = f.request(false);
            request.semantics = semantics;
            request.run(
                || Ok(f.binding.clone()),
                || Ok(Some(BTreeSet::new())),
                |_| unreachable!(),
                |_| unreachable!(),
                no_stage,
                |_, _| unreachable!(),
            )
        };
        let expected = format!("RuntimeError: Symlink loop from '{}'", lake.display());
        assert_eq!(empty(Python312).unwrap_err().to_string(), expected);
        let locks = f.home.join(".cache/stratalint-lean-cache-guards");
        assert_eq!(fs::read_dir(&locks)?.count(), 0);
        let peer = guard::acquire(&f.root, &f.home, Python314)?;
        assert_eq!(empty(Python312).unwrap_err().to_string(), expected);
        assert!(
            empty(Python314)
                .unwrap_err()
                .to_string()
                .starts_with("BlockingIOError:")
        );
        assert_eq!(fs::read(&f.marker)?, b"stale");
        drop(peer);
        empty(Python314)?;
        assert!(!f.marker.exists());
        fs::remove_file(&lake)?;
        symlink("alias", f.root.join("alias"))?;
        symlink("alias/../absent", &lake)?;
        let peer = guard::acquire(&f.root, &f.home, Python312)?;
        assert!(
            empty(Python314)
                .unwrap_err()
                .to_string()
                .starts_with("BlockingIOError:")
        );
        drop(peer);
        empty(Python312)?;
        f.released()
    }

    #[test]
    fn resume_replaces_the_marker_after_install_under_both_locks() -> Result<()> {
        use std::os::unix::fs::PermissionsExt;
        let mut f = Fixture::new(false)?;
        let original = f.marker.with_file_name("original");
        let product = f.root.join("committed");
        let source = json!({"schema":"lean-actions-shards-v1", "mathlib":"m", "os":"darwin",
            "arch":"arm64", "config":"c", "execution":"e", "producer_resume":"p",
            "source_commit":"initial", "verification":{"scenario":"release-none","run":"17"}});
        let mut index: Value = serde_json::from_slice(&fs::read(&f.index)?)?;
        index["binding"] = source.clone();
        fs::write(&f.index, serde_json::to_vec(&index)?)?;
        f.binding = source;
        let publish = || {
            f.request(false).run(
                || Ok(f.binding.clone()),
                || Ok(None),
                |selected| {
                    Ok(selected
                        .iter()
                        .map(|(k, v)| (k.clone(), Some(v.clone())))
                        .collect())
                },
                |commit| {
                    assert!(commit);
                    fs::write(&product, "new")?;
                    Ok(json!({"extract_seconds":1,"install_seconds":2}))
                },
                || {
                    Ok(|| {
                        assert!(!f.marker.exists());
                        fs::write(&original, "unchanged")?;
                        std::os::unix::fs::symlink(&original, &f.marker)?;
                        Ok(())
                    })
                },
                |path, binding| {
                    f.held()?;
                    assert_eq!(fs::read(&product)?, b"new");
                    use std::os::unix::process::ExitStatusExt;
                    let mut log = Vec::new();
                    super::marker::publish(
                        &f.root,
                        path,
                        binding,
                        &mut log,
                        |cmd| {
                            assert_eq!(cmd.get_program(), "git");
                            assert_eq!(cmd.get_current_dir(), Some(f.root.as_path()));
                            assert!(cmd.get_args().eq(["rev-parse", "--verify", "HEAD"]));
                            Ok(std::process::Output {
                                status: std::process::ExitStatus::from_raw(0),
                                stdout: b" latest\n".to_vec(),
                                stderr: b"warning".to_vec(),
                            })
                        },
                        |key| {
                            Some(
                                match key {
                                    "GITHUB_REF" => "ref/β",
                                    "GITHUB_RUN_ID" => "17",
                                    "GITHUB_RUN_ATTEMPT" => "2",
                                    _ => panic!(),
                                }
                                .into(),
                            )
                        },
                    )?;
                    assert_eq!(log, b"warning");
                    Ok(())
                },
            )
        };
        let (summary, _) = publish()?;
        assert_eq!(summary["available"], 1);
        f.released()?;
        assert!(!f.marker.is_symlink());
        assert_eq!(fs::read(&original)?, b"unchanged");
        assert_eq!(fs::metadata(&f.marker)?.permissions().mode() & 0o777, 0o600);
        assert_eq!(
            fs::read_to_string(&f.marker)?,
            concat!(
                r#"{"binding": {"schema": "lean-actions-shards-v1", "mathlib": "m", "os": "darwin", "arch": "arm64", "#,
                r#""config": "c", "execution": "e", "producer_resume": "p", "source_commit": "initial", "#,
                r#""verification": {"scenario": "release-none", "run": "17"}}, "#,
                r#""owner": {"commit": "latest", "ref": "ref/\u03b2", "run": "17", "attempt": "2"}}"#,
                "\n"
            )
        );
        Ok(())
    }

    impl Fixture {
        fn payload(&self, rows: &[(&str, u8, &[u8])]) -> Result<PathBuf> {
            use sha2::{Digest, Sha256};
            let data = crate::actions_stage::runtime::tests::archive(rows);
            let hash = format!("{:x}", Sha256::digest(&data));
            let dir = self.root.join("build/lean-cache/shards/payload");
            fs::create_dir_all(&dir)?;
            let file = dir.join(format!("{hash}.tar.gz"));
            fs::write(&file, data)?;
            let mut index: Value = serde_json::from_slice(&fs::read(&self.index)?)?;
            *index["entries"]
                .as_object_mut()
                .unwrap()
                .values_mut()
                .next()
                .unwrap() = json!(hash);
            fs::write(&self.index, serde_json::to_vec(&index)?)?;
            Ok(file)
        }

        fn registered(complete: bool) -> Result<Self> {
            let mut f = Self::new(complete)?;
            let mut idx: Value = serde_json::from_slice(&fs::read(&f.index)?)?;
            f.binding = json!({"schema":"lean-actions-shards-v1","mathlib":"m","os":"darwin",
                "arch":"arm64","config":"c","execution":"e","producer_resume":"p","source_commit":"before"});
            idx["binding"] = f.binding.clone();
            fs::write(&f.index, serde_json::to_vec(&idx)?)?;
            fs::write(
                f.root.join("Meta/FILEMAP.toml"),
                "[[files]]\npattern = 'Meta/ci-cache-paths.json'\n",
            )?;
            fs::write(
                f.root.join("Meta/ci-cache-paths.json"),
                r#"{"schema_version":1,"layers":{"dependency":[".lake/packages"],"project":[".lake/build/lib",".lake/build/bin"]}}"#,
            )?;
            Ok(f)
        }

        fn restore(
            &self,
            complete: bool,
            strict: bool,
            preparation: Option<&Path>,
            check: impl FnOnce(&Path) -> Result<()>,
        ) -> Result<(Value, Value)> {
            use super::stage::Private;
            use std::os::unix::process::ExitStatusExt;
            let mut request = self.request(complete);
            request.strict = strict;
            let result = request.execute(
                || Ok(self.binding.clone()),
                || Ok(None),
                || {
                    self.held()?;
                    Private::begin(&self.root, preparation, complete, request.semantics)
                },
                Private::observe,
                |stage, commit| {
                    stage.finish(commit, |build| {
                        self.held()?;
                        check(build)
                    })
                },
                |path, binding| {
                    self.held()?;
                    assert!(!complete);
                    let lake = preparation
                        .map_or_else(|| self.root.join(".lake"), |p| p.join("native/.lake"));
                    assert_no_private(&lake)?;
                    super::marker::publish(
                        &self.root,
                        path,
                        binding,
                        &mut Vec::new(),
                        |_| {
                            Ok(std::process::Output {
                                status: std::process::ExitStatus::from_raw(0),
                                stderr: Vec::new(),
                                stdout: b"after\n".to_vec(),
                            })
                        },
                        |name| {
                            Some(
                                if name == "GITHUB_REF" {
                                    "refs/heads/dev"
                                } else {
                                    "1"
                                }
                                .into(),
                            )
                        },
                    )
                },
            );
            self.released()?;
            result
        }
    }

    fn assert_no_private(lake: &Path) -> Result<()> {
        for e in fs::read_dir(lake)? {
            assert!(!e?.file_name().as_encoded_bytes().starts_with(b".shards-"));
        }
        Ok(())
    }

    #[test]
    fn complete_replaces_empty_destination_after_reading_the_required_inventory() -> Result<()> {
        use std::os::unix::fs::MetadataExt;
        let f = Fixture::registered(true)?;
        let lake = f.root.join(".lake");
        let target = lake.join("build");
        fs::create_dir_all(&target)?;
        let old = fs::metadata(&target)?.ino();
        f.payload(&[("lib/not-A.olean", b'0', b"other")])?;
        let error = f
            .restore(true, true, None, |_| panic!("missing required product"))
            .unwrap_err();
        assert_eq!(
            error.to_string(),
            "ValueError: Actions payload omits a required compiler or report output"
        );
        assert_no_private(&lake)?;
        assert_eq!(fs::metadata(&target)?.ino(), old);
        f.payload(&[("lib/A.olean", b'0', b"fresh")])?;
        let mut staged = None;
        let (result, receipt) = f.restore(true, true, None, |unpacked| {
            staged = Some(fs::metadata(unpacked)?.ino());
            let dir = unpacked.parent().unwrap();
            assert!(
                dir.file_name()
                    .unwrap()
                    .as_encoded_bytes()
                    .starts_with(b".shards-")
            );
            assert_eq!(fs::metadata(dir)?.mode() & 0o777, 0o700);
            assert_eq!(fs::metadata(&target)?.ino(), old);
            assert_eq!(fs::read(unpacked.join("lib/A.olean"))?, b"fresh");
            Ok(())
        })?;
        assert_ne!(fs::metadata(&target)?.ino(), old);
        assert_eq!(Some(fs::metadata(&target)?.ino()), staged);
        assert_eq!(
            fs::metadata(target.join("lib/A.olean"))?.mode() & 0o7777,
            0o751
        );
        assert_eq!(fs::read(target.join("lib/A.olean"))?, b"fresh");
        assert_eq!(fs::read(&f.marker)?, b"stale");
        assert_eq!(
            result,
            json!({"available":1,"requested":1,"missing":[],"complete":true})
        );
        assert_eq!(receipt["status"], "restore");
        assert!(receipt["extract_seconds"].is_f64() && receipt["install_seconds"].is_f64());
        assert_no_private(&lake)
    }

    #[test]
    fn resume_preflights_before_replacement_then_publishes_only_the_new_owner() -> Result<()> {
        let f = Fixture::registered(false)?;
        let lake = f.root.join(".lake");
        let lib = lake.join("build/lib");
        fs::create_dir_all(&lib)?;
        fs::write(lib.join("A.olean"), b"old")?;
        fs::write(lib.join("unchanged"), b"other")?;
        fs::create_dir(lib.join("B.olean"))?;
        f.payload(&[
            ("lib/A.olean", b'0', b"new"),
            ("lib/B.olean", b'0', b"added"),
        ])?;
        let failed = f.restore(false, false, None, |_| Ok(())).unwrap_err();
        assert!(
            failed
                .to_string()
                .contains("conflicts with a local artifact path")
        );
        assert_eq!(fs::read(lib.join("A.olean"))?, b"old");
        assert!(!f.marker.exists());
        assert_no_private(&lake)?;
        fs::remove_dir(lib.join("B.olean"))?;
        let (result, _) = f.restore(false, false, None, |_| Ok(()))?;
        assert_eq!(result["available"], 1);
        assert_eq!(result["complete"], false);
        assert_eq!(fs::read(lib.join("A.olean"))?, b"new");
        assert_eq!(fs::read(lib.join("B.olean"))?, b"added");
        assert_eq!(fs::read(lib.join("unchanged"))?, b"other");
        let marker: Value = serde_json::from_slice(&fs::read(&f.marker)?)?;
        assert_eq!(marker["binding"], f.binding);
        assert_eq!(marker["owner"]["commit"], "after");
        assert_no_private(&lake)
    }

    #[test]
    fn bad_registration_precedes_directory_and_target_checks() -> Result<()> {
        let f = Fixture::registered(true)?;
        let lake = f.root.join(".lake");
        let manifest = f.root.join("Meta/ci-cache-paths.json");
        let good = fs::read(&manifest)?;
        fs::write(&manifest, "{}")?;
        let failure = || {
            f.restore(true, false, None, |_| {
                panic!("must not reach product check")
            })
            .unwrap_err()
            .to_string()
        };
        assert!(failure().contains("CachePathRegistrationError"));
        assert!(!lake.exists());
        std::os::unix::fs::symlink("missing", &lake)?;
        assert!(failure().contains("CachePathRegistrationError"));
        fs::write(&manifest, &good)?;
        assert_eq!(
            failure(),
            "ValueError: Actions shards require a private build"
        );
        fs::remove_file(&lake)?;
        fs::create_dir(&lake)?;
        let target = lake.join("build");
        std::os::unix::fs::symlink("missing", &target)?;
        assert_eq!(
            failure(),
            "ValueError: Actions shards require a private build directory"
        );
        assert!(target.is_symlink());
        fs::remove_file(&target)?;
        fs::create_dir(&target)?;
        fs::write(target.join("old"), "old")?;
        assert_eq!(
            failure(),
            "ValueError: Actions shards require an empty build destination"
        );
        assert_eq!(fs::read(target.join("old"))?, b"old");
        assert_no_private(&lake)
    }

    #[test]
    fn preparation_isolated_from_the_workspace_and_retry_uses_the_bundled_payload() -> Result<()> {
        let f = Fixture::registered(true)?;
        let workspace = f.root.join(".lake/build");
        fs::create_dir_all(&workspace)?;
        fs::write(workspace.join("keep"), b"keep")?;
        let prep = f.root.join("preparation");
        let lake = prep.join("native/.lake");
        fs::create_dir_all(prep.join("shards"))?;
        let payload = f.payload(&[("lib/A.olean", b'0', b"from prep")])?;
        let bundled = prep.join("shards").join(payload.file_name().unwrap());
        fs::write(&bundled, b"corrupt")?;
        let failure = f
            .restore(true, true, Some(&prep), |_| unreachable!())
            .unwrap_err();
        assert!(
            failure
                .to_string()
                .contains("bundled preparation shard SHA-256 mismatch")
        );
        assert!(!lake.join("build").exists());
        assert_no_private(&lake)?;
        fs::rename(payload, bundled)?;
        f.restore(true, true, Some(&prep), |_| Ok(()))?;
        assert_eq!(fs::read(lake.join("build/lib/A.olean"))?, b"from prep");
        assert_eq!(fs::read(workspace.join("keep"))?, b"keep");
        assert!(!workspace.join("lib").exists());
        assert_no_private(&lake)
    }

    #[test]
    fn verified_empty_or_retired_payload_does_not_create_or_replace_a_build() -> Result<()> {
        use std::os::unix::fs::MetadataExt;
        let f = Fixture::registered(true)?;
        let lake = f.root.join(".lake");
        let build = lake.join("build");
        let mut idx: Value = serde_json::from_slice(&fs::read(&f.index)?)?;
        idx["entries"]["extras"] = json!("e".repeat(64));
        idx["fingerprints"]["extras"] = json!("f".repeat(64));
        let mut probe = |rows: &[(&str, u8, &[u8])]| -> Result<()> {
            let file = f.payload(rows)?;
            idx["entries"]["extras"] = json!(
                file.file_stem()
                    .unwrap()
                    .to_str()
                    .unwrap()
                    .trim_end_matches(".tar")
            );
            fs::write(&f.index, serde_json::to_vec(&idx)?)?;
            Ok(())
        };
        // Without required outputs the extras entry can verify without
        // materializing a file. The required group's payload is absent.
        probe(&[])?;
        for exists in [false, true] {
            let before = if exists {
                fs::create_dir(&build)?;
                Some(fs::metadata(&build)?.ino())
            } else {
                None
            };
            let (result, _) = f.restore(true, false, None, |_| panic!("no unpacked directory"))?;
            assert_eq!(result["available"], 1);
            assert_eq!(result["complete"], false);
            assert_eq!(fs::metadata(&build).ok().map(|m| m.ino()), before);
            assert_no_private(&lake)?;
        }
        fs::remove_dir(&build)?;
        probe(&[("lean-inspector/inputs.json", b'0', b"retired")])?;
        let err = f.restore(true, true, None, |_| unreachable!()).unwrap_err();
        assert_eq!(
            err.to_string(),
            "ValueError: invalid archived Actions shard path: lean-inspector/inputs.json"
        );
        fs::write(
            f.root.join("Meta/ci-cache-paths.json"),
            r#"{"schema_version":1,"layers":{"dependency":null,"project":[".lake/build/lean-inspector"]}}"#,
        )?;
        let (result, _) = f.restore(true, false, None, |_| unreachable!())?;
        assert_eq!(result["available"], 1);
        assert!(!build.exists());
        assert_no_private(&lake)
    }

    #[test]
    fn strict_miss_suppresses_product_checks_but_does_not_skip_the_target_guard() -> Result<()> {
        let f = Fixture::registered(true)?;
        f.payload(&[
            ("lib/A.olean", b'0', b"valid"),
            ("bin/run", b'0', b"\xcf\xfa\xed\xfe"),
        ])?;
        let mut idx: Value = serde_json::from_slice(&fs::read(&f.index)?)?;
        idx["entries"]["extras"] = json!("e".repeat(64));
        idx["fingerprints"]["extras"] = json!("f".repeat(64));
        fs::write(&f.index, serde_json::to_vec(&idx)?)?;
        let lake = f.root.join(".lake");
        let build = lake.join("build");
        let (result, _) = f.restore(true, true, None, |_| {
            panic!("strict rejection checked products")
        })?;
        assert_eq!(result["available"], 0);
        assert!(!build.exists());
        let error = f
            .restore(true, false, None, |_| Ok(()))
            .unwrap_err()
            .to_string();
        assert!(error.starts_with("ValueError: foreign native Lake product for "));
        assert!(error.ends_with(": bin/run"));
        assert_no_private(&lake)?;
        f.payload(&[("lib/A.olean", b'0', b"valid")])?;
        assert!(!build.exists());
        let (result, _) = f.restore(true, false, None, |_| Ok(()))?;
        assert_eq!(result["available"], 1);
        assert_eq!(fs::read(build.join("lib/A.olean"))?, b"valid");
        let blocked = f.restore(true, true, None, |_| unreachable!()).unwrap_err();
        assert_eq!(
            blocked.to_string(),
            "ValueError: Actions shards require an empty build destination"
        );
        assert_no_private(&lake)
    }

    #[test]
    fn failed_cleanup_after_complete_commit_leaves_the_new_build_and_prevents_overwrite()
    -> Result<()> {
        use super::stage::Private;
        let f = Fixture::registered(true)?;
        f.payload(&[("lib/A.olean", b'0', b"installed")])?;
        let result = f.request(true).execute(
            || Ok(f.binding.clone()),
            || Ok(None),
            || {
                let (private, cleanup) =
                    Private::begin(&f.root, None, true, guard::Resolve::Python314)?;
                Ok((private, || {
                    cleanup()?;
                    f.held()?;
                    Err("cleanup".into())
                }))
            },
            Private::observe,
            |stage, commit| stage.finish(commit, |_| Ok(())),
            |_, _| panic!("unexpected marker"),
        );
        assert_eq!(result.unwrap_err().to_string(), "cleanup");
        f.released()?;
        let build = f.root.join(".lake/build");
        assert_eq!(fs::read(build.join("lib/A.olean"))?, b"installed");
        let error = f.restore(true, true, None, |_| unreachable!()).unwrap_err();
        assert_eq!(
            error.to_string(),
            "ValueError: Actions shards require an empty build destination"
        );
        fs::rename(&build, f.root.join("previous"))?;
        f.restore(true, true, None, |_| Ok(()))?;
        assert_eq!(fs::read(build.join("lib/A.olean"))?, b"installed");
        Ok(())
    }

    #[test]
    fn resume_rejects_foreign_products_before_moving_existing_outputs() -> Result<()> {
        use std::os::unix::fs::MetadataExt;
        let f = Fixture::registered(false)?;
        let lake = f.root.join(".lake");
        let dst = lake.join("build/lib/plugin.so.1");
        fs::create_dir_all(dst.parent().unwrap())?;
        fs::write(&dst, b"old")?;
        let inode = fs::metadata(&dst)?.ino();
        f.payload(&[("lib/plugin.so.1", b'0', b"\xcf\xfa\xed\xfe")])?;
        let error = f
            .restore(false, false, None, |_| Ok(()))
            .unwrap_err()
            .to_string();
        assert!(error.starts_with("ValueError: foreign native Lake product for "));
        assert!(error.ends_with(": lib/plugin.so.1"));
        assert_eq!(fs::metadata(&dst)?.ino(), inode);
        assert_eq!(fs::read(&dst)?, b"old");
        assert!(!f.marker.exists());
        assert_no_private(&lake)?;
        f.payload(&[("lib/plugin.so.1", b'0', b"recovered")])?;
        f.restore(false, false, None, |_| Ok(()))?;
        assert_eq!(fs::read(&dst)?, b"recovered");
        assert!(f.marker.is_file());
        assert_no_private(&lake)
    }

    #[test]
    fn required_surrogate_is_not_the_archive_literal_and_a_miss_stays_a_miss() -> Result<()> {
        let f = Fixture::registered(true)?;
        let lake = f.root.join(".lake");
        let build = lake.join("build");
        let name = "lib/\u{e000}d800.olean";
        let payload = f.payload(&[(name, b'0', b"literal")])?;
        let index = fs::read_to_string(&f.index)?;
        let required = index.replace("lib/A.olean", r"lib/\ud800.olean");
        fs::write(&f.index, &required)?;
        let error = f.restore(true, false, None, |_| Ok(())).unwrap_err();
        assert_eq!(
            error.to_string(),
            "ValueError: Actions payload omits a required compiler or report output"
        );
        assert_no_private(&lake)?;
        assert!(!build.exists());
        let bytes = fs::read(&payload)?;
        fs::remove_file(&payload)?;
        let (result, _) = f.restore(true, false, None, |_| unreachable!())?;
        assert_eq!(result["available"], 0);
        assert!(!build.exists());
        fs::write(&payload, bytes)?;
        // A different missing group forces the quoted representation. A
        // literal private-use scalar must still match the first archive.
        let mut fixed: Value = serde_json::from_str(&index.replace("lib/A.olean", name))?;
        fixed["entries"]["extras"] = json!("e".repeat(64));
        fixed["fingerprints"]["extras"] = json!("f".repeat(64));
        fixed["required"]["extras"] = json!(["lib/MISSING"]);
        fs::write(&f.index, fixed.to_string().replace("MISSING", r"\ud800"))?;
        let (result, _) = f.restore(true, false, None, |_| Ok(()))?;
        assert_eq!(result["available"], 1);
        assert_eq!(fs::read(build.join(name))?, b"literal");
        assert_no_private(&lake)
    }

    #[test]
    fn failed_complete_rename_leaves_the_target_and_the_next_restore_can_commit() -> Result<()> {
        use std::os::unix::fs::MetadataExt;
        let f = Fixture::registered(true)?;
        let lake = f.root.join(".lake");
        let build = lake.join("build");
        fs::create_dir_all(&build)?;
        let old = fs::metadata(&build)?.ino();
        f.payload(&[("lib/A.olean", b'0', b"new")])?;
        let mut source = PathBuf::new();
        let result = f.restore(true, true, None, |staged| {
            source = staged.to_owned();
            fs::write(build.join(".keep"), b"concurrent")?;
            Ok(())
        });
        let err = result.unwrap_err().to_string();
        assert!(
            [libc::ENOTEMPTY, libc::EEXIST].iter().any(|&code| err
                == format!(
                    "{} -> {}",
                    file_error(source.as_os_str(), std::io::Error::from_raw_os_error(code)),
                    crate::actions_identity::runtime::quoted(build.as_os_str())
                )),
            "{err}"
        );
        assert_no_private(&lake)?;
        assert_eq!(fs::metadata(&build)?.ino(), old);
        assert_eq!(fs::read(build.join(".keep"))?, b"concurrent");
        assert!(!build.join("lib").exists());
        fs::remove_file(build.join(".keep"))?;
        f.restore(true, true, None, |_| Ok(()))?;
        assert_ne!(fs::metadata(&build)?.ino(), old);
        assert_eq!(fs::read(build.join("lib/A.olean"))?, b"new");
        assert_no_private(&lake)
    }

    // Test-only composition. Preserve observer diagnostics separately from
    // the controller's response. The issued installation still owns frames.
    fn install_cli(
        root: &Path,
        state: &Path,
        args: &[PathBuf],
        home: &Path,
        semantics: guard::Resolve,
    ) -> (i32, Vec<u8>, Vec<u8>) {
        use super::stage::Private;
        use crate::actions_identity::runtime::{mock_output, with_install_binding};
        use crate::actions_plan::runtime::{InstallError, USAGE, parse_install, scope};
        const PREFIX: &str = "Actions shard actions-shard-install: ";
        let fail = |status, error: String| (status, Vec::new(), format!("{error}\n").into_bytes());
        let closed = |reason: String| {
            fail(
                1,
                format!("{reason}\n{PREFIX}cache observation stream closed"),
            )
        };
        let complete = match state.to_str() {
            Some("complete") => true,
            Some("resume") => false,
            _ => return fail(2, "expected complete or resume shard state".into()),
        };
        let options = match parse_install(args, complete) {
            Ok(Some(request)) => request,
            Ok(None) => return fail(1, format!("{PREFIX}expected value at line 1 column 1")),
            Err(InstallError::Usage(reason)) => {
                return fail(
                    2,
                    format!(
                        "{USAGE}\n          [--preparation PREPARATION] [--require-complete]\n-c: error: {reason}"
                    ),
                );
            }
            Err(InstallError::Targets(reason)) => return closed(reason),
        };
        let mut stderr = Vec::new();
        let result = with_install_binding(root, state, &mut stderr, |workspace, binding, log| {
            let request = Request {
                root: workspace,
                home,
                index: &options.index,
                complete,
                strict: options.strict,
                semantics,
            };
            // with_install_binding already holds the shared guard. The writer
            // invalidates a continuation before it asks for the import graph.
            let output = std::cell::RefCell::new(log);
            request.execute_guarded(
                binding,
                || {
                    scope(
                        workspace,
                        options.targets.as_deref(),
                        &mut output.borrow_mut(),
                    )
                },
                || {
                    Private::begin(
                        workspace,
                        options.preparation.as_deref(),
                        complete,
                        semantics,
                    )
                },
                Private::observe,
                |stage, commit| stage.finish(commit, |_| Ok(())),
                |marker, binding| {
                    super::marker::publish(
                        workspace,
                        marker,
                        binding,
                        &mut output.borrow_mut(),
                        |cmd| mock_output(cmd, &[]).expect("expected a mock for the current owner"),
                        |name| std::env::var_os(name),
                    )
                },
            )
        });
        match result {
            Ok((summary, receipt)) => {
                let mut stdout = String::new();
                if summary["requested"] != 0 {
                    stdout.push_str(&format!("LEAN_ACTIONS_CACHE {receipt}\n"));
                }
                stdout.push_str(&format!("{summary}\n"));
                (0, stdout.into_bytes(), stderr)
            }
            Err(e) => {
                // A controller decode failure closes the request pipe. The
                // observer reports its own EOF before the controller exits.
                let message = if e.is::<ControllerError>() {
                    format!("ValueError: Actions shard installation closed\n{PREFIX}{e}\n")
                } else {
                    format!("{e}\n{PREFIX}cache observation stream closed\n")
                };
                stderr.extend_from_slice(message.as_bytes());
                (1, Vec::new(), stderr)
            }
        }
    }

    #[test]
    fn install_usage_and_empty_file_precede_workspace_observation() -> Result<()> {
        let f = Fixture::new(true)?;
        let targets = f.root.join("empty");
        fs::write(&targets, b"")?;
        let check = |state: &str, args: &[PathBuf], code, stderr: &str| {
            assert_eq!(
                install_cli(
                    &f.root,
                    Path::new(state),
                    args,
                    &f.home,
                    guard::Resolve::Python312
                ),
                (code, vec![], stderr.as_bytes().to_vec()),
            );
            assert!(!f.tools.exists());
        };
        check(
            "invalid",
            &["-h".into()],
            2,
            "expected complete or resume shard state\n",
        );
        check(
            "complete",
            &["--h".into()],
            1,
            "Actions shard actions-shard-install: expected value at line 1 column 1\n",
        );
        let args = [
            "--i=i".into(),
            "--targets".into(),
            targets.clone(),
            "--p=p".into(),
        ];
        let rejected = concat!(
            "usage: -c [-h] --index INDEX [--target TARGET | --targets-file TARGETS_FILE]\n",
            "          [--preparation PREPARATION] [--require-complete]\n",
            "-c: error: preparation requires a complete, unscoped install\n"
        );
        check("complete", &args, 2, rejected);
        // A host restore may supply both the root module and a strict
        // preparation directory. Reject the invocation before loading its index.
        check(
            "complete",
            &[
                "--index",
                "payload/project.json",
                "--target",
                "Trureturing",
                "--preparation",
                "scratch with spaces",
                "--require-complete",
            ]
            .map(PathBuf::from),
            2,
            rejected,
        );
        fs::write(&targets, b"ok\xff")?;
        check(
            "resume",
            &args,
            1,
            concat!(
                "UnicodeDecodeError: 'utf-8' codec can't decode byte 0xff in position 2: invalid start byte\n",
                "Actions shard actions-shard-install: cache observation stream closed\n"
            ),
        );
        assert_eq!(fs::read(&f.marker)?, b"stale");
        Ok(())
    }

    // The registration command runs before acquiring the shared guard. Each
    // later observation must be made under that guard, including the lookup
    // performed after a resume has invalidated its previous marker.
    fn inventory_reply(
        cmd: &std::process::Command,
        input: &[u8],
    ) -> std::io::Result<std::process::Output> {
        use std::os::unix::process::ExitStatusExt;
        let response = |code, out: &[u8], err: &[u8]| {
            Ok(std::process::Output {
                status: std::process::ExitStatus::from_raw(code << 8),
                stdout: out.to_vec(),
                stderr: err.to_vec(),
            })
        };
        let args: Vec<_> = cmd.get_args().map(|a| a.to_str().unwrap()).collect();
        let env = |key: &str| {
            cmd.get_envs()
                .find(|(name, _)| *name == key)
                .unwrap()
                .1
                .unwrap()
        };
        let Some(root) = cmd.get_current_dir() else {
            assert!(input.is_empty());
            assert_eq!(cmd.get_program(), "mise");
            let root = Path::new(args[7]);
            let profile = root.join("Meta/checkpoint-workspace");
            assert_eq!(
                args,
                [
                    "-C",
                    profile.to_str().unwrap(),
                    "exec",
                    "http:trureturing-compiled-judge-runtime",
                    "--",
                    "trureturing-compiled-judge-runtime",
                    "--host-root",
                    root.to_str().unwrap(),
                    "register-workspace"
                ]
            );
            assert_eq!(env("MISE_OVERRIDE_CONFIG_FILENAMES"), "mise.toml");
            assert_eq!(env("MISE_CEILING_PATHS"), root.join("Meta"));
            assert_eq!(
                env("MISE_TRUSTED_CONFIG_PATHS"),
                std::ffi::OsStr::new(&format!(
                    "{}:{}",
                    profile.display(),
                    root.join(".config/mise/conf.d").display()
                ))
            );
            assert_eq!(env("MISE_ACTIVATE_AGGRESSIVE"), "1");
            fs::File::open(root.join("build/tools-releases/install.lock"))?
                .try_lock()
                .unwrap();
            if root.join("missing-mise").is_file() {
                return Err(std::io::Error::from_raw_os_error(libc::ENOENT));
            }
            if root.join("bad-registration").is_file() {
                return response(7, b"", b"one\ntwo\xff\nthree\n");
            }
            return response(0, b"", b"registered\n");
        };
        let tool = fs::File::open(root.join("build/tools-releases/install.lock"))?;
        assert!(matches!(tool.try_lock(), Err(fs::TryLockError::WouldBlock)));
        match cmd.get_program().to_str().unwrap() {
            "mise" => {
                assert!(input.is_empty());
                let dir = root.join(".config/mise/conf.d");
                assert_eq!(
                    args,
                    [
                        "-C",
                        dir.to_str().unwrap(),
                        "which",
                        "trureturing-interface-inventory",
                        "--tool",
                        "http:trureturing-interface-inventory"
                    ]
                );
                assert_eq!(env("MISE_OVERRIDE_CONFIG_FILENAMES"), "reg-interface.toml");
                assert_eq!(env("MISE_CEILING_PATHS"), dir.parent().unwrap());
                if root.join("bad-lookup").is_file() {
                    return response(9, b"\xff", b"which\n");
                }
                response(0, b"inventory tool\r\n", b"which\n")
            }
            "inventory tool" => {
                assert!(input.is_empty());
                assert_eq!(args, [root.to_str().unwrap()]);
                let flag = root.join("inventory-read");
                if !flag.exists() {
                    fs::write(flag, "")?;
                    if root.join("resume").is_file() && root.join("retry").is_file() {
                        assert!(!root.join(MARKER).exists());
                    } else {
                        assert_eq!(fs::read(root.join(MARKER))?, b"stale");
                    }
                    return response(
                        0,
                        br#"{"config_dir":"tools/lean-inspector-interface"}"#,
                        b"binding\n",
                    );
                }
                let resume = root.join("resume").is_file();
                assert_ne!(root.join(MARKER).exists(), resume);
                let peer = guard::acquire(root, &root.join("home"), guard::Resolve::Python314);
                if resume {
                    assert!(
                        peer.unwrap_err()
                            .to_string()
                            .starts_with("BlockingIOError:")
                    );
                } else {
                    drop(peer.unwrap());
                }
                if root.join("bad-inventory").is_file() {
                    return response(9, b"\xff", b"scope\n");
                }
                response(
                    0,
                    br#"{"source_dir":"bound","build":"build","sources":["D5/Thing.lean"]}"#,
                    b"scope\n",
                )
            }
            "git" if args.first() == Some(&"ls-files") => {
                assert!(input.is_empty());
                assert_eq!(
                    args,
                    [
                        "ls-files",
                        "-z",
                        "--cached",
                        "--others",
                        "--exclude-standard",
                        "--",
                        "D5",
                        "Reg",
                        "src",
                        "Trureturing.lean",
                        "tools/lean-inspector"
                    ]
                );
                // Only the second inventory supplies the imported Thing.
                response(0, b"D5/Root.lean\0D5/Other.lean\0", b"git\n")
            }
            _ => command_reply(cmd, input),
        }
    }

    fn check_inventory(complete: bool) -> Result<()> {
        use crate::actions_identity::runtime::RESPONDER;
        let f = Fixture::bound(complete)?;
        fs::create_dir(f.root.join("Meta/checkpoint-workspace"))?;
        fs::write(f.root.join("Meta/checkpoint-workspace/mise.toml"), "")?;
        fs::write(f.root.join(".config/mise/conf.d/reg-interface.toml"), "")?;
        RESPONDER.set(Some(inventory_reply));
        let scoped = ["--target=D5.Root", "--require-complete"];
        let flag = f.root.join("inventory-read");
        let missing = f.root.join("missing-mise");
        fs::write(&missing, "")?;
        let (code, out, err) = f.cli(&scoped);
        assert_eq!((code, out), (1, vec![]));
        assert_eq!(
            String::from_utf8(err)?,
            concat!(
                "FileNotFoundError: [Errno 2] No such file or directory: 'mise'\n",
                "Actions shard actions-shard-install: cache observation stream closed\n"
            )
        );
        assert_eq!(fs::read(&f.marker)?, b"stale");
        assert!(!flag.exists());
        f.released()?;
        fs::remove_file(missing)?;
        let registration = f.root.join("bad-registration");
        fs::write(&registration, "")?;
        let (code, out, err) = f.cli(&scoped);
        assert_eq!((code, out), (1, vec![]));
        assert_eq!(
            err.strip_prefix(b"one\ntwo\xff\nthree\n").unwrap(),
            format!(
                "subprocess.CalledProcessError: Command '['mise', '-C', '{0}/Meta/checkpoint-workspace', 'exec', 'http:trureturing-compiled-judge-runtime', '--', 'trureturing-compiled-judge-runtime', '--host-root', '{0}', 'register-workspace']' returned non-zero exit status 7.\nActions shard actions-shard-install: cache observation stream closed\n",
                f.root.display()
            ).as_bytes()
        );
        assert_eq!(fs::read(&f.marker)?, b"stale");
        assert!(!flag.exists());
        assert!(!f.root.join(".lake/build").exists());
        f.released()?;
        fs::remove_file(registration)?;
        let lookup = f.root.join("bad-lookup");
        fs::write(&lookup, "")?;
        let (code, out, err) = f.cli(&scoped);
        assert_eq!((code, out), (1, vec![]));
        assert_eq!(
            String::from_utf8(err)?,
            concat!(
                "registered\nwhich\nUnicodeDecodeError: 'utf-8' codec can't decode byte 0xff in position 0: invalid start byte\n",
                "Actions shard actions-shard-install: cache observation stream closed\n"
            )
        );
        assert_eq!(fs::read(&f.marker)?, b"stale");
        assert!(!flag.exists());
        f.released()?;
        fs::remove_file(lookup)?;
        let empty = f.root.join("empty");
        fs::write(&empty, "")?;
        let (code, _, err) = f.cli(&["--targets-file", empty.to_str().unwrap()]);
        assert_eq!((code, err), (0, b"registered\nwhich\nbinding\n".to_vec()));
        assert_eq!(f.marker.exists(), complete);
        f.released()?;
        fs::remove_file(&flag)?;
        fs::write(&f.marker, "stale")?;
        let bad = f.root.join("bad-inventory");
        fs::write(&bad, "")?;
        let (code, out, err) = f.cli(&scoped);
        assert_eq!((code, out), (1, vec![]));
        assert_eq!(
            String::from_utf8(err)?,
            format!(
                "registered\nwhich\nbinding\nwhich\nscope\nsubprocess.CalledProcessError: Command '['inventory tool', '{}']' returned non-zero exit status 9.\nActions shard actions-shard-install: cache observation stream closed\n",
                f.root.display()
            )
        );
        assert_eq!(f.marker.exists(), complete);
        assert!(!f.root.join(".lake/build").exists());
        f.released()?;
        fs::remove_file(bad)?;
        fs::remove_file(flag)?;
        fs::write(f.root.join("retry"), "")?;
        let (code, out, err) = f.cli(&scoped);
        assert_eq!(
            (code, err),
            (
                0,
                b"registered\nwhich\nbinding\nwhich\nscope\ngit\n".to_vec()
            )
        );
        assert!(out.starts_with(b"LEAN_ACTIONS_CACHE "));
        assert_eq!(fs::read(f.root.join(".lake/build/lib/A.olean"))?, b"fresh");
        if complete {
            assert_eq!(fs::read(&f.marker)?, b"stale");
        } else {
            let published: Value = serde_json::from_slice(&fs::read(&f.marker)?)?;
            assert_eq!(published["owner"]["commit"], "b".repeat(40));
        }
        f.released()?;
        RESPONDER.set(Some(command_reply));
        Ok(())
    }

    fn command_reply(
        cmd: &std::process::Command,
        input: &[u8],
    ) -> std::io::Result<std::process::Output> {
        use std::os::unix::process::ExitStatusExt;
        let root = cmd.get_current_dir().unwrap();
        let argv: Vec<_> = cmd.get_args().map(|s| s.to_str().unwrap()).collect();
        let tool = fs::File::open(root.join("build/tools-releases/install.lock"))?;
        assert!(matches!(tool.try_lock(), Err(fs::TryLockError::WouldBlock)));
        let marker = root.join(MARKER);
        let mut status = 0;
        let mut stderr = Vec::new();
        let stdout = match (cmd.get_program().to_str().unwrap(), argv.as_slice()) {
            ("git", ["rev-parse", "--verify", "HEAD"]) => {
                assert!(input.is_empty());
                let id = if root.join(".lake/build/lib/A.olean").exists() && !marker.exists() {
                    assert_no_private(&root.join(".lake")).unwrap();
                    "b"
                } else {
                    "a"
                };
                format!("{}\n", id.repeat(40)).into_bytes()
            }
            (
                "git",
                [
                    "ls-files",
                    "-z",
                    "--cached",
                    "--others",
                    "--exclude-standard",
                    "--",
                    "D5",
                    "Reg",
                    "src",
                    "Trureturing.lean",
                    "tools/lean-inspector",
                    "tools/lean-inspector-interface",
                ],
            ) => {
                assert!(input.is_empty());
                if root.join("resume").is_file() {
                    assert!(!marker.exists());
                    assert!(
                        guard::acquire(root, &root.join("home"), guard::Resolve::Python314)
                            .unwrap_err()
                            .to_string()
                            .starts_with("BlockingIOError:")
                    );
                } else {
                    assert_eq!(fs::read(&marker)?, b"stale");
                    drop(
                        guard::acquire(root, &root.join("home"), guard::Resolve::Python314)
                            .unwrap(),
                    );
                }
                b"D5/Thing.lean\0D5/Other.lean\0D5/Root.lean\0".to_vec()
            }
            ("lean", ["--deps-json", "--stdin"]) => {
                assert_eq!(input, b"D5/Other.lean\nD5/Root.lean\nD5/Thing.lean\n");
                let mut rows = json!({"imports":[
                    {"errors":[],"result":{"imports":[]}},
                    {"errors":[],"result":{"imports":[{"module":"D5.Thing"},{"module":"Mathlib"}]}},
                    {"errors":[],"result":{"imports":[]}}
                ]});
                if root.join("bad-headers").is_file() {
                    status = 8;
                    stderr = b"invalid inputs\xff\n".to_vec();
                }
                if root.join("null-errors").is_file() {
                    rows["imports"][1]["errors"] = Value::Null;
                    stderr = b"lean:\xff\0\r\n".to_vec();
                }
                if root.join("mixed").is_file() {
                    status = 9;
                    stderr = b"lean:\xff\0\r\n".to_vec();
                    vec![0xff]
                } else if root.join("invalid-json").is_file() {
                    b"{".to_vec()
                } else {
                    serde_json::to_vec(&rows)?
                }
            }
            _ => panic!("unexpected command {cmd:?}"),
        };
        Ok(std::process::Output {
            status: std::process::ExitStatus::from_raw(status << 8),
            stdout,
            stderr,
        })
    }

    impl Fixture {
        fn bound(complete: bool) -> Result<Self> {
            let f = Self::registered(complete)?;
            fs::remove_file(f.root.join("Meta/tools-release.json"))?;
            let config = f.root.join(".config/mise/conf.d");
            fs::create_dir_all(&config)?;
            fs::write(config.join("reg-workspace.toml"), "")?;
            fs::write(
                f.root.join("lake-manifest.json"),
                json!({"packages":[{"name":"mathlib","rev":"a".repeat(40)}]}).to_string(),
            )?;
            fs::write(f.root.join("lean-toolchain"), "leanprover/lean4:v4.35.0")?;
            fs::write(
                f.root.join("lean-report-inputs.json"),
                r#"{"report_execution":{"environment":["LEAN_OPTS"]}}"#,
            )?;
            for (dir, prefix) in [
                ("", ""),
                ("Reg", "../"),
                ("tools/lean-inspector-reg", "../../"),
                ("tools/lean-inspector-interface", "../../"),
            ] {
                let dir = f.root.join(dir);
                fs::create_dir_all(&dir)?;
                fs::write(
                    dir.join("lakefile.toml"),
                    format!("name = 'fixture'\nbuildDir = '{prefix}.lake/build'\n"),
                )?;
            }
            fs::create_dir(f.root.join("D5"))?;
            for name in ["Other", "Root", "Thing"] {
                fs::write(f.root.join(format!("D5/{name}.lean")), "")?;
            }
            if !complete {
                fs::write(f.root.join("resume"), "")?;
            }
            let state = if complete { "complete" } else { "resume" };
            let mut record: Value = serde_json::from_slice(&fs::read(&f.index)?)?;
            record["binding"] = crate::actions_identity::runtime::with_binding(
                &f.root,
                Path::new(state),
                |_, binding, _| Ok(binding),
            )?;
            fs::write(&f.index, serde_json::to_vec(&record)?)?;
            f.payload(&[("lib/A.olean", b'0', b"fresh")])?;
            Ok(f)
        }

        fn cli(&self, args: &[&str]) -> (i32, Vec<u8>, Vec<u8>) {
            let mut options = vec!["--index".into(), self.index.clone()];
            options.extend(args.iter().map(PathBuf::from));
            let state = if self.root.join("resume").is_file() {
                "resume"
            } else {
                "complete"
            };
            install_cli(
                &self.root,
                Path::new(state),
                &options,
                &self.home,
                guard::Resolve::Python314,
            )
        }
    }

    #[test]
    fn install_request_observes_the_index_scope_and_owner_under_their_guards() -> Result<()> {
        use crate::actions_identity::runtime::RESPONDER;
        if !std::env::args_os().any(|a| a == "mock-install-request") {
            let (_, test) = concat!(
                module_path!(),
                "::install_request_observes_the_index_scope_and_owner_under_their_guards"
            )
            .split_once("::")
            .unwrap();
            let _child = crate::TEST_PROCESS.write().unwrap();
            let output = std::process::Command::new(std::env::current_exe()?)
                .env_clear()
                .envs([
                    ("GITHUB_RUN_ID", "17"),
                    ("GITHUB_RUN_ATTEMPT", "1"),
                    ("GITHUB_REF", "refs/heads/dev"),
                    ("GITHUB_REF_PROTECTED", "true"),
                    ("GITHUB_EVENT_NAME", "push"),
                    ("STRATALINT_CACHE_WRITES", "true"),
                    ("GITHUB_REPOSITORY", "a/b"),
                ])
                .args(["--exact", test, "--nocapture", "--", "mock-install-request"])
                .output()?;
            assert!(
                output.status.success(),
                "{}\n{}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            );
            assert!(String::from_utf8(output.stdout)?.contains("1 passed"));
            return Ok(());
        }
        RESPONDER.set(Some(command_reply));
        for complete in [true, false] {
            check_inventory(complete)?;
            let f = Fixture::bound(complete)?;
            let original = fs::read_to_string(&f.index)?;
            let invalid = original
                .replace(
                    "4048a291cf3657f0dead80002fe3461cda7ac52f5a88cc6e7fa739f29c6b2d69",
                    "27b61a4369fa3318b3c328ce4f31c74a8720cffa395fdfe6cacdf40a7ad9d64c",
                )
                .replace("D5.Thing", r"D5.Thing\ud800");
            fs::write(&f.index, invalid)?;
            let (status, out, err) = f.cli(&[]);
            assert_eq!((status, out), (1, vec![]));
            assert_eq!(
                String::from_utf8(err)?,
                concat!(
                    "ValueError: Actions shard installation closed\n",
                    "Actions shard actions-shard-install: unexpected end of hex escape at line 1 column 250\n"
                )
            );
            assert_eq!(f.marker.exists(), complete);
            assert!(!f.root.join(".lake/build").exists());
            f.released()?;
            fs::write(&f.index, original)?;
            assert_eq!(f.cli(&[]).0, 0);
            assert_eq!(fs::read(f.root.join(".lake/build/lib/A.olean"))?, b"fresh");
        }
        for complete in [true, false] {
            let f = Fixture::bound(complete)?;
            let scoped = ["--target=D5.Root", "--require-complete"];
            let toolchain = f.root.join("lean-toolchain");
            let original = fs::read(&toolchain)?;
            fs::write(&toolchain, "changed")?;
            let (status, out, err) = f.cli(&scoped);
            assert_eq!(status, 1);
            assert!(out.is_empty());
            assert!(
                String::from_utf8(err)?
                    .starts_with("lean_actions_shards.IncompatibleShardBinding:")
            );
            assert_eq!(fs::read(&f.marker)?, b"stale");
            fs::write(toolchain, original)?;
            let empty = f.root.join("empty");
            fs::write(&empty, "\u{3000}\u{1c}\t")?;
            let zero = (
                0,
                b"{\"available\":0,\"complete\":false,\"missing\":[],\"requested\":0}\n".to_vec(),
                vec![],
            );
            assert_eq!(f.cli(&["--targets-file", empty.to_str().unwrap()]), zero);
            assert_eq!(f.marker.exists(), complete);
            assert_eq!(f.cli(&["--target=D5.Other"]), zero);
            fs::write(&f.marker, "stale")?;
            let bad = f.root.join("bad-headers");
            // Decoding works. A failing command wins over malformed JSON,
            // and the same output is a JSON error after a successful exit.
            let invalid = f.root.join("invalid-json");
            fs::write(&invalid, "")?;
            fs::write(&bad, "")?;
            let (status, out, err) = f.cli(&scoped);
            assert_eq!(status, 1);
            assert!(out.is_empty());
            assert_eq!(
                err.strip_prefix(b"invalid inputs\xff\n").unwrap(),
                concat!(
                    "subprocess.CalledProcessError: Command '['lean', '--deps-json', '--stdin']' returned non-zero exit status 8.\n",
                    "Actions shard actions-shard-install: cache observation stream closed\n"
                ).as_bytes()
            );
            assert_eq!(f.marker.exists(), complete);
            assert!(!f.root.join(".lake/build").exists());
            f.released()?;
            fs::remove_file(bad)?;
            let (status, out, err) = f.cli(&scoped);
            assert_eq!((status, out), (1, vec![]));
            assert_eq!(
                String::from_utf8(err)?,
                concat!(
                    "json.decoder.JSONDecodeError: Expecting property name enclosed in double quotes: line 1 column 2 (char 1)\n",
                    "Actions shard actions-shard-install: cache observation stream closed\n"
                )
            );
            assert_eq!(f.marker.exists(), complete);
            assert!(!f.root.join(".lake/build").exists());
            f.released()?;
            fs::remove_file(invalid)?;
            // A text-mode command decodes stdout before its exit status.
            // The diagnostic stream passes through without UTF-8 conversion.
            let mixed = f.root.join("mixed");
            fs::write(&mixed, "")?;
            let (status, out, err) = f.cli(&scoped);
            assert_eq!((status, out), (1, vec![]));
            assert_eq!(err.strip_prefix(b"lean:\xff\0\r\n").unwrap(),
                concat!(
                    "UnicodeDecodeError: 'utf-8' codec can't decode byte 0xff in position 0: invalid start byte\n",
                    "Actions shard actions-shard-install: cache observation stream closed\n"
                ).as_bytes());
            assert_eq!(f.marker.exists(), complete);
            assert!(!f.root.join(".lake/build").exists());
            f.released()?;
            fs::remove_file(mixed)?;
            // A present, falsey errors field still has a usable result.
            fs::write(f.root.join("null-errors"), "")?;
            let (status, out, err) = f.cli(&scoped);
            assert_eq!((status, err), (0, b"lean:\xff\0\r\n".to_vec()));
            let out = String::from_utf8(out)?;
            assert!(out.starts_with("LEAN_ACTIONS_CACHE "));
            assert!(out.ends_with(
                "\n{\"available\":1,\"complete\":false,\"missing\":[],\"requested\":1}\n"
            ));
            assert_eq!(fs::read(f.root.join(".lake/build/lib/A.olean"))?, b"fresh");
            if complete {
                assert_eq!(fs::read(&f.marker)?, b"stale");
            } else {
                let published: Value = serde_json::from_slice(&fs::read(&f.marker)?)?;
                assert_eq!(published["binding"]["source_commit"], "a".repeat(40));
                assert_eq!(published["owner"]["commit"], "b".repeat(40));
                assert_eq!(published["owner"]["run"], "17");
            }
            f.released()?;
        }
        let f = Fixture::bound(true)?;
        let prep = f.root.join("prep");
        let args = [
            "--preparation",
            prep.to_str().unwrap(),
            "--require-complete",
        ];
        let (status, out, err) = f.cli(&args);
        assert_eq!((status, err), (0, vec![]));
        assert!(
            String::from_utf8(out)?.ends_with(
                "\n{\"available\":1,\"complete\":true,\"missing\":[],\"requested\":1}\n"
            )
        );
        assert_eq!(
            fs::read(prep.join("native/.lake/build/lib/A.olean"))?,
            b"fresh"
        );
        assert!(!f.root.join(".lake/build").exists());
        f.released()?;
        Ok(())
    }
}
