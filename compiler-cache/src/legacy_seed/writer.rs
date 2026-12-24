//! Exercise the issued install protocol with controlled external effects.
//! No invocation of the observer or real external commands in these tests.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(any(test, verus_keep_ghost))]
mod marker;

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
mod tests {
    use super::{StageAccess, invalidate_before_plan, stage_access};
    use crate::actions_identity::runtime::{file_error, install_guard};
    use crate::actions_index::runtime::{Plan, read};
    use crate::actions_stage::guard;
    use crate::legacy_seed::runtime::{Fields, PlanInputs, decide_install};
    use serde_json::{Value, json};
    use std::collections::BTreeSet;
    use std::fs;
    use std::io::ErrorKind;
    use std::path::{Path, PathBuf};

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    const MARKER: &str = "build/lean-cache/shards/resumed.json";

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
            let _shared = install_guard(self.root)?;
            let binding = binding()?;
            let state = if self.complete { "complete" } else { "resume" };
            let record = read(self.index, &binding, state)?;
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
            let plan: PlanInputs = match record.plan(scope)? {
                Plan::Values(value) => serde_json::from_value(value)?,
                Plan::Wire(wire) => {
                    // The controller decodes the whole exchange first. A bare plan
                    // would omit the eight-byte prefix from the diagnostic column.
                    let request =
                        format!(r#"{{"plan":{wire},"require_complete":{}}}"#, self.strict);
                    let mut message = crate::observer_io::receive(&mut request.as_bytes())?;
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
                    let cleanup = begin_stage()?;
                    let result = (|| -> Result<_> {
                        let verified = observe(&selected)?;
                        let decision = decide_install(
                            &selected,
                            &verified,
                            self.strict,
                            self.complete,
                            scoped,
                        )?;
                        let timing = finish_stage(decision.outcome.commit)?;
                        Ok((decision, timing))
                    })();
                    // TemporaryDirectory exits before marker publication and lock release.
                    // Keep the primary error if cleanup also fails.
                    match (result, cleanup()) {
                        (Err(first), Err(last)) => {
                            let cause = "During handling of the above exception, another exception occurred:";
                            return Err(format!("{first}\n\n{cause}\n\n{last}").into());
                        }
                        (Err(e), _) | (_, Err(e)) => return Err(e),
                        (Ok(staged), Ok(())) => staged,
                    }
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
                        continuation: true,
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
}
