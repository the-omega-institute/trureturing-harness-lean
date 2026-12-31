//! Demand-driven compiler observations for the protected Report coordinator.
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

use crate::inspector_rows::equal_bytes;

enum Action {
    Wait,
    Reuse,
    Replace,
    Reject,
}

#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    if state@ == "wait".spec_bytes() {
        action is Wait
    } else if state@ == "reuse".spec_bytes() && held {
        action is Reuse
    } else if state@ == "replace".spec_bytes() {
        action is Replace
    } else {
        action is Reject
    },
))]
fn action(state: &[u8], held: bool) -> Action {
    if equal_bytes(state, "wait".as_bytes()) {
        Action::Wait
    } else if held && equal_bytes(state, "reuse".as_bytes()) {
        Action::Reuse
    } else if equal_bytes(state, "replace".as_bytes()) {
        Action::Replace
    } else {
        Action::Reject
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> (run > 0 && attempt > 0 && artifact > 0 && digest.len() == 64
        && forall|i:int| 0 <= i < digest.len() ==> (
            48 <= #[trigger] digest@[i] <= 57 || 97 <= digest@[i] <= 102)),
))]
fn bound(run: u64, attempt: u64, artifact: u64, digest: &[u8]) -> bool {
    run > 0 && attempt > 0 && artifact > 0 && crate::policy::report_digest(digest)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::run;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::Action;
    use crate::{
        checkout, checkout_request,
        compiler_session::{start, Session, Update},
        observer_io::wire_json,
        poll,
        report_cache::{catalog_checkout, request},
        session_reader,
    };
    use serde_json::{json, Value};
    use std::{
        env, fs,
        io::{self, BufRead, Write},
        path::{Path, PathBuf},
    };

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    const INVALID: &str = "invalid compiler plan response";

    fn identity(row: &Value) -> Result<u64> {
        let run = row["run"].as_u64().ok_or(INVALID)?;
        let attempt = row["attempt"].as_u64().ok_or(INVALID)?;
        let artifact = row["artifact_id"].as_u64().ok_or(INVALID)?;
        let digest = row["digest"]
            .as_str()
            .and_then(|d| d.strip_prefix("sha256:"))
            .ok_or(INVALID)?;
        if row.as_object().is_some_and(|o| o.len() == 4)
            && super::bound(run, attempt, artifact, digest.as_bytes())
        {
            Ok(run)
        } else {
            Err(INVALID.into())
        }
    }

    fn stage(directory: &Path, plan: &Value) -> Result<()> {
        fs::create_dir_all(directory)?;
        let mut next = tempfile::NamedTempFile::new_in(directory)?;
        writeln!(next, "{}", wire_json(plan)?)?;
        next.persist(directory.join("module-plan.json"))?;
        Ok(())
    }

    // A replacement can change physical ownership, but it cannot change the
    // selected source's compiler inputs. Retain that inventory across waits.
    struct Admission {
        binding: Option<catalog_checkout::Projection>,
        targets: Value,
    }

    impl Admission {
        fn admit(&mut self, root: &str, source: &str, plan: &Value) -> Result<Option<Value>> {
            checkout_request::verify_plan(root, source, plan)?;
            self.inputs(Path::new(root), plan, catalog_checkout::full)
        }

        fn inputs(
            &mut self,
            root: &Path,
            plan: &Value,
            load: impl FnOnce(
                &Path,
            )
                -> Result<(catalog_checkout::Sources, catalog_checkout::Projection)>,
        ) -> Result<Option<Value>> {
            let initial = if let Some(binding) = &self.binding {
                binding.recheck(root)?;
                None
            } else {
                let (modules, mut binding) = load(root)?;
                self.targets = Value::Object(
                    std::mem::take(&mut binding.targets)
                        .into_iter()
                        .map(|(k, v)| (k, Value::Object(v)))
                        .collect(),
                );
                let inventory = json!({
                    "modules": modules, "targets": self.targets,
                    "reported": std::mem::take(&mut binding.reported),
                    "utilities": std::mem::take(&mut binding.utilities),
                });
                self.binding = Some(binding);
                Some(inventory)
            };
            if !checkout::matches(&plan["targets"], &self.targets) {
                return Err(checkout_request::INPUTS.into());
            }
            Ok(initial)
        }
    }

    fn observe(
        session: &mut Session<Value>,
        mut clock: impl FnMut() -> Result<u64>,
        read: impl FnOnce(Option<u64>, Option<&Value>) -> Result<Value>,
        stage_plan: impl FnOnce(&Value) -> Result<Option<Value>>,
    ) -> Result<Value> {
        let mut changed = false;
        let mut initial = None;
        if session.due(clock()?) {
            let mut result = read(session.preferred(), session.held())?;
            let state = result["state"].as_str().ok_or(INVALID)?;
            let update = match super::action(state.as_bytes(), session.held().is_some()) {
                Action::Wait => Update::Wait,
                Action::Reuse => Update::Reuse,
                Action::Replace => {
                    session.invalidate();
                    let id = result.get_mut("session").ok_or(INVALID)?.take();
                    let run = identity(&id)?;
                    initial = stage_plan(&result["plan"])?;
                    changed = true;
                    Update::Replace(run, id)
                }
                Action::Reject => return Err(INVALID.into()),
            };
            if !session.apply(clock()?, update) {
                return Err(INVALID.into());
            }
        }
        let Some(id) = session.held() else {
            return Ok(Value::Null);
        };
        let mut reply = json!({"run":id["run"], "attempt":id["attempt"], "changed":changed});
        if let Some(inventory) = initial {
            reply["inventory"] = inventory;
        }
        Ok(reply)
    }

    pub(crate) fn run() -> Result<()> {
        let var = |name: &str| env::var(name).unwrap_or_default();
        let source = env::var("SOURCE")?;
        if !poll::authorized(
            request::publisher(&var, &var("GITHUB_EVENT_NAME")),
            source.as_bytes(),
        ) {
            return Err(
                "Report sessions require the protected publisher and a valid SOURCE".into(),
            );
        }
        let preferred = match var("PARENT_RUN").as_str() {
            "" | "0" => None,
            s => Some(s.parse::<std::num::NonZeroU64>()?.get()),
        };
        let compiler = PathBuf::from(env::var("TRURETURING_REPORT_COMPILER")?);
        let root = env::var("GITHUB_WORKSPACE")?;
        let runner = PathBuf::from(env::var("RUNNER_TEMP")?);
        if !runner.is_absolute() || !Path::new(&root).is_absolute() {
            return Err("Report sessions require absolute workspace and runner directories".into());
        }
        let directory = runner.join("report-progress");
        let mut session = start(preferred);
        let mut admission = Admission {
            binding: None,
            targets: Value::Null,
        };
        let mut out = io::stdout().lock();
        // One null request per discovery with free capacity. Never accept a
        // caller-supplied clock, prior session, inventory or plan path.
        for line in io::stdin().lock().lines() {
            serde_json::from_str::<()>(&line?)?;
            let reply = observe(
                &mut session,
                poll::monotonic_ns,
                |run, old| session_reader::read(&compiler, &source, run, old),
                |plan| {
                    let initial = admission.admit(&root, &source, plan)?;
                    stage(&directory, plan)?;
                    Ok(initial)
                },
            )?;
            serde_json::to_writer(&mut out, &reply)?;
            writeln!(out)?;
            out.flush()?;
        }
        Ok(())
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        const SECOND: u64 = 1_000_000_000;

        fn replacement(run: u64, attempt: u64) -> Value {
            json!({"state":"replace", "session":{
                "run":run,"attempt":attempt,"artifact_id":9,
                "digest":format!("sha256:{}", "a".repeat(64))
            }, "plan":{"source":"observed"}})
        }

        #[test]
        fn demand_follows_attempts_and_debits_the_interval_from_completion() -> Result<()> {
            let mut state = start(Some(71));
            let first = replacement(72, 1);
            let second = replacement(72, 2);
            let mut clock = [SECOND, 4 * SECOND].into_iter();
            let installed = observe(
                &mut state,
                || Ok(clock.next().unwrap()),
                |run, old| {
                    assert_eq!((run, old), (Some(71), None));
                    Ok(first.clone())
                },
                |plan| {
                    assert_eq!(*plan, first["plan"]);
                    Ok(Some(json!({"modules":{}})))
                },
            )?;
            assert_eq!(
                installed,
                json!({"run":72, "attempt":1, "changed":true, "inventory":{"modules":{}}})
            );
            let held = observe(
                &mut state,
                || Ok(124 * SECOND - 1),
                |_, _| panic!("early query"),
                |_| panic!("early write"),
            )?;
            assert_eq!(held, json!({"run":72, "attempt":1, "changed":false}));
            for (at, reply) in [(124, "reuse"), (244, "wait")] {
                let result = observe(
                    &mut state,
                    || Ok(at * SECOND),
                    |preferred, old| {
                        assert_eq!(preferred, Some(72));
                        assert_eq!(old, Some(&first["session"]));
                        Ok(json!({"state":reply}))
                    },
                    |_| panic!("rewrote an unchanged plan"),
                )?;
                if reply == "wait" {
                    assert!(result.is_null());
                } else {
                    assert_eq!(result, held);
                }
            }
            assert!(observe(
                &mut state,
                || Ok(363 * SECOND),
                |_, _| panic!("early query after wait"),
                |_| panic!("write after wait")
            )?
            .is_null());
            let switched = observe(
                &mut state,
                || Ok(364 * SECOND),
                |preferred, old| {
                    assert_eq!((preferred, old), (Some(72), None));
                    Ok(second)
                },
                |_| Ok(None),
            )?;
            assert_eq!(switched, json!({"run":72, "attempt":2, "changed":true}));
            Ok(())
        }

        #[test]
        fn replacement_rechecks_ignored_inputs_before_replacing_the_staged_plan() -> Result<()> {
            let directory = tempfile::tempdir()?;
            let root = directory.path().canonicalize()?;
            let name = "tools/lean-inspector/F.lean";
            let source = root.join(name);
            fs::create_dir_all(source.parent().unwrap())?;
            fs::write(&source, "original")?;
            let targets = json!({"A":{"key":"input","deps":[]}});
            let mut admission = Admission {
                binding: None,
                targets: Value::Null,
            };
            let mut session = start(None);
            let mut refresh = |attempt, now| {
                let mut reply = replacement(72, attempt);
                reply["plan"] = json!({"targets":targets,"attempt":attempt});
                observe(
                    &mut session,
                    || Ok(now),
                    |_, _| Ok(reply),
                    |plan| {
                        let initial = admission.inputs(&root, plan, |path| {
                            assert_eq!(attempt, 1, "must reuse the original checkout");
                            let mut projection: catalog_checkout::Projection =
                                serde_json::from_value(
                                    json!({"targets":targets, "reported":{}, "utilities":{}}),
                                )?;
                            projection.bind_fixture(path, name)?;
                            Ok((Default::default(), projection))
                        })?;
                        stage(&root, plan)?;
                        Ok(initial)
                    },
                )
            };
            assert!(refresh(1, 0)?["inventory"].is_object());
            let staged = root.join("module-plan.json");
            let old = fs::read(&staged)?;
            fs::write(&source, "changed")?;
            let error = refresh(2, 120 * SECOND).unwrap_err();
            assert_eq!(
                error.to_string(),
                format!("compiler input differs from checkout: {name}")
            );
            assert_eq!(fs::read(&staged)?, old);
            fs::write(&source, "original")?;
            let restored = refresh(2, 120 * SECOND)?;
            assert_eq!(restored, json!({"run":72,"attempt":2,"changed":true}));
            assert_eq!(
                serde_json::from_slice::<Value>(&fs::read(&staged)?)?["attempt"],
                2
            );
            Ok(())
        }

        #[test]
        fn failed_admission_invalidates_the_old_attempt_before_any_dispatch() -> Result<()> {
            let mut session = start(None);
            for bad in [
                json!(null),
                json!({"state":"replace"}),
                json!({"state":"unknown"}),
                json!({"state":"reuse"}),
                replacement(0, 1),
                replacement(3, 0),
            ] {
                assert!(observe(
                    &mut session,
                    || Ok(0),
                    |_, _| Ok(bad),
                    |_| panic!("invalid write")
                )
                .is_err());
            }
            observe(
                &mut session,
                || Ok(0),
                |_, _| Ok(replacement(3, 1)),
                |_| Ok(None),
            )?;
            let failure = observe(
                &mut session,
                || Ok(120 * SECOND),
                |_, _| Ok(replacement(4, 2)),
                |_| Err("unable to persist plan".into()),
            )
            .unwrap_err();
            assert_eq!(failure.to_string(), "unable to persist plan");
            assert_eq!(session.preferred(), Some(3));
            assert!(session.held().is_none());
            let result = observe(
                &mut session,
                || Ok(120 * SECOND),
                |_, old| {
                    assert!(old.is_none());
                    Ok(replacement(4, 2))
                },
                |_| Ok(None),
            )?;
            assert_eq!(result, json!({"run":4, "attempt":2,"changed":true}));
            Ok(())
        }
    }
}
