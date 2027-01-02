//! One protected Report assignment before source-pinned setup.
#[cfg(not(verus_keep_ghost))]
pub(crate) use native::run;
#[cfg(not(verus_keep_ghost))]
pub(super) use native::{
    local_hashes, matches_layout, parent_answer, supervised, supervised_in, Lane, Names, Recovery,
    Result,
};

#[cfg(not(verus_keep_ghost))]
mod native {
    use serde_json::Value;
    use std::collections::BTreeSet;

    pub(in crate::report_cache) type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    pub(in crate::report_cache) type Names = BTreeSet<String>;

    pub(in crate::report_cache) struct Lane {
        pub source: String,
        pub lane: usize,
        pub width: usize,
        pub scope: Value,
        // Assigned module name to [source path, build path, utility].
        pub modules: Value,
        // Assigned module name to {"key": digest}.
        pub targets: Value,
        // Report plan with shards, source_shards, report_units and optional fact_graph.
        pub plan: Value,
    }

    #[derive(Default)]
    pub(in crate::report_cache) struct Recovery {
        pub restored: Names,
        pub confirmed: Names,
        pub published: Names,
        pub base: Option<Value>,
    }

    use super::super::{
        base::Reader, batch, owner_release::OwnerStore, request::publisher, reuse_groups,
        reuse_inputs, reuse_restore, reuse_units, worker_parent,
    };
    use crate::{
        operation_budget, poll, publication_policy::REPORT_OWNERS_ASSET, unique_json,
        worker_install,
    };
    use serde_json::{json, value::RawValue};
    use sha2::{Digest, Sha256};
    use std::{
        env,
        fs::{self, File, OpenOptions},
        io::{self, Write},
        os::unix::fs::OpenOptionsExt,
        path::{Path, PathBuf},
        time::{Duration, Instant},
    };

    fn durable(
        remote: &mut impl OwnerStore,
        source: &str,
        tag: &str,
        layout: &Value,
        original: Option<&RawValue>,
    ) -> Result<()> {
        remote.check_source(tag, source, false)?;
        matches_layout(remote, tag, layout, original)
    }

    pub(in crate::report_cache) fn matches_layout(
        remote: &mut impl OwnerStore,
        tag: &str,
        layout: &Value,
        original: Option<&RawValue>,
    ) -> Result<()> {
        let (_, rows) = remote.volume(tag, false)?.ok_or("missing Report Release")?;
        let asset = rows
            .get(REPORT_OWNERS_ASSET)
            .ok_or("missing durable Report owner layout")?;
        let mut data = match original {
            Some(raw) => batch::canonical(raw)?,
            None => batch::canonical(layout)?,
        };
        data.pop();
        let size = asset["size"].as_u64().unwrap_or_default();
        if super::identical(
            asset["state"] == "uploaded",
            size,
            data.len() as u64,
            asset["digest"] == format!("sha256:{:x}", Sha256::digest(&data)),
        ) {
            return Ok(());
        }
        let remote = remote.fetch_owners(tag, asset)?;
        // Extended owner documents preserve exact integer tokens even when
        // the selected JSON view can only represent an approximate number.
        if remote.original.as_deref().map(RawValue::get) != original.map(RawValue::get)
            || remote.layout != *layout
        {
            return Err("report reuse differs from its durable source layout".into());
        }
        Ok(())
    }

    pub(in crate::report_cache) fn local_hashes(root: &Path, name: &str) -> Result<Value> {
        let mut dir = root.to_owned();
        for part in [".lake", "build", "lean-inspector", "modules"] {
            dir.push(part);
            if !fs::symlink_metadata(&dir).is_ok_and(|m| m.is_dir()) {
                return Ok(Value::Null);
            }
        }
        let mut hashes = Vec::new();
        for suffix in [".zip", ".zip.hash", ".zip.trace"] {
            let path = dir.join(format!("{name}{suffix}"));
            if !fs::symlink_metadata(&path).is_ok_and(|m| m.is_file()) {
                return Ok(Value::Null);
            }
            let mut file = File::options()
                .read(true)
                .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
                .open(path)?;
            if !file.metadata()?.is_file() {
                return Ok(Value::Null);
            }
            let mut hash = Sha256::new();
            io::copy(&mut file, &mut hash)?;
            hashes.push(format!("{:x}", hash.finalize()));
        }
        Ok(json!(hashes))
    }

    fn checkpoint(root: &Path, temp: &Path, lane: &Lane, state: &Recovery) -> Result<()> {
        let mut modules = serde_json::Map::new();
        for name in &state.restored {
            let target = lane.targets.get(name).ok_or("unassigned restored Report")?;
            modules.insert(name.clone(),json!({"key":target["key"],"confirmed":state.confirmed.contains(name),"files":local_hashes(root,name)?}));
        }
        let bytes = batch::canonical(json!({"version":lane.plan["version"],"modules":modules}))?;
        let mask = crate::report_shard::InstallMask::block()?;
        let mut pending = tempfile::NamedTempFile::new_in(temp)?;
        pending.write_all(&bytes)?;
        pending.flush()?;
        mask.check()?;
        pending.persist(temp.join("local-report-reuse.json"))?;
        Ok(())
    }

    fn settle(
        root: &Path,
        temp: &Path,
        lane: &Lane,
        state: &mut Recovery,
        saved: &Names,
    ) -> Result<bool> {
        let writes = lane.scope["unit_ids"]
            .as_object()
            .ok_or("missing Report writes")?;
        let groups = lane.plan["shards"]
            .as_object()
            .ok_or("missing Report owners")?;
        for slot in saved {
            if !writes.contains_key(slot) {
                return Err("unexpected Report unit confirmation".into());
            }
            for name in lane.plan["report_units"][slot]["members"]
                .as_array()
                .ok_or("invalid Report unit")?
            {
                state
                    .confirmed
                    .insert(name.as_str().ok_or("invalid Report member")?.to_owned());
            }
        }
        if state
            .published
            .iter()
            .any(|name| !groups.contains_key(name))
        {
            return Err("unexpected Report shard confirmation".into());
        }
        fn sorted(keys: &serde_json::Map<String, Value>) -> Vec<&str> {
            let mut names = keys.keys().map(String::as_str).collect::<Vec<_>>();
            names.sort_unstable();
            names
        }
        let (complete, save) = super::settlement(
            &saved.iter().map(String::as_str).collect::<Vec<_>>(),
            &sorted(writes),
            &state
                .published
                .iter()
                .map(String::as_str)
                .collect::<Vec<_>>(),
            &sorted(groups),
            !state.restored.is_empty(),
        );
        if save {
            checkpoint(root, temp, lane, state)?;
        }
        println!(
            "Report reuse confirmed {}/{} units and {}/{} physical shards.",
            saved.len(),
            writes.len(),
            state.published.len(),
            groups.len()
        );
        Ok(complete)
    }

    fn recover(
        root: &Path,
        temp: &Path,
        lane: &Lane,
        reports: &mut Reader,
        compiler: &mut Reader,
        report_deadline: Instant,
        compiler_deadline: Instant,
    ) -> Result<bool> {
        let mut state = reuse_restore::recover(
            root,
            lane,
            reports,
            compiler,
            report_deadline,
            compiler_deadline,
        )?;
        reuse_groups::publish(root, lane, &mut state, reports, report_deadline, None)?;
        let saved = reuse_units::save(root, lane, &state.restored)?;
        settle(root, temp, lane, &mut state, &saved)
    }

    pub(in crate::report_cache) fn parent_answer(reply: &Value) -> Option<bool> {
        let action = reply["action"].as_str().unwrap_or_default();
        let field = if action == "handoff" {
            "status"
        } else {
            "recheck"
        };
        let count = reply.as_object().map_or(0, serde_json::Map::len);
        let status = reply[field].as_str().unwrap_or_default();
        super::handoff(
            count,
            action.as_bytes(),
            status.as_bytes(),
            reply.get(field) == Some(&Value::Null),
        )
    }

    fn result(reply: &Value, recover: impl FnOnce() -> Result<bool>) -> Result<bool> {
        match parent_answer(reply) {
            Some(true) => Ok(true),
            Some(false) => match recover() {
                Ok(done) => Ok(done),
                Err(e) if reuse_restore::fatal(&*e) || reuse_units::fatal(&*e) => Err(e),
                Err(e) => {
                    println!("Report reuse incomplete; continuing with source-pinned setup: {e}");
                    Ok(false)
                }
            },
            _ => Err("invalid report-worker-parent response".into()),
        }
    }

    fn process(temp: &Path, execution: &Value, original: Option<&RawValue>) -> Result<bool> {
        if execution.get("reuse").is_none() {
            return Ok(false);
        }
        let root = fs::canonicalize(env::var_os("GITHUB_WORKSPACE").ok_or("missing workspace")?)?;
        let plan = unique_json::decode(&fs::read(temp.join("report-progress/module-plan.json"))?)?;
        let source = env::var("SOURCE")?;
        // The assignment uses the integer value. The parent reader also checks
        // the exact environment spelling before sending its first request.
        let number = |key: &str| -> Result<u128> {
            crate::coordinator::workflow_number(&env::var(key)?)
                .ok_or_else(|| format!("invalid {key}").into())
        };
        let run = u64::try_from(number("PARENT_RUN")?)?;
        let attempt = u64::try_from(number("PARENT_ATTEMPT")?)?;
        let lane = usize::try_from(number("LANE")?)?;
        let timeout = env::var_os("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS");
        let seconds =
            operation_budget::operation_timeout(timeout.as_ref().map(|s| s.as_encoded_bytes()))
                .ok_or("STRATALINT_LEAN_CACHE_RELEASE_TIMEOUT_SECONDS must be 1..21600")?;
        let budget = Duration::from_secs(seconds.into());
        let report_deadline = Instant::now() + budget;
        let compiler_deadline = Instant::now() + budget;
        let mut r = None;
        let reports = Reader::for_worker(&mut r, report_deadline)?;
        reports.reuse_catalogs();
        let assigned = reuse_inputs::checked(
            &root,
            execution,
            &plan,
            &source,
            run,
            attempt,
            lane,
            |tag, layout| durable(reports, &source, tag, layout, original),
        )?;
        let bound = super::super::worker_parent::parent()?;
        if bound != (run, attempt) {
            return Err("changed Report worker parent".into());
        }
        let mut c = None;
        let compiler = Reader::for_worker(&mut c, compiler_deadline)?;
        let record = compiler.worker_parent(run)?;
        let version = plan["version"].as_str().ok_or("missing compiler version")?;
        let reply = worker_parent::decide(&record, run, attempt, None, || {
            compiler.worker_published(version)
        })?;
        if let Some(status) = reply["status"].as_str() {
            println!(
                "Compiler {version} ({run}/{attempt}) {status}. Handing off to final publication."
            );
        }
        result(&reply, || {
            recover(
                &root,
                temp,
                &assigned,
                reports,
                compiler,
                report_deadline,
                compiler_deadline,
            )
        })
    }

    // The supervisor owns the scratch tree across the entire lane, including
    // uninterruptible network reads and the waits between cache attempts.
    // Its child must perform every authority and assignment check itself.
    pub(in crate::report_cache) fn supervised<F: FnOnce() -> Result<()>>(
        marker: &str,
        verb: &str,
        child: impl FnOnce() -> Result<()>,
        on_cancel: impl FnOnce() -> Result<F>,
    ) -> Result<()> {
        supervised_in(marker, verb, child, |command| {
            let cleanup = on_cancel()?;
            let scratch = tempfile::Builder::new()
                .prefix(&format!("{verb}-"))
                .tempdir()?;
            command.args(env::args_os().skip(1));
            Ok((scratch, cleanup))
        })
    }

    // Report checkout also needs the supervisor to own a frozen PR selection
    // and the installation stage, which must be on the checkout filesystem.
    pub(in crate::report_cache) fn supervised_in<F: FnOnce() -> Result<()>>(
        marker: &str,
        verb: &str,
        child: impl FnOnce() -> Result<()>,
        prepare: impl FnOnce(&mut std::process::Command) -> Result<(tempfile::TempDir, F)>,
    ) -> Result<()> {
        if let Some(id) = env::var_os(marker) {
            let parent = rustix::process::getppid().ok_or("missing Report supervisor")?;
            if id != std::ffi::OsStr::new(&parent.as_raw_nonzero().get().to_string()) {
                return Err("changed Report supervisor".into());
            }
            return child();
        }
        let mask = crate::report_shard::InstallMask::block()?;
        let mut command = std::process::Command::new(env::current_exe()?);
        let (scratch, cleanup) = prepare(&mut command)?;
        command
            .env(marker, std::process::id().to_string())
            .env("TMPDIR", scratch.path().canonicalize()?);
        let result = crate::coordinator_io::supervised(&mask, &mut command, verb);
        if mask.pending()?.is_some() {
            cleanup()?;
        }
        scratch.close()?;
        result?;
        mask.check()?;
        Ok(())
    }

    pub(crate) fn run() -> Result<()> {
        supervised(
            "TRURETURING_REPORT_REUSE_PARENT",
            "report-reuse",
            publish_result,
            || Ok(|| Ok(())),
        )
    }

    fn publish_result() -> Result<()> {
        let done = worker()?;
        let mut out = OpenOptions::new()
            .append(true)
            .create(true)
            .open(env::var_os("GITHUB_OUTPUT").ok_or("missing GITHUB_OUTPUT")?)?;
        writeln!(out, "complete={done}")?;
        out.flush()?;
        Ok(())
    }

    fn worker() -> Result<bool> {
        let get = |k: &str| env::var(k).unwrap_or_default();
        if !super::authorized(
            poll::authorized(
                publisher(&get, &get("GITHUB_EVENT_NAME")),
                get("SOURCE").as_bytes(),
            ),
            get("INPUT_OPERATION").as_bytes(),
        ) {
            return Err("expected a protected Report reuse worker".into());
        }
        env::var_os("GITHUB_RUN_ID").ok_or("missing GITHUB_RUN_ID")?;
        env::var_os("GITHUB_RUN_ATTEMPT").ok_or("missing GITHUB_RUN_ATTEMPT")?;
        let worker =
            env::var_os("TRURETURING_REPORT_WORKER_RUNTIME").ok_or("missing Report worker")?;
        worker_install::observe(Path::new(&worker))?;
        let temp = PathBuf::from(env::var_os("RUNNER_TEMP").ok_or("missing RUNNER_TEMP")?);
        let bytes = fs::read(temp.join("report-progress/report-plan.json"))?;
        let (execution, original) =
            crate::handoff::decode_execution(serde_json::from_slice(&bytes)?)?;
        drop(bytes);
        process(&temp, &execution, original.as_deref())
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use crate::report_cache::{
            owner_release_tests::{layout, Call::*, Store, ASSET, SOURCE},
            unit_install::Cancelled,
        };

        #[test]
        fn matches_durable_bytes_or_reads_the_exact_asset_once() -> Result<()> {
            let tag = format!("lean-modules-{SOURCE}-report");
            let plan = layout(1);
            let mut canonical = Store::from_body(serde_json::to_vec(&plan)?);
            durable(&mut canonical, SOURCE, &tag, &plan, None)?;
            assert_eq!(canonical.take_calls(), [Lookup]);
            let mut historical = Store::from_body(serde_json::to_vec_pretty(&plan)?);
            durable(&mut historical, SOURCE, &tag, &plan, None)?;
            assert_eq!(historical.take_calls(), [Lookup, Fetch(ASSET)]);
            let mut changed = Store::from_body(serde_json::to_vec(&layout(2))?);
            assert!(durable(&mut changed, SOURCE, &tag, &plan, None).is_err());
            assert_eq!(changed.take_calls(), [Lookup, Fetch(ASSET)]);
            assert!(durable(&mut Store::default(), SOURCE, &tag, &plan, None).is_err());
            assert!(durable(&mut Store::existing(), SOURCE, &tag, &plan, None).is_err());
            Ok(())
        }

        #[test]
        fn exact_durable_identity_includes_historical_extensions() -> Result<()> {
            let tag = format!("lean-modules-{SOURCE}-report");
            let body = |value: &str| {
                layout(1).to_string().replacen(
                    '{',
                    &format!(
                        "{{\"metadata\":{}{}{},",
                        "[".repeat(130),
                        value,
                        "]".repeat(130)
                    ),
                    1,
                )
            };
            let assigned = body("18446744073709551616");
            let plan = format!("{{\"layout\":{assigned}}}");
            let (execution, original) =
                crate::handoff::decode_execution(serde_json::from_str(&plan)?)?;
            let mut durable_store = Store::from_body(assigned.into_bytes());
            durable(
                &mut durable_store,
                SOURCE,
                &tag,
                &execution["layout"],
                original.as_deref(),
            )?;
            assert_eq!(durable_store.take_calls(), [Lookup, Fetch(ASSET)]);
            let mut changed = Store::from_body(body("18446744073709551617").into_bytes());
            assert!(durable(
                &mut changed,
                SOURCE,
                &tag,
                &execution["layout"],
                original.as_deref()
            )
            .is_err());
            assert_eq!(changed.take_calls(), [Lookup, Fetch(ASSET)]);
            Ok(())
        }

        #[test]
        fn only_a_valid_continue_decision_runs_recovery() -> Result<()> {
            for status in ["success", "published"] {
                assert!(result(
                    &json!({"action":"handoff","status":status}),
                    || panic!()
                )?);
            }
            assert!(result(&json!({"action":"handoff","status":"failure"}), || panic!()).is_err());
            assert!(result(&Value::Null, || panic!()).is_err());
            for invalid in [
                json!({"action":"handoff","status":"success","extra":false}),
                json!({"action":"continue"}),
                json!({"action":"continue","recheck":null,"status":null}),
                json!({"action":"continue","recheck":"success"}),
                json!({"action":"continue","recheck":"published"}),
                json!({"action":"continue","recheck":""}),
                json!({"action":"continue","recheck":0}),
            ] {
                assert!(result(&invalid, || panic!("unexpected recovery")).is_err());
            }
            assert!(result(
                &json!({"action":"continue","recheck":"failure"}),
                || Ok(true)
            )?);
            let reply = json!({"action":"continue","recheck":null});
            assert!(!result(&reply, || Err("unavailable".into()))?);
            assert!(result(&reply, || Err(Cancelled.into()))
                .unwrap_err()
                .is::<Cancelled>());
            Ok(())
        }

        #[test]
        fn only_partial_progress_replaces_the_checkpoint() -> Result<()> {
            let tmp = tempfile::tempdir()?;
            let root = tmp.path();
            let dir = root.join(".lake/build/lean-inspector/modules");
            fs::create_dir_all(&dir)?;
            let mut hashes = Vec::new();
            for name in ["A.zip", "A.zip.hash", "A.zip.trace"] {
                fs::write(dir.join(name), name)?;
                hashes.push(format!("{:x}", Sha256::digest(name.as_bytes())));
            }
            std::os::unix::fs::symlink(dir.join("A.zip"), dir.join("B.zip"))?;
            let lane = Lane {
                source: SOURCE.into(),
                lane: 0,
                width: 1,
                scope: json!({"unit_ids":{"unit":"id"}}),
                modules: Value::Null,
                targets: json!({"A":{"key":"a"},"B":{"key":"b"}}),
                plan: json!({"version":"tag","shards":{"one":{}},"report_units":{"unit":{"members":["A"]}}}),
            };
            let path = root.join("local-report-reuse.json");
            fs::write(&path, b"old")?;
            let mut state = Recovery::default();
            assert!(!settle(root, root, &lane, &mut state, &Names::new())?);
            assert_eq!(fs::read(&path)?, b"old");
            state.restored = Names::from(["A".into(), "B".into()]);
            let saved = Names::from(["unit".into()]);
            assert!(!settle(root, root, &lane, &mut state, &saved)?);
            let checkpoint = batch::canonical(json!({"version":"tag","modules":{
                "A":{"key":"a","confirmed":true,"files":hashes},
                "B":{"key":"b","confirmed":false,"files":null}}}))?;
            assert_eq!(fs::read(&path)?, checkpoint);
            state.published.insert("other".into());
            assert!(settle(root, root, &lane, &mut state, &saved).is_err());
            state.published = Names::from(["one".into()]);
            assert!(settle(
                root,
                root,
                &lane,
                &mut state,
                &Names::from(["other".into()])
            )
            .is_err());
            assert!(settle(root, root, &lane, &mut state, &saved)?);
            assert_eq!(fs::read(path)?, checkpoint);
            assert_eq!(
                super::super::settlement(&["A"], &["B"], &[], &[], true),
                (false, true)
            );
            assert_eq!(
                super::super::settlement(&[], &[], &["A"], &["B"], false),
                (false, false)
            );
            Ok(())
        }
    }
}

#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (allowed && role@ == "reuse".spec_bytes()),
))]
fn authorized(allowed: bool, role: &[u8]) -> bool {
    allowed && crate::publication_policy::equal_bytes(role, "reuse".as_bytes())
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (uploaded && size > 0 && size <= 134217728 && size==bytes && matches),
))]
fn identical(uploaded: bool, size: u64, bytes: u64, matches: bool) -> bool {
    uploaded && size > 0 && size <= 134217728 && size == bytes && matches
}

// Compare the canonical order of unique keys. Equal cardinality alone
// cannot distinguish a missing receipt from a receipt for a different lane.
#[cfg(verus_keep_ghost)]
verus! {
    pub(super) open spec fn matches_all(actual: Seq<&str>, expected: Seq<&str>) -> bool {
        actual.len() == expected.len() &&
            forall|i:int| 0 <= i < actual.len() ==>
                #[trigger] actual[i].spec_bytes() == expected[i].spec_bytes()
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == matches_all(actual@, expected@),
))]
fn confirmed(actual: &[&str], expected: &[&str]) -> bool {
    if actual.len() != expected.len() {
        return false;
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= actual.len(), actual.len() == expected.len(),
            forall|j:int| 0 <= j < i ==>
                #[trigger] actual@[j].spec_bytes() == expected@[j].spec_bytes(),
        decreases actual.len() - i,
    ))]
    while i < actual.len() {
        if !crate::publication_policy::equal_bytes(actual[i].as_bytes(), expected[i].as_bytes()) {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    r.0 == (matches_all(saved@,writes@) && matches_all(published@,owners@)),
    r.1 == (installed && !r.0),
))]
pub(super) fn settlement(
    saved: &[&str],
    writes: &[&str],
    published: &[&str],
    owners: &[&str],
    installed: bool,
) -> (bool, bool) {
    let done = confirmed(saved, writes) && confirmed(published, owners);
    (done, installed && !done)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result == Some(true) <==> (count == 2 && action@ == "handoff".spec_bytes() && !null &&
        (status@ == "success".spec_bytes() || status@ == "published".spec_bytes())),
    result == Some(false) <==> (count == 2 && action@ == "continue".spec_bytes() &&
        (null || (status.len() > 0 && status@ != "success".spec_bytes() && status@ != "published".spec_bytes()))),
))]
fn handoff(count: usize, action: &[u8], status: &[u8], null: bool) -> Option<bool> {
    use crate::publication_policy::equal_bytes;
    let done =
        equal_bytes(status, "success".as_bytes()) || equal_bytes(status, "published".as_bytes());
    if count != 2 {
        None
    } else if equal_bytes(action, "handoff".as_bytes()) && !null && done {
        Some(true)
    } else if equal_bytes(action, "continue".as_bytes()) && (null || (!status.is_empty() && !done))
    {
        Some(false)
    } else {
        None
    }
}
