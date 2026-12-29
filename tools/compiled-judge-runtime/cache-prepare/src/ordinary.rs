//! Preparation for the registered Report modules, before the prebuilt reader.
use std::collections::BTreeSet;
#[cfg(verus_keep_ghost)]
use vstd::{laws_cmp::obeys_cmp, prelude::*};

#[cfg(verus_keep_ghost)]
verus! {
    pub(crate) open spec fn letter(b: u8) -> bool {
        65 <= b <= 90 || 97 <= b <= 122
    }

    pub(crate) open spec fn valid_byte(name: Seq<u8>, j: int) -> bool {
        let b = name[j];
        if j == 0 || name[j-1] == 47 {
            letter(b)
        } else {
            letter(b) || 48 <= b <= 57 || b == 95 || b == 46 ||
                (b == 47 && j + 1 < name.len() && forall|k:int| 0 <= k < j ==> #[trigger] name[k] != 47)
        }
    }
}

// Package and target names have the same grammar. A slash must be unique,
// followed by another name and absent from the first position.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok <==> name.len() > 0 && (forall|j:int| 0 <= j < name.len() ==> valid_byte(name@,j)),
))]
#[expect(
    clippy::manual_range_contains,
    reason = "Verus checks the inclusive byte comparisons directly"
)]
pub(crate) fn target(name: &[u8]) -> bool {
    if name.is_empty() {
        return false;
    }
    let mut slash = false;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 0 < name.len(), i <= name.len(),
            forall|j:int| 0 <= j < i ==> valid_byte(name@,j),
            !slash <==> (forall|j:int| 0 <= j < i ==> #[trigger] name@[j] != 47),
        decreases name.len() - i,
    ))]
    while i < name.len() {
        let b = name[i];
        let letter = (65 <= b && b <= 90) || (97 <= b && b <= 122);
        let first = i == 0 || name[i - 1] == 47;
        if !letter
            && (first
                || !((48 <= b && b <= 57)
                    || b == 95
                    || b == 46
                    || (b == 47 && i + 1 < name.len() && !slash)))
        {
            #[cfg(verus_keep_ghost)]
            proof! { assert(!valid_byte(name@,i as int)); }
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! { assert(valid_byte(name@,i as int)); }
        slash = slash || b == 47;
        i += 1;
    }
    true
}

// The standard library supplies string order and ordered iteration. The
// production set contains every supplied name and each fixed tool exactly once.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires obeys_cmp::<K>(),
    ensures result@ == names@.to_set().insert(tools.0).insert(tools.1).insert(tools.2),
))]
fn targets<K: Ord>(names: Vec<K>, tools: (K, K, K)) -> BTreeSet<K> {
    let mut set = BTreeSet::new();
    let mut iter = names.into_iter();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant obeys_cmp::<K>(), iter@.1 == names@, 0 <= iter@.0 <= names.len(),
            set@ == names@.take(iter@.0).to_set(),
        decreases names.len() - iter@.0,
    ))]
    loop {
        let Some(name) = iter.next() else {
            #[cfg(verus_keep_ghost)]
            proof! { assert(names@.take(iter@.0) =~= names@); }
            set.insert(tools.0);
            set.insert(tools.1);
            set.insert(tools.2);
            return set;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let i=iter@.0-1;
            names@.lemma_take_succ_push(i);
            names@.take(i).lemma_push_to_set_commute(name);
        }
        set.insert(name);
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn claims<K>(rows:Seq<(K,Option<K>)>, paths:Set<K>, end:int) -> Set<K> {
        Set::new(|key:K| exists|j:int| 0<=j<end &&
            paths.contains(#[trigger] rows[j].0) && rows[j].1 == Some(key))
    }
    spec fn complete<K>(rows:Seq<(K,Option<K>)>, paths:Set<K>, end:int) -> bool {
        forall|j:int| 0<=j<end && paths.contains(#[trigger] rows[j].0) ==> rows[j].1.is_some()
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires obeys_cmp::<K>(),
    ensures result.is_some() <==> complete(rows@, paths@, rows.len() as int),
        result.is_some() ==> result.unwrap()@ == registered@.insert(template) + claims(rows@,paths@,rows.len() as int),
))]
fn obligations<K: Ord>(
    paths: &BTreeSet<K>,
    registered: BTreeSet<K>,
    template: K,
    rows: Vec<(K, Option<K>)>,
) -> Option<BTreeSet<K>> {
    let mut required = registered;
    required.insert(template);
    let mut it = rows.into_iter();
    #[cfg(verus_keep_ghost)]
    proof! {assert(claims(rows@,paths@,0) =~= Set::empty());}
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant obeys_cmp::<K>(),it@.1 == rows@,0<=it@.0<=rows.len(),
            complete(rows@,paths@,it@.0),
            required@ == registered@.insert(template) + claims(rows@,paths@,it@.0),
        decreases rows.len()-it@.0,
    ))]
    loop {
        let Some((path, claim)) = it.next() else {
            return Some(required);
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let i=it@.0-1;
            let before=claims(rows@,paths@,i);
            let after=claims(rows@,paths@,i+1);
            assert forall|key:K| #[trigger] after.contains(key) <==>
                before.contains(key) || (paths@.contains(path) && claim == Some(key)) by {
                if paths@.contains(path) && claim == Some(key) {
                    assert(paths@.contains(rows@[i].0) && rows@[i].1 == Some(key));
                }
            }
        }
        if paths.contains(&path) {
            let Some(name) = claim else {
                #[cfg(verus_keep_ghost)]
                proof! { assert(rows@[it@.0-1].1.is_none()); }
                return None;
            };
            required.insert(name);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(required@ =~= registered@.insert(template) + claims(rows@,paths@,it@.0));
        }
    }
}

// The second closure accepts the actual program result. Its precondition
// is available only for successful results of the first closure. Both
// closures and the opaque status are consumed exactly once on that path.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires first.requires(()),
        forall|status:(u8,T)| status.0 == 0 &&
            first.ensures((),Ok::<(u8,T),E>(status)) ==> #[trigger] second.requires((status,)),
    ensures first.ensures((),result) && (result.is_err() || result->Ok_0.0 != 0)
        || (exists|status:T| #[trigger] first.ensures((),Ok::<(u8,T),E>((0u8,status)))
            && second.ensures(((0u8,status),),result)),
))]
pub(crate) fn build_pair<
    T,
    E,
    F: FnOnce() -> Result<(u8, T), E>,
    G: FnOnce((u8, T)) -> Result<(u8, T), E>,
>(
    first: F,
    second: G,
) -> Result<(u8, T), E> {
    let programs = first()?;
    if programs.0 != 0 {
        return Ok(programs);
    }
    #[cfg(verus_keep_ghost)]
    proof! {assert(first.ensures((),Ok::<(u8,T),E>((0u8,programs.1))));}
    second(programs)
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (producer_is_absolute && producer_is_file),
))]
pub(crate) fn reader(producer_is_absolute: bool, producer_is_file: bool) -> bool {
    producer_is_absolute && producer_is_file
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    r.is_none() <==> !full,
    (r == Some(true)) <==> full && plan_len == 0,
    (r == Some(false)) <==> full && plan_len > 0,
))]
pub(crate) fn ordinary(full: bool, plan_len: usize) -> Option<bool> {
    if full {
        Some(plan_len == 0)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(advance => ensures
    advance <==> code == 0,
))]
fn advance(code: u8) -> bool {
    code == 0
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{
    binding, child, claim_rows, configured, requested, run, selection, verify_modules,
};
#[cfg(all(test, not(verus_keep_ghost)))]
use native::{manifest, programs};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::*;
    use crate::dispatch::{logged, Reader, Task};
    use crate::workspace::native::{command, inherit_guard, Result};
    use std::collections::BTreeMap;
    use std::env;
    use std::ffi::OsStr;
    use std::fs::{self, File};
    use std::io::ErrorKind;
    use std::path::Path;
    use std::process::Command;

    const DEFAULTS: [&str; 4] = [
        "leanInspector/LeanInformationAudit",
        "leanInspector/reportInspector",
        "leanInspectorInterface/LeanInformationAuditInterface",
        "reg/Reg",
    ];

    pub(super) fn programs(request: Option<&str>) -> Result<Vec<String>> {
        let names = match request {
            None => DEFAULTS.map(String::from).to_vec(),
            Some(raw) => serde_json::from_str::<Vec<String>>(raw)
                .map_err(|_| "invalid preparation targets")?,
        };
        if !names.iter().all(|s| target(s.as_bytes())) {
            return Err("invalid preparation targets".into());
        }
        let [discover, inspect, workspace] =
            crate::sparse::PROGRAMS.map(|(name, _)| name.to_owned());
        Ok(targets(names, (discover, inspect, workspace))
            .into_iter()
            .collect())
    }

    // A full utility read must validate even unregistered claims before
    // manifest() selects the paths registered for compilation.
    pub(crate) fn claim_rows(files: BTreeMap<String, String>) -> Result<Vec<serde_json::Value>> {
        let mut document = crate::utility_inputs::runtime::read(files)?;
        let serde_json::Value::Object(utilities) = document["utilities"].take() else {
            return Err("invalid utility input document".into());
        };
        let mut rows: Vec<_> = utilities.into_iter().collect();
        rows.sort_unstable_by(|(a, _), (b, _)| a.encode_utf16().cmp(b.encode_utf16()));
        Ok(rows.into_iter().map(|(_, row)| row).collect())
    }

    // The issued driver handled JSON decoding errors (2), but missing
    // dictionary fields escaped as a KeyError (1).
    #[derive(Debug)]
    pub(super) enum ManifestError {
        Json(serde_json::Error),
        Field(&'static str),
    }

    pub(super) fn manifest(
        modules: &BTreeMap<String, String>,
        data: &[u8],
    ) -> std::result::Result<String, ManifestError> {
        let json: serde_json::Value = serde_json::from_slice(data).map_err(ManifestError::Json)?;
        let rows = json
            .as_array()
            .ok_or(ManifestError::Field("utility rows"))?;
        let paths: BTreeSet<&str> = modules.values().map(String::as_str).collect();
        let registered = modules.keys().map(String::as_str).collect();
        // Stop decoding at the first missing path. An earlier selected
        // row may already be missing its claim and must be reported first.
        let decoded: Vec<_> = rows
            .iter()
            .map_while(|row| Some((row["modulePath"].as_str()?, row["claimModule"].as_str())))
            .collect();
        let missing_path = decoded.len() != rows.len();
        let required = obligations(
            &paths,
            registered,
            "LeanInformationAudit.TemplateEnrollment",
            decoded,
        )
        .ok_or(ManifestError::Field("claimModule"))?;
        if missing_path {
            return Err(ManifestError::Field("modulePath"));
        }
        let names: Vec<_> = required
            .into_iter()
            .map(|s| crate::build_work::quoted(s.as_ref()))
            .collect();
        Ok(format!("[{}]", names.join(", ")))
    }

    pub(crate) fn child(
        driver: &Command,
        root: &Path,
        guard: &File,
        program: impl AsRef<std::ffi::OsStr>,
    ) -> Command {
        let mut cmd = configured(driver, root, program);
        inherit_guard(&mut cmd, guard);
        cmd
    }

    pub(crate) fn configured(driver: &Command, root: &Path, program: impl AsRef<OsStr>) -> Command {
        let mut cmd = command(program);
        cmd.current_dir(root);
        for (key, value) in driver.get_envs() {
            if let Some(v) = value {
                cmd.env(key, v);
            } else {
                cmd.env_remove(key);
            }
        }
        cmd
    }

    pub(crate) fn requested() -> Result<Vec<String>> {
        let request = env::var_os("STRATALINT_LEAN_BUILD_TARGETS");
        programs(
            request
                .as_deref()
                .map(|s| s.to_str().ok_or("invalid preparation targets"))
                .transpose()?,
        )
    }

    // Use the one utility response held by the parent. The staged file can
    // change during program compilation, so bind its path and exact bytes.
    pub(crate) fn binding(path: &Path, contents: &[u8]) -> String {
        use sha2::{Digest, Sha256};
        let mut hash = Sha256::new();
        hash.update(path.as_os_str().as_encoded_bytes());
        hash.update([0]);
        hash.update(contents);
        format!("{:x}", hash.finalize())
    }

    pub(crate) fn verify_modules(path: &Path, expected: &OsStr) -> Result<()> {
        use std::io::Read;
        use std::os::unix::fs::OpenOptionsExt;
        let dir = path.parent().ok_or("missing preparation log directory")?;
        let temp = env::temp_dir().canonicalize()?;
        if dir.parent() != Some(temp.as_path())
            || !dir
                .file_name()
                .is_some_and(|name| name.as_encoded_bytes().starts_with(b"lean-programs."))
            || path.file_name() != Some(OsStr::new("compile-modules.json"))
            || dir.canonicalize()? != dir
        {
            return Err("expected the private preparation module list".into());
        }
        let mut file = File::options()
            .read(true)
            .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
            .open(path)?;
        if !file.metadata()?.is_file() {
            return Err("expected a regular preparation module list".into());
        }
        let mut contents = Vec::new();
        file.read_to_end(&mut contents)?;
        if expected != OsStr::new(&binding(path, &contents)) {
            return Err("changed preparation module list".into());
        }
        Ok(())
    }

    fn compile(
        root: &Path,
        logs: &Path,
        driver: &Command,
        guard: &File,
        producer: &Path,
        modules: &BTreeMap<String, String>,
    ) -> Result<u8> {
        let names = requested()?;
        if !reader(
            producer.is_absolute(),
            producer.is_absolute() && producer.is_file(),
        ) {
            return Err(
                format!("missing prebuilt Lean producer DLL: {}", producer.display()).into(),
            );
        }
        let mut output = Vec::new();
        let code = crate::dispatch::foreground(|| {
            crate::lake::scoped::utility(
                root,
                |program| child(driver, root, guard, program),
                driver.get_program(),
                crate::dispatch::forward_group,
                &mut output,
            )
        })?;
        if !advance(code) {
            return Ok(code);
        }
        let path = logs.join("compile-modules.json");
        let contents = match manifest(modules, &output) {
            Ok(text) => text,
            Err(ManifestError::Json(error)) => return Err(error.into()),
            Err(ManifestError::Field(key)) => {
                crate::lake::scoped::notice(format_args!(
                    "lean-report build: missing or invalid utility field '{key}'"
                ));
                return Ok(1);
            }
        };
        fs::write(&path, &contents)?;
        let reader = Reader {
            root,
            driver,
            install: guard,
            producer,
        };
        logged(logs, "programs", false, |out, err| {
            let build = |task| reader.run(task, out, err).map(|code| (code, ()));
            build_pair(
                || build(Task::Programs(&names, None)),
                |_| build(Task::Modules(&path, &contents)),
            )
            .map(|r| r.0)
        })
    }

    pub(crate) fn selection(
        root: &Path,
        profile: crate::cache_profile::Profile,
    ) -> std::io::Result<crate::inventory::Inventory> {
        crate::inventory::load_inputs(
            root,
            Some(crate::inventory::CacheProducer {
                launcher: crate::cache_profile::SHELL,
                profile: profile.inputs(),
            }),
        )
    }

    pub(crate) fn run(
        root: &Path,
        driver: &mut Command,
        guard: &File,
        producer: &Path,
        regenerate: bool,
        profile: crate::cache_profile::Profile,
    ) -> Result<u8> {
        let full = env::var_os("FULL_BUILD").as_deref() == Some(OsStr::new("1"));
        let plan = env::var_os("LEAN_CACHE_SPARSE_PLAN").unwrap_or_default();
        let normal = ordinary(full, plan.len())
            .ok_or("preparing the project cache requires FULL_BUILD=1")?;
        // Children run in the host directory. Resolve a relative TMPDIR once
        // in the caller, before creating a list that both processes validate.
        let temp = env::temp_dir().canonicalize()?;
        driver.env("TMPDIR", &temp);
        let logs = tempfile::Builder::new()
            .prefix("lean-programs.")
            .tempdir_in(&temp)?;
        let directory = logs.path().canonicalize()?;
        let work = root.join(
            env::var_os("STRATALINT_LEAN_BUILD_WORK_FILE")
                .unwrap_or_else(|| "build/lean-cache/build-work.json".into()),
        );
        match fs::remove_file(&work) {
            Err(e) if e.kind() != ErrorKind::NotFound => return Err(e.into()),
            _ => {}
        }
        let selection = selection(root, profile)?;
        let (targets, lake) = if normal {
            let lake = crate::sparse::installed_lake(root)?;
            driver.env("LAKE_BIN", &lake);
            let code = compile(
                root,
                &directory,
                driver,
                guard,
                producer,
                &selection.modules,
            )?;
            if !advance(code) {
                return Ok(code);
            }
            (vec![":moduleReports".to_owned()], lake)
        } else {
            match crate::sparse::prepare(
                root, &directory, driver, guard, producer, &plan, regenerate,
            )? {
                crate::sparse::Outcome::Finished(code) => return Ok(code),
                crate::sparse::Outcome::Reports(targets) => {
                    (targets, crate::sparse::installed_lake(root)?)
                }
            }
        };
        let activity = directory.join("native-work.jsonl");
        let phases = directory.join("native-phases.jsonl");
        fs::write(&activity, "")?;
        fs::write(&phases, "")?;
        driver
            .env("LAKE_BIN", &lake)
            .env("STRATALINT_INSPECTOR_ACTIVITY", activity)
            .env("STRATALINT_INSPECTOR_PHASES", phases)
            .arg(lake)
            .args(targets);
        let reader = Reader {
            root,
            driver,
            install: guard,
            producer,
        };
        let code = logged(&directory, "report", false, |out, err| {
            reader.run(Task::Prebuilt, out, err)
        })?;
        if !advance(code) {
            return Ok(code);
        }
        if let Err(error) = crate::build_work::record(root, &directory, &work) {
            crate::lake::scoped::notice(format_args!(
                "{} {error}",
                crate::work_policy::diagnostic(profile)
            ));
            return Ok(2);
        }
        Ok(0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cache_checks_modules_before_config_and_propagates_optional_lookup_errors() {
        use crate::inventory::load;
        use std::fs;
        use std::os::unix::fs::PermissionsExt;

        let dir = tempfile::tempdir().unwrap();
        let host = dir.path();
        let loader = "tools/scripts/report/lean-report-selection.py";
        let required = |path: &str| serde_json::json!({"pattern":path,"optional":false});
        let declaration = "lean-report-inputs.json";
        let spec = serde_json::json!({
            "schema_version":1,
            "report_modules":{"include":[required("Demo.lean"),
                {"pattern":"Blocked/optional.lean","optional":true}],"exclude":[]},
            "inspector_sources":{"include":[],"exclude":[]},
            "config_inputs":{"include":[required("lean-toolchain")],"exclude":[]},
            "producer_scopes":{
                "lean-report":{"include":[required(declaration),required(loader)],"exclude":[]},
                "scribe-content":{"include":[],"exclude":[]}
            }
        });
        fs::write(host.join(declaration), spec.to_string()).unwrap();
        let cache = || native::selection(host, crate::cache_profile::Profile::Work);
        assert!(cache().err().unwrap().to_string().contains("Demo.lean"));
        assert!(load(host)
            .err()
            .unwrap()
            .to_string()
            .contains("lean-toolchain"));

        fs::create_dir_all(host.join("tools/scripts/report")).unwrap();
        for path in [loader, "Demo.lean", "lean-toolchain"] {
            fs::write(host.join(path), "").unwrap();
        }
        let blocked = host.join("Blocked");
        fs::create_dir(&blocked).unwrap();
        fs::set_permissions(&blocked, fs::Permissions::from_mode(0o000)).unwrap();
        let probe = blocked
            .join("optional.lean")
            .symlink_metadata()
            .unwrap_err()
            .kind();
        let outcome = cache();
        fs::set_permissions(&blocked, fs::Permissions::from_mode(0o700)).unwrap();
        if probe == std::io::ErrorKind::PermissionDenied {
            assert_eq!(outcome.err().unwrap().kind(), probe);
        } else {
            // Privileged test users can traverse the directory.
            assert_eq!(probe, std::io::ErrorKind::NotFound);
            assert!(outcome.is_ok());
        }
        assert_eq!(cache().unwrap().modules.len(), 1);
        let mut ordered = spec;
        ordered["config_inputs"]["include"] = serde_json::json!([
            required("lean-toolchain"),
            required("*.lean"),
            required("A.lean")
        ]);
        fs::write(host.join("A.lean"), "").unwrap();
        fs::write(host.join(declaration), ordered.to_string()).unwrap();
        assert_eq!(
            cache().unwrap().config,
            ["lean-toolchain", "A.lean", "Demo.lean"]
        );
        assert_eq!(
            load(host).unwrap().config,
            ["A.lean", "Demo.lean", "lean-toolchain"]
        );
    }

    #[test]
    fn only_the_native_producer_uses_the_selected_installed_profile() {
        use crate::cache_profile::{Profile, SHELL};
        use crate::inventory::load;
        use serde_json::json;
        use std::{fs, os::unix::fs::symlink};

        let temp = tempfile::tempdir().unwrap();
        let host = temp.path();
        let declaration = host.join("lean-report-inputs.json");
        let loader = "tools/scripts/report/lean-report-selection.py";
        let required = |p: &str| json!({"pattern":p,"optional":false});
        let mut spec = json!({
            "schema_version":1,
            "report_modules":{"include":[required("Demo.lean")],"exclude":[]},
            "inspector_sources":{"include":[],"exclude":[]},
            "config_inputs":{"include":[],"exclude":[]},
            "producer_scopes":{
                "lean-report":{"include":[required("lean-report-inputs.json"),required(loader),
                    required(SHELL),required("later")],"exclude":[]},
                "scribe-content":{"include":[],"exclude":[]}
            }
        });
        let save = |spec: &serde_json::Value| fs::write(&declaration, spec.to_string()).unwrap();
        save(&spec);
        for path in [loader, "Demo.lean", "later", Profile::Work.inputs()] {
            let file = host.join(path);
            fs::create_dir_all(file.parent().unwrap()).unwrap();
            fs::write(file, "input").unwrap();
        }
        let shell = host.join(SHELL);
        fs::create_dir_all(shell.parent().unwrap()).unwrap();
        let work = || native::selection(host, Profile::Work);
        let failure = |result: std::io::Result<crate::inventory::Inventory>, path: &str| {
            let diagnostic = result.err().unwrap().to_string();
            assert!(diagnostic.contains(path), "{diagnostic}");
        };
        assert_eq!(work().unwrap().modules["Demo"], "Demo.lean");
        failure(load(host), SHELL);
        fs::write(&shell, "unused by cache").unwrap();
        assert!(load(host).is_ok());
        let prepare = || native::selection(host, Profile::Prepare);
        let file = host.join(Profile::Prepare.inputs());
        failure(prepare(), Profile::Prepare.inputs());
        symlink(host.join(Profile::Work.inputs()), &file).unwrap();
        failure(prepare(), "symlink");
        fs::remove_file(&file).unwrap();
        fs::write(&file, "prepare").unwrap();
        fs::remove_file(&shell).unwrap();
        assert!(prepare().is_ok());
        symlink(&file, &shell).unwrap();
        failure(work(), "symlink");
        fs::remove_file(&shell).unwrap();

        for excluded in [SHELL, Profile::Work.inputs()] {
            spec["producer_scopes"]["lean-report"]["exclude"] = json!([excluded]);
            save(&spec);
            failure(work(), excluded);
        }
        spec["producer_scopes"]["lean-report"]["exclude"] = json!([]);
        for path in [
            "other/lean-cache-run.sh",
            "tools/scripts/worktree/lean-cache-*.sh",
        ] {
            spec["producer_scopes"]["lean-report"]["include"][2] = required(path);
            save(&spec);
            failure(work(), path);
        }
        spec["producer_scopes"]["lean-report"]["include"][2] = required(SHELL);
        spec["producer_scopes"]["lean-report"]["include"][2]["optional"] = json!(true);
        save(&spec);
        fs::remove_file(&file).unwrap();
        assert!(prepare().is_ok());
        spec["producer_scopes"]["lean-report"]["include"][2] = required(SHELL);
        spec["config_inputs"]["include"] = json!([required(SHELL)]);
        save(&spec);
        failure(work(), SHELL);
        spec["config_inputs"]["include"] = json!([]);
        save(&spec);
        fs::remove_file(host.join("later")).unwrap();
        failure(work(), "later");
        fs::write(host.join("later"), "").unwrap();
        assert!(work().is_ok());
    }

    #[test]
    fn private_module_list_is_bound_to_the_generated_path_and_bytes() -> std::io::Result<()> {
        use std::{ffi::OsStr, fs, os::unix::fs::symlink};
        let temp = tempfile::Builder::new()
            .prefix("lean-programs.")
            .tempdir()?;
        let root = temp.path().canonicalize()?;
        let path = root.join("compile-modules.json");
        let bytes = br#"["Claim", "Demo"]"#;
        let expected = binding(&path, bytes);
        let verify = || verify_modules(&path, OsStr::new(&expected));
        assert!(verify().is_err());
        fs::write(&path, bytes)?;
        assert!(verify().is_ok());
        let other = root.join("unexpected.json");
        fs::write(&other, bytes)?;
        assert!(verify_modules(&other, OsStr::new(&binding(&other, bytes))).is_err());
        assert!(verify_modules(&path, OsStr::new(&binding(&other, bytes))).is_err());
        fs::write(&path, b"[]")?;
        assert!(verify().is_err());
        fs::remove_file(&path)?;
        symlink(&other, &path)?;
        assert!(verify().is_err());
        fs::remove_file(&path)?;
        fs::create_dir(&path)?;
        assert!(verify().is_err());
        fs::remove_dir(&path)?;
        fs::write(&path, bytes)?;
        assert!(verify().is_ok());
        Ok(())
    }

    #[test]
    fn program_failure_prevents_the_module_command() {
        let call = |modules: bool| -> Result<(u8, bool), ()> {
            assert!(!modules);
            Ok((17, false))
        };
        assert_eq!(build_pair(|| call(false), |_| call(true)), Ok((17, false)));
        let error = |modules: bool| -> Result<(u8, bool), &str> {
            assert!(!modules);
            Err("launch")
        };
        assert_eq!(build_pair(|| error(false), |_| error(true)), Err("launch"));
        let run = |modules: bool| -> Result<(u8, bool), ()> {
            Ok((if modules { 18 } else { 0 }, modules))
        };
        assert_eq!(
            build_pair(
                || run(false),
                |status| {
                    assert_eq!(status, (0, false));
                    run(true)
                }
            ),
            Ok((18, true))
        );
    }

    #[test]
    fn programs_follow_the_preparation_grammar_and_keep_all_tools() {
        for name in ["A", "file.1_", "Pkg/Tool.2", "A..", "A_/X_"] {
            assert!(target(name.as_bytes()), "{name}");
        }
        for name in [
            "", "_A", "/A", "A/", "A/B/C", "A/1", "A-b", "a b", "a\n", "Å",
        ] {
            assert!(!target(name.as_bytes()), "{name}");
        }
        let tools = [
            "leanInspector/inputDiscovery",
            "leanInspector/reportInspector",
            "leanInspector/reportWorkspace",
        ];
        assert_eq!(programs(Some("[]")).unwrap(), tools);
        assert_eq!(
            programs(Some(r#"["Z","Z","leanInspector/inputDiscovery"]"#)).unwrap(),
            ["Z", tools[0], tools[1], tools[2]]
        );
        assert_eq!(programs(None).unwrap().len(), 6);
        for bad in ["{}", "[false]", r#"["bad/9"]"#, "null", ""] {
            assert!(programs(Some(bad)).is_err());
        }
    }

    fn header(claim: &str) -> String {
        format!(
            "/- GID: D5/S0/Proof/One\n   generality: I\n   mirror-B: none\n   mirror-E: none\n   anchors: []\n   utility: kind=checker; basis=refutes=task:D5-T0123; result=D5/S0/Proof/One.result; claim=D5/S0/Proof/{claim}.α\n   digest: test -/\n"
        )
    }

    #[test]
    fn full_snapshot_yields_one_ordered_document_before_registered_selection() {
        use std::collections::BTreeMap;
        let files = BTreeMap::from([
            ("D5/\u{e000}.lean".into(), header("Unused")),
            ("D5/\u{10000}.lean".into(), header("Unused")),
            ("D5/S0/Proof/One.lean".into(), header("Goal")),
            ("D5/S0/Proof/Two.lean".into(), header("Goal")),
            ("D5/S0/Proof/Bad.lean".into(), header("bad-name")),
            ("D5/S0/Proof/Goal.lean".into(), "abc".into()),
            ("D5/S0/Proof/Unused.lean".into(), "".into()),
            ("Reg/Other.lean".into(), header("Absent")),
        ]);
        let rows = claim_rows(files).unwrap();
        assert_eq!(rows.len(), 4);
        assert_eq!(rows[0]["modulePath"], "D5/S0/Proof/One.lean");
        assert_eq!(
            rows[0]["claimSourceSha256"],
            "sha256:ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
        );
        assert_eq!(rows[0]["claimSelector"], "α");
        assert_eq!(rows[2]["modulePath"], "D5/\u{10000}.lean");
        assert_eq!(rows[3]["modulePath"], "D5/\u{e000}.lean");
        let registered = BTreeMap::from([
            ("D5.S0.Proof.One".into(), "D5/S0/Proof/One.lean".into()),
            ("D5.S0.Proof.Two".into(), "D5/S0/Proof/Two.lean".into()),
        ]);
        let document = serde_json::to_vec(&rows).unwrap();
        assert_eq!(
            manifest(&registered, &document).unwrap(),
            r#"["D5.S0.Proof.Goal", "D5.S0.Proof.One", "D5.S0.Proof.Two", "LeanInformationAudit.TemplateEnrollment"]"#
        );
    }

    #[test]
    fn missing_claim_fails_in_ordinal_order_even_before_path_filtering() {
        let files = std::collections::BTreeMap::from([
            ("D5/\u{e000}.lean".into(), header("Second")),
            ("D5/\u{10000}.lean".into(), header("First")),
        ]);
        assert_eq!(
            claim_rows(files).unwrap_err().to_string(),
            "missing claim source: D5/S0/Proof/First.lean"
        );
    }

    #[test]
    fn only_claims_owned_by_selected_paths_join_the_registered_modules() {
        let input =
            std::collections::BTreeMap::from([("Demo".to_string(), "Demo.lean".to_string())]);
        assert_eq!(
            manifest(&input, b"[]").unwrap(),
            r#"["Demo", "LeanInformationAudit.TemplateEnrollment"]"#
        );
        let bytes = br#"[{"modulePath":"Demo.lean","claimModule":"A"},
            {"modulePath":"Demo.lean","claimModule":"A"},
            {"modulePath":"Demo.lean","claimModule":"Demo"},
            {"modulePath":"Other.lean","claimModule":"B"},
            {"modulePath":"Other.lean"}]"#;
        assert_eq!(
            manifest(&input, bytes).unwrap(),
            r#"["A", "Demo", "LeanInformationAudit.TemplateEnrollment"]"#
        );
        assert!(matches!(
            manifest(&input, b"{"),
            Err(native::ManifestError::Json(_))
        ));
        assert!(matches!(
            manifest(
                &input,
                br#"[{"modulePath":"Other.lean"},{"modulePath":"Demo.lean"}]"#
            ),
            Err(native::ManifestError::Field("claimModule"))
        ));
        assert!(matches!(
            manifest(&input, br#"[{"modulePath":"Demo.lean"},{}]"#),
            Err(native::ManifestError::Field("claimModule"))
        ));
        assert!(matches!(
            manifest(&input, br#"[{},{"modulePath":"Demo.lean"}]"#),
            Err(native::ManifestError::Field("modulePath"))
        ));
        for bad in [
            "{}",
            "[{}]",
            r#"[{"modulePath":"Demo.lean"}]"#,
            r#"[{"modulePath":"Demo.lean","claimModule":1}]"#,
        ] {
            assert!(manifest(&input, bad.as_bytes()).is_err());
        }
    }
}
