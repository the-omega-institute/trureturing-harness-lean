//! Preparation for the registered Report modules, before the prebuilt reader.
use std::collections::BTreeSet;
#[cfg(verus_keep_ghost)]
use vstd::{laws_cmp::obeys_cmp, prelude::*};

#[cfg(verus_keep_ghost)]
verus! {
    spec fn letter(b: u8) -> bool {
        65 <= b <= 90 || 97 <= b <= 122
    }

    spec fn valid_byte(name: Seq<u8>, j: int) -> bool {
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
fn target(name: &[u8]) -> bool {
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

// Ignore an unselected row even if it has no claim. For a selected row,
// require the claim and prove the exact union with all previous obligations.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires obeys_cmp::<K>(),
    ensures match result {
        None => paths@.contains(path) && claim.is_none(),
        Some(names) => if paths@.contains(path) {
            claim.is_some() && names@ == required@.insert(claim.unwrap())
        } else {
            names@ == required@
        },
    },
))]
fn add_claim<K: Ord>(
    paths: &BTreeSet<K>,
    mut required: BTreeSet<K>,
    path: K,
    claim: Option<K>,
) -> Option<BTreeSet<K>> {
    if paths.contains(&path) {
        required.insert(claim?);
    }
    Some(required)
}

// A launch error or a nonzero first status stops the two-command phase.
// Preserve the selected child's original wait status for its exit log.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires launch.requires((false,)), launch.requires((true,)),
    ensures launch.ensures((false,),result) && (result.is_err() || result->Ok_0.0 != 0)
        || (exists|first:T| #[trigger] launch.ensures((false,),Ok::<(u8,T),E>((0u8,first)))
            && launch.ensures((true,),result)),
))]
fn build_pair<T, E, F: Fn(bool) -> Result<(u8, T), E>>(launch: F) -> Result<(u8, T), E> {
    let programs = launch(false)?;
    if programs.0 == 0 {
        #[cfg(verus_keep_ghost)]
        proof! { assert(launch.ensures((false,),Ok::<(u8,T),E>((0u8,programs.1)))); }
        launch(true)
    } else {
        Ok(programs)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (producer_is_absolute && producer_is_file),
))]
fn reader(producer_is_absolute: bool, producer_is_file: bool) -> bool {
    producer_is_absolute && producer_is_file
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures
    r.is_none() <==> !full,
    (r == Some(true)) <==> full && plan_len == 0,
    (r == Some(false)) <==> full && plan_len > 0,
))]
fn ordinary(full: bool, plan_len: usize) -> Option<bool> {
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
pub(crate) use native::run;
#[cfg(all(test, not(verus_keep_ghost)))]
use native::{manifest, programs};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::*;
    use crate::workspace::native::{
        command, exit_status, inherit_guard, run_driver, Result, CACHE_LAUNCHER,
    };
    use std::collections::BTreeMap;
    use std::env;
    use std::ffi::OsStr;
    use std::fs::{self, File};
    use std::io::{self, ErrorKind};
    use std::os::unix::process::ExitStatusExt;
    use std::path::Path;
    use std::process::{Command, Stdio};

    const DEFAULTS: [&str; 4] = [
        "leanInspector/LeanInformationAudit",
        "leanInspector/reportInspector",
        "leanInspectorInterface/LeanInformationAuditInterface",
        "reg/Reg",
    ];
    const TOOLS: [&str; 3] = [
        "leanInspector/inputDiscovery",
        "leanInspector/reportInspector",
        "leanInspector/reportWorkspace",
    ];

    pub(super) fn programs(request: Option<&str>) -> Result<Vec<String>> {
        let mut names = match request {
            None => DEFAULTS.map(String::from).to_vec(),
            Some(raw) => serde_json::from_str::<Vec<String>>(raw)
                .map_err(|_| "invalid preparation targets")?,
        };
        if !names.iter().all(|s| target(s.as_bytes())) {
            return Err("invalid preparation targets".into());
        }
        names.extend(TOOLS.map(String::from));
        names.sort_unstable();
        names.dedup();
        Ok(names)
    }

    pub(super) fn manifest(modules: &BTreeMap<String, String>, data: &[u8]) -> Result<String> {
        let rows: Vec<serde_json::Value> = serde_json::from_slice(data)?;
        let paths: BTreeSet<&str> = modules.values().map(String::as_str).collect();
        let mut required: BTreeSet<&str> = modules.keys().map(String::as_str).collect();
        required.insert("LeanInformationAudit.TemplateEnrollment");
        for row in &rows {
            let path = row["modulePath"]
                .as_str()
                .ok_or("missing utility modulePath")?;
            let claim = row["claimModule"].as_str();
            required =
                add_claim(&paths, required, path, claim).ok_or("missing utility claimModule")?;
        }
        let names: Vec<_> = required
            .into_iter()
            .map(|s| crate::build_work::quoted(s.as_ref()))
            .collect();
        Ok(format!("[{}]", names.join(", ")))
    }

    fn child(driver: &Command, root: &Path, guard: &File, program: &str) -> Command {
        let mut cmd = command(program);
        cmd.current_dir(root);
        for (key, value) in driver.get_envs() {
            if let Some(v) = value {
                cmd.env(key, v);
            } else {
                cmd.env_remove(key);
            }
        }
        inherit_guard(&mut cmd, guard);
        cmd
    }

    fn compile(
        root: &Path,
        logs: &Path,
        driver: &Command,
        guard: &File,
        producer: &Path,
        modules: &BTreeMap<String, String>,
    ) -> Result<u8> {
        let request = env::var_os("STRATALINT_LEAN_BUILD_TARGETS");
        let names = programs(
            request
                .as_deref()
                .map(|s| s.to_str().ok_or("invalid preparation targets"))
                .transpose()?,
        )?;
        if !reader(
            producer.is_absolute(),
            producer.is_absolute() && producer.is_file(),
        ) {
            return Err(
                format!("missing prebuilt Lean producer DLL: {}", producer.display()).into(),
            );
        }
        let output = child(driver, root, guard, "dotnet")
            .arg(producer)
            .arg("lean-utility-input")
            .stdin(Stdio::inherit())
            .stderr(Stdio::inherit())
            .output()?;
        if !advance(exit_status(output.status)) {
            return Ok(exit_status(output.status));
        }
        let path = logs.join("compile-modules.json");
        fs::write(&path, manifest(modules, &output.stdout)?)?;
        let stdout = logs.join("programs.stdout.log");
        let stderr = logs.join("programs.stderr.log");
        let out = File::create(&stdout)?;
        let err = File::create(&stderr)?;
        let (result, status) = build_pair(|modules| -> io::Result<_> {
            let mut cmd = child(driver, root, guard, "bash");
            cmd.arg(CACHE_LAUNCHER);
            if modules {
                cmd.arg("--build-report-modules").arg(&path);
            } else {
                cmd.arg("--build-report-programs").args(&names);
            }
            let status = cmd
                .stdout(out.try_clone()?)
                .stderr(err.try_clone()?)
                .status()?;
            Ok((exit_status(status), status))
        })?;
        let code = status
            .code()
            .unwrap_or_else(|| -status.signal().unwrap_or(1));
        fs::write(logs.join("programs.exit.log"), format!("{code}\n"))?;
        if !status.success() {
            let mut diagnostic = io::stderr().lock();
            for log in [stdout, stderr] {
                io::copy(&mut File::open(log)?, &mut diagnostic)?;
            }
        }
        Ok(result)
    }

    pub(crate) fn run(
        root: &Path,
        driver: &mut Command,
        guard: &File,
        producer: &Path,
    ) -> Result<u8> {
        let full = env::var_os("FULL_BUILD").as_deref() == Some(OsStr::new("1"));
        let plan = env::var_os("LEAN_CACHE_SPARSE_PLAN").unwrap_or_default();
        let normal = ordinary(full, plan.len())
            .ok_or("preparing the project cache requires FULL_BUILD=1")?;
        let logs = tempfile::Builder::new()
            .prefix("lean-programs.")
            .tempdir()?;
        let directory = logs.path().canonicalize()?;
        let work = root.join(
            env::var_os("STRATALINT_LEAN_BUILD_WORK_FILE")
                .unwrap_or_else(|| "build/lean-cache/build-work.json".into()),
        );
        match fs::remove_file(&work) {
            Err(e) if e.kind() != ErrorKind::NotFound => return Err(e.into()),
            _ => {}
        }
        let selection = crate::inventory::load(root)?;
        if normal {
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
        }
        driver.env("TRURETURING_PREPARE_LOGS", directory);
        Ok(run_driver(driver, "python3", guard))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn program_failure_prevents_the_module_command() {
        let call = |modules: bool| -> Result<(u8, bool), ()> {
            assert!(!modules);
            Ok((17, false))
        };
        assert_eq!(build_pair(call), Ok((17, false)));
        let error = |modules: bool| -> Result<(u8, bool), &str> {
            assert!(!modules);
            Err("launch")
        };
        assert_eq!(build_pair(error), Err("launch"));
        let run = |modules: bool| -> Result<(u8, bool), ()> {
            Ok((if modules { 18 } else { 0 }, modules))
        };
        assert_eq!(build_pair(run), Ok((18, true)));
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
