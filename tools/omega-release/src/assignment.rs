//! Prepare external Mathlib inputs for the audit units assigned to this runner.
use super::{json, policy, run, Result};
use serde::Deserialize;
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
    process::Command,
};

#[derive(Deserialize)]
struct Plan {
    compiler_dag: Dag,
}
#[derive(Deserialize)]
struct Dag {
    units: BTreeMap<String, Unit>,
}
#[derive(Deserialize)]
struct Unit {
    kind: String,
}

fn has_audits(plan: &Path, assignment: &Path) -> Result<bool> {
    let plan: Plan = json(plan)?;
    let keys: Vec<String> = json(assignment)?;
    let mut seen = BTreeSet::new();
    let mut audit = false;
    for key in &keys {
        if !seen.insert(key) {
            return Err(format!("duplicate assigned unit {key}").into());
        }
        let unit = plan
            .compiler_dag
            .units
            .get(key)
            .ok_or_else(|| format!("unknown assigned unit {key}"))?;
        audit |= unit.kind == "audit";
    }
    Ok(audit)
}

fn prepare(
    packages: &Path,
    audit: bool,
    matched: bool,
    fetch: impl FnOnce() -> Result<()>,
) -> Result<()> {
    let library = packages.join("mathlib/.lake/build/lib/lean");
    let entry = library.join("Mathlib.olean");
    let present = || {
        library.join("Mathlib").is_dir()
            && entry
                .metadata()
                .is_ok_and(|file| file.is_file() && file.len() > 0)
    };
    if policy::prepare_external(audit, matched, present()) {
        fetch()?;
        if !present() {
            return Err(format!(
                "Mathlib cache did not materialize the module tree and {}",
                entry.display()
            )
            .into());
        }
        println!("OMEGAMATH_AUDIT_DEPENDENCIES restored");
    }
    Ok(())
}

pub(super) fn install(root: &Path, plan: &Path, assignment: &Path, matched: bool) -> Result<()> {
    let audit = has_audits(plan, assignment)?;
    let packages = super::verify(root, true)?;
    prepare(&packages, audit, matched, || {
        run(Command::new("lake")
            .current_dir(root)
            .args(["exe", "cache", "get"]))
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    #[test]
    fn worker_recovers_only_for_the_assigned_audits() {
        let tmp = tempfile::tempdir().unwrap();
        let root = tmp.path();
        let plan = root.join("plan.json");
        let assignment = root.join("assignment.json");
        fs::write(
            &plan,
            r#"{"compiler_dag":{"units":{"a":{"kind":"audit"},"b":{"kind":"compile"}}}}"#,
        )
        .unwrap();
        let packages = root.join("dependencies");
        let artifacts = packages.join("mathlib/.lake/build/lib/lean/Mathlib");
        fs::write(&assignment, r#"["b"]"#).unwrap();
        prepare(
            &packages,
            has_audits(&plan, &assignment).unwrap(),
            false,
            || panic!("unexpected restore"),
        )
        .unwrap();
        fs::write(&assignment, r#"["b","a"]"#).unwrap();
        let audit = has_audits(&plan, &assignment).unwrap();
        assert!(audit);
        let failed = prepare(&packages, audit, true, || Err("cache failed".into()));
        assert!(failed.unwrap_err().to_string().contains("cache failed"));
        let incomplete = prepare(&packages, audit, false, || Ok(()));
        assert!(incomplete
            .unwrap_err()
            .to_string()
            .contains("did not materialize"));
        fs::create_dir_all(&artifacts).unwrap();
        let module = artifacts.with_extension("olean");
        for empty_root_file in [false, true] {
            if empty_root_file {
                fs::write(&module, b"").unwrap();
            }
            let mut fetched = false;
            let partial = prepare(&packages, audit, true, || {
                fetched = true;
                Ok(())
            });
            assert!(fetched);
            assert!(partial.unwrap_err().to_string().contains("Mathlib.olean"));
        }
        prepare(&packages, audit, true, || {
            fs::write(&module, b"compiled module fixture")?;
            Ok(())
        })
        .unwrap();
        prepare(&packages, audit, true, || panic!("warm audit")).unwrap();
        let mut called = false;
        prepare(&packages, audit, false, || {
            called = true;
            Ok(())
        })
        .unwrap();
        assert!(called);
        for (invalid, diagnostic) in [
            (r#"["a","missing"]"#, "unknown"),
            (r#"["a","a"]"#, "duplicate"),
        ] {
            fs::write(&assignment, invalid).unwrap();
            let error = install(root, &plan, &assignment, false).unwrap_err();
            assert!(error.to_string().contains(diagnostic), "{error}");
        }
    }
}
