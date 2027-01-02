#![cfg(not(verus_keep_ghost))]
use super::{
    authorized,
    command::assignment,
    lane::{resume, writes},
};
use crate::report_cache::reuse::{local_hashes, Names, Result};
use serde_json::json;
use std::fs;

#[test]
fn only_the_protected_ordinary_worker_can_publish() {
    for allowed in [true, false] {
        for op in [
            "publish",
            "reuse",
            "finalize-lane",
            "backfill",
            "publish\0",
            "",
        ] {
            assert_eq!(
                authorized(allowed, op.as_bytes()),
                allowed && op == "publish"
            );
        }
    }
}

#[test]
fn every_assignment_is_checked_before_a_parent_can_hand_off() -> Result<()> {
    let source = json!({"layout":{"layout_kind":"compiler-owners","groups":{
        "one":{"members":{"A":"key","B":"key"}}}},
        "lanes":[{"modules":["A"],"owners":["group"]},{"modules":["B"],"owners":[]}],
        "parent":{"run":12,"attempt":2}});
    let parent = (12, 2);
    assert_eq!(assignment(&source, 1, parent)?, Names::from(["B".into()]));
    assert!(assignment(&source, 2, parent).is_err());
    assert!(assignment(&source, 0, (12, 1)).is_err());
    for other in [
        json!({"modules":["B"],"owners":["group"]}),
        json!({"modules":["A"],"owners":[]}),
        json!({"modules":["C"],"owners":[]}),
        json!({"modules":[],"owners":[]}),
        json!(null),
    ] {
        let mut copy = source.clone();
        copy["lanes"][1] = other;
        assert!(assignment(&copy, 0, parent).is_err());
    }
    Ok(())
}

#[test]
fn a_checkpoint_can_only_seed_matching_local_files_inside_this_lane() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    let dir = root.join(".lake/build/lean-inspector/modules");
    let checkpoint = root.join("local-report-reuse.json");
    fs::create_dir_all(&dir)?;
    let files = ["A.zip", "A.zip.hash", "A.zip.trace"];
    for file in files {
        fs::write(dir.join(file), file)?;
    }
    let expected = Names::from(["A".into()]);
    let targets = json!({"A":{"key":"a"}});
    let read = || resume(root, root, "tag", &targets, &expected);
    assert!(read()?.is_empty());
    let hashes = local_hashes(root, "A")?;
    for confirmed in [true, false] {
        let mut state = json!({"version":"tag","modules":{"A":{"key":"a","confirmed":confirmed,"files":hashes},"outside":null}});
        let write = |s: &serde_json::Value| fs::write(&checkpoint, s.to_string());
        write(&state)?;
        assert_eq!(read()?, expected);
        for file in files {
            fs::write(dir.join(file), "changed")?;
            assert!(read()?.is_empty());
            fs::write(dir.join(file), file)?;
            assert_eq!(read()?, expected);
        }
        state["modules"]["A"]["key"] = json!("other");
        write(&state)?;
        assert!(read()?.is_empty());
        state["modules"]["A"]["key"] = json!("a");
        state["version"] = json!("previous");
        write(&state)?;
        assert!(read()?.is_empty());
    }
    Ok(())
}

#[test]
fn a_missing_receipt_is_still_owed_and_an_unowned_write_stops_the_wave() -> Result<()> {
    let scope = json!({"unit_ids":{"one":"id","two":"other","missing":"no"}});
    let rows = vec![
        ("one".to_owned(), json!({"id":"id","members":["A","B"]})),
        (
            "two".to_owned(),
            json!({"id":"changed","members":["outside"]}),
        ),
    ];
    let mut owned = Names::from(["A".into()]);
    assert!(writes(&scope, &rows, &owned)?.is_none());
    owned.insert("B".into());
    let ready = writes(&scope, &rows, &owned)?.unwrap();
    assert_eq!(ready.len(), 1);
    assert_eq!(ready["one"], rows[0].1);
    assert_eq!(scope["unit_ids"].as_object().unwrap().len(), 3);
    Ok(())
}

#[test]
fn legacy_cancellation_never_removes_new_links_files_or_other_stages() -> Result<()> {
    use super::command::LegacyStage;
    use std::os::unix::fs::symlink;
    for mutation in ["none", "extra", "swap", "replace", "file"] {
        let root = tempfile::tempdir()?;
        let runtime = root.path().join("worker");
        let stage = root.path().join(".report-worker-own");
        let other = root.path().join(".report-worker-other");
        for dir in [&stage, &other] {
            fs::create_dir(dir)?;
            for link in ["git", "dotnet", "python3"] {
                symlink(&runtime, dir.join(link))?;
            }
        }
        let pinned = LegacyStage::open(stage.clone(), runtime)?;
        match mutation {
            "extra" => fs::write(stage.join("user-data"), "private")?,
            "swap" => {
                fs::rename(&stage, root.path().join("moved"))?;
                fs::rename(&other, &stage)?;
            }
            "replace" => {
                fs::remove_file(stage.join("git"))?;
                symlink("replacement", stage.join("git"))?;
            }
            "file" => {
                fs::remove_file(stage.join("git"))?;
                fs::write(stage.join("git"), "private")?;
            }
            _ => (),
        }
        assert_eq!(pinned.cleanup().is_ok(), mutation == "none");
        assert_eq!(stage.exists(), mutation != "none");
        if mutation != "none" {
            assert!(stage.join("dotnet").is_symlink());
        }
        if mutation != "swap" {
            assert_eq!(fs::read_dir(other)?.count(), 3);
        }
    }
    Ok(())
}
