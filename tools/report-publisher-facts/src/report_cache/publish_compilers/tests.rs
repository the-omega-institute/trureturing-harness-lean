#![cfg(not(verus_keep_ghost))]
use super::Inputs;
use crate::report_cache::{
    base::Publications,
    publish_progress::Progress,
    reuse::{Names, Result},
};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    fs::{self, File},
    io::Write,
    os::unix::fs::symlink,
    path::Path,
    time::Instant,
};

struct Remote {
    payload: Vec<u8>,
    row: Value,
    reads: usize,
    corrupt: Option<usize>,
}

impl Remote {
    fn new(bytes: &[u8]) -> Result<Self> {
        let names = ["D5.A", "D5.B"];
        let writer = flate2::write::GzEncoder::new(Vec::new(), flate2::Compression::fast());
        let mut tar = tar::Builder::new(writer);
        let mut append = |path: &str, value: &[u8]| {
            let mut header = tar::Header::new_gnu();
            header.set_mode(0o644);
            header.set_size(value.len() as u64);
            tar.append_data(&mut header, path, value)
        };
        let mut manifest = json!({});
        for name in names {
            let stem = name.replace('.', "/");
            let mut paths = vec![format!("lib/lean/{stem}.trace")];
            for (dir, ext) in [("lib/lean", "olean"), ("lib/lean", "ilean"), ("ir", "c")] {
                paths.extend(["", ".hash"].map(|suffix| format!("{dir}/{stem}.{ext}{suffix}")));
            }
            manifest[name] = json!({"build":".","paths":paths});
        }
        append("shard-members.json", &serde_json::to_vec(&manifest)?)?;
        for name in names {
            for path in manifest[name]["paths"].as_array().unwrap() {
                let path = path.as_str().unwrap();
                append(
                    path,
                    if path.ends_with(".trace") {
                        br#"{"outputs":{"o":["x"],"i":"y","c":"z"}}"#
                    } else {
                        bytes
                    },
                )?;
            }
        }
        let payload = tar.into_inner()?.finish()?;
        let row = json!({"version":"v","asset":"group.tar.gz","key":"key","members":names,
            "sha256":format!("{:x}",Sha256::digest(&payload)),"bytes":payload.len(),"artifact_kind":"compiler"});
        Ok(Self {
            payload,
            row,
            reads: 0,
            corrupt: None,
        })
    }

    fn install(
        &mut self,
        root: &Path,
        installed: &mut BTreeMap<String, String>,
        wanted: &[&str],
    ) -> Result<()> {
        let mut modules = json!({});
        let mut targets = json!({});
        let mut available = json!({});
        let needed = wanted
            .iter()
            .map(|name| name.to_string())
            .collect::<Names>();
        for name in &needed {
            modules[name] = json!({"source":format!("{}.lean",name.replace('.',"/")),"build":".","package":"pkg"});
            targets[name] = json!({"key":"report","compiler_input":"compiler"});
            let mut summary = self.row.clone();
            summary.as_object_mut().unwrap().remove("members");
            summary["_index"] = json!(0);
            available[name] = summary;
        }
        let rows = [self.row.clone()];
        let result = Inputs {
            root,
            modules: &modules,
            targets: &targets,
            rows: &rows,
            progress: &Progress::new(1, needed.clone())?,
            snapshot: false,
            deadline: Instant::now(),
        }
        .install(&available, &needed, installed, self)?;
        assert_eq!(result, None);
        assert_eq!(fs::read_dir(root.join(".lake"))?.count(), 1);
        Ok(())
    }
}

impl Publications for Remote {
    fn index(&mut self, _: &str, _: bool) -> Result<Value> {
        panic!("unexpected index lookup")
    }
    fn shard(
        &mut self,
        combined: bool,
        version: &str,
        asset: &str,
        key: &str,
        sha: &str,
        size: u64,
        mut dest: &File,
    ) -> Result<()> {
        assert!(combined);
        assert_eq!((version, asset, key), ("v", "group.tar.gz", "key"));
        assert_eq!(self.row["sha256"], sha);
        assert_eq!(size, self.payload.len() as u64);
        self.reads += 1;
        let mut output = self.payload.clone();
        if self.corrupt == Some(self.reads) {
            output[0] ^= 1;
        }
        dest.write_all(&output)?;
        Ok(())
    }
}

#[test]
fn fresh_then_warm_then_changed_installs_only_the_selected_module() -> Result<()> {
    let root = tempfile::tempdir()?;
    let root = root.path();
    let ir = root.join(".lake/build/ir/D5");
    let mut installed = BTreeMap::new();
    let mut old = Remote::new(b"old")?;
    old.row.as_object_mut().unwrap().remove("artifact_kind");
    old.install(root, &mut installed, &["D5.A", "D5.B"])?;
    old.install(root, &mut installed, &["D5.A", "D5.B"])?;
    assert_eq!(old.reads, 1);
    assert_eq!(installed.len(), 2);
    for path in ["A.bc", "B.bc"] {
        fs::write(ir.join(path), "stale")?;
    }
    let mut new = Remote::new(b"new")?;
    new.install(root, &mut installed, &["D5.A"])?;
    assert_eq!(new.reads, 1);
    assert_eq!(installed["D5.A"], new.row["sha256"]);
    assert_eq!(installed["D5.B"], old.row["sha256"]);
    assert_eq!(fs::read(ir.join("A.c"))?, b"new");
    assert_eq!(fs::read(ir.join("B.c"))?, b"old");
    assert!(!ir.join("A.bc").exists());
    assert_eq!(fs::read(ir.join("B.bc"))?, b"stale");
    Ok(())
}

#[test]
fn conflicting_runner_files_are_rechecked_and_verified_siblings_survive_bad_retry() -> Result<()> {
    let root = tempfile::tempdir()?;
    let root = root.path();
    let ir = root.join(".lake/build/ir/D5");
    fs::create_dir_all(&ir)?;
    fs::write(ir.join("A.c"), "local")?;
    let mut installed = BTreeMap::new();
    let mut remote = Remote::new(b"new")?;
    remote.corrupt = Some(2);
    let wanted = ["D5.A", "D5.B"];
    let error = remote.install(root, &mut installed, &wanted).unwrap_err();
    assert_eq!(error.to_string(), "shard length or checksum mismatch");
    assert_eq!(remote.reads, 2);
    assert!(!installed.contains_key("D5.A"));
    assert_eq!(installed["D5.B"], remote.row["sha256"]);
    assert_eq!(fs::read(ir.join("A.c"))?, b"local");
    assert_eq!(fs::read(ir.join("B.c"))?, b"new");
    remote.install(root, &mut installed, &wanted)?;
    assert_eq!(remote.reads, 4);
    assert_eq!(installed["D5.A"], remote.row["sha256"]);
    assert_eq!(fs::read(ir.join("A.c"))?, b"new");
    Ok(())
}

#[test]
fn unsafe_replacement_rolls_back_that_member_only_then_resumes() -> Result<()> {
    let root = tempfile::tempdir()?;
    let root = root.path();
    let live = root.join(".lake/build");
    let wanted = ["D5.A", "D5.B"];
    let mut installed = BTreeMap::new();
    let mut old = Remote::new(b"old")?;
    old.install(root, &mut installed, &wanted)?;
    let unsafe_path = live.join("lib/lean/D5/B.olean");
    fs::remove_file(&unsafe_path)?;
    let side = root.join("sibling");
    fs::write(&side, "private")?;
    symlink(&side, &unsafe_path)?;
    let mut new = Remote::new(b"new")?;
    assert!(new.install(root, &mut installed, &wanted).is_err());
    assert_eq!(new.reads, 1);
    assert_eq!(installed["D5.A"], new.row["sha256"]);
    assert_eq!(installed["D5.B"], old.row["sha256"]);
    assert_eq!(fs::read(live.join("ir/D5/A.c"))?, b"new");
    assert_eq!(fs::read(live.join("ir/D5/B.c"))?, b"old");
    assert_eq!(fs::read(&side)?, b"private");
    assert!(unsafe_path.is_symlink());
    fs::remove_file(unsafe_path)?;
    new.install(root, &mut installed, &wanted)?;
    assert_eq!(new.reads, 2);
    assert_eq!(installed["D5.B"], new.row["sha256"]);
    assert_eq!(fs::read(live.join("ir/D5/B.c"))?, b"new");
    Ok(())
}

#[test]
fn summary_kind_and_index_mismatch_fail_before_reading() -> Result<()> {
    let root = tempfile::tempdir()?;
    let root = root.path();
    let mut remote = Remote::new(b"bytes")?;
    let needed = Names::from(["D5.A".to_owned()]);
    let mut installed = BTreeMap::new();
    let rows = [remote.row.clone()];
    let progress = Progress::new(1, needed.clone())?;
    let inputs = Inputs {
        root,
        modules: &json!({}),
        targets: &json!({"D5.A":{"key":"k"}}),
        rows: &rows,
        progress: &progress,
        snapshot: false,
        deadline: Instant::now(),
    };
    let mut available = json!({"D5.A":rows[0]});
    for (key, value) in [
        ("_index", json!(1)),
        ("_index", Value::Null),
        ("sha256", json!("other")),
        ("asset", json!("other")),
        ("bytes", json!(0)),
        ("artifact_kind", json!("report")),
        ("version", json!("other")),
        ("cache_id", json!("x")),
    ] {
        available["D5.A"] = rows[0].clone();
        available["D5.A"]["_index"] = json!(0);
        available["D5.A"][key] = value;
        assert!(inputs
            .install(&available, &needed, &mut installed, &mut remote)
            .is_err());
    }
    assert!(!root.join(".lake").exists());
    remote.row["artifact_kind"] = json!("report");
    let err = remote.install(root, &mut installed, &["D5.A"]).unwrap_err();
    assert_eq!(err.to_string(), "invalid report compiler prerequisite kind");
    assert!(!root.join(".lake").exists());
    remote.row["artifact_kind"] = json!("compiler");
    remote.row["members"] = json!(["D5.B"]);
    let err = remote.install(root, &mut installed, &["D5.A"]).unwrap_err();
    assert_eq!(
        err.to_string(),
        "shard content differs from publication index"
    );
    assert_eq!(fs::read_dir(root.join(".lake"))?.count(), 0);
    assert_eq!(remote.reads, 0);
    assert!(installed.is_empty());
    Ok(())
}

#[test]
fn clean_install_needs_the_same_set_of_targets_restores_and_files() {
    let names = Names::from(["A".to_owned(), "B".to_owned()]);
    let sibling = Names::from(["A".to_owned(), "C".to_owned()]);
    let good = BTreeMap::from([("A".to_owned(), ()), ("B".to_owned(), ())]);
    let other = BTreeMap::from([("A".to_owned(), ()), ("C".to_owned(), ())]);
    assert!(super::complete(&names, &names, &good));
    assert!(!super::complete(&names, &names, &other));
    assert!(!super::complete(&names, &sibling, &good));
    assert!(!super::complete(&names, &sibling, &other));
    assert!(!super::complete(&names, &Names::new(), &good));
}

#[test]
fn the_next_install_does_not_depend_on_an_unrelated_child_reaching_exec() -> Result<()> {
    let tmp = tempfile::tempdir()?;
    let root = tmp.path();
    for fail in [false, true] {
        let mut inherited = None;
        let result = super::native::locked(root, |guard| {
            inherited = Some(guard.try_clone()?);
            assert!(File::open(root)?.try_lock().is_err());
            if fail {
                return Err("failed install".into());
            }
            Ok(())
        });
        assert_eq!(result.is_err(), fail);
        super::native::locked(root, |_| Ok(()))?;
        drop(inherited);
    }
    Ok(())
}
