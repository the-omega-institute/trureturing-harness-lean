//! Select local Lake products and publish one Chrono cache archive per assigned batch.
use crate::{origin::Origin, policy, products, Result};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs, io,
    path::Path,
    process::{Command, Stdio},
};

const BUILD: &str = ".lake/build";

#[derive(Serialize)]
struct Member {
    build: &'static str,
    paths: BTreeSet<String>,
}

fn regular_file(path: &Path) -> io::Result<bool> {
    match fs::symlink_metadata(path) {
        Ok(meta) if meta.is_symlink() => Err(io::Error::other(format!(
            "linked Lake artifact: {}",
            path.display()
        ))),
        Ok(meta) => Ok(meta.is_file()),
        Err(err) if err.kind() == io::ErrorKind::NotFound => Ok(false),
        Err(err) => Err(err),
    }
}

fn safe_directory(path: &Path) -> io::Result<bool> {
    for parent in path
        .ancestors()
        .filter(|p| !p.as_os_str().is_empty())
        .collect::<Vec<_>>()
        .into_iter()
        .rev()
    {
        match fs::symlink_metadata(parent) {
            Ok(meta) if !meta.is_dir() => {
                return Err(io::Error::other(format!(
                    "invalid Lake directory: {}",
                    parent.display()
                )))
            }
            Ok(_) => (),
            Err(err) if err.kind() == io::ErrorKind::NotFound => return Ok(false),
            Err(err) => return Err(err),
        }
    }
    Ok(true)
}

fn nonempty(value: &Value) -> bool {
    value.as_str().is_some_and(|text| !text.is_empty())
}

fn member(build: &Path, name: &str) -> Result<Option<Member>> {
    let reg = name.split('.').next() == Some("Reg");
    let stem = name.replace('.', "/");
    let prefix = if reg { "reg/" } else { "" };
    let lib = format!("{prefix}lib/lean/{stem}");
    let ir = format!("{prefix}ir/{stem}");
    let mut paths = BTreeSet::new();
    for (stem, suffixes) in [
        (
            &lib,
            &[
                "trace",
                "olean",
                "ilean",
                "olean.server",
                "olean.private",
                "ir",
                "ir.sig",
            ][..],
        ),
        (&ir, &["c", "bc"][..]),
    ] {
        if !safe_directory(
            build
                .join(stem)
                .parent()
                .ok_or("missing compiler directory")?,
        )? {
            return Ok(None);
        }
        for suffix in suffixes {
            for sidecar in ["", ".hash"] {
                let path = format!("{stem}.{suffix}{sidecar}");
                if regular_file(&build.join(&path))? {
                    paths.insert(path);
                }
            }
        }
    }
    let library = |suffix: &str| paths.contains(&format!("{lib}.{suffix}"));
    let trace = format!("{lib}.trace");
    let core = paths.contains(&trace)
        && library("olean")
        && library("ilean")
        && paths.contains(&format!("{ir}.c"));
    if !core {
        return Ok(None);
    }
    let record: Value = serde_json::from_slice(&fs::read(build.join(trace))?)?;
    let outputs = record["outputs"]
        .as_object()
        .ok_or("missing Lake outputs")?;
    let split = outputs.get("m") == Some(&Value::Bool(true));
    let descriptions = outputs
        .get("o")
        .and_then(Value::as_array)
        .is_some_and(|entries| {
            entries.len() == if split { 3 } else { 1 } && entries.iter().all(nonempty)
        })
        && ["i", "c"]
            .iter()
            .all(|key| outputs.get(*key).is_some_and(nonempty));
    let facets = policy::traced_libraries(
        split,
        library("olean.server"),
        library("olean.private"),
        outputs.contains_key("r"),
        library("ir"),
        outputs.contains_key("rs"),
        library("ir.sig"),
    );
    let bitcode = paths.contains(&format!("{ir}.bc"));
    let sidecars = paths.iter().all(|path| {
        path.ends_with(".trace")
            || path.ends_with(".hash")
            || paths.contains(&format!("{path}.hash"))
    });
    if !policy::packable_seed(
        core,
        descriptions && facets && !outputs.contains_key("b"),
        sidecars,
        bitcode,
    ) {
        return Ok(None);
    }
    Ok(Some(Member {
        build: if reg { "reg" } else { "." },
        paths,
    }))
}

#[derive(Deserialize)]
struct Receipt {
    bytes: u64,
    sha256: String,
    group_sizes: BTreeMap<String, u64>,
}

// Python's json.dumps(sort_keys=True) spaces are part of the gzip header fingerprint.
// These identity strings originate from GitHub, SHA-256, ASCII batch names and host constants.
fn fingerprint(identity: &Value) -> Result<String> {
    let object = identity.as_object().ok_or("invalid artifact identity")?;
    let mut fields = Vec::new();
    for (key, value) in object {
        let encoded = match value.as_array() {
            Some(items) => format!(
                "[{}]",
                items
                    .iter()
                    .map(Value::to_string)
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            None => value.to_string(),
        };
        fields.push(format!("{}: {encoded}", serde_json::to_string(key)?));
    }
    Ok(format!(
        "{:x}",
        Sha256::digest(format!("{{{}}}", fields.join(", ")))
    ))
}

fn write_batch(directory: &Path, index: BTreeMap<String, Member>, identity: Value) -> Result<()> {
    let parent = directory.parent().ok_or("missing output parent")?;
    fs::create_dir_all(parent)?;
    let staging = tempfile::tempdir_in(parent)?;
    let archive = staging.path().join("compiler.tar.gz");
    let groups: Vec<_> = index
        .iter()
        .map(|(name, row)| json!({"id":name,"paths":row.paths}))
        .collect();
    let request = json!({"fingerprint":fingerprint(&identity)?, "manifest_path":"shard-members.json",
        "manifest":serde_json::to_string(&index)?, "groups":groups});
    let mut child = Command::new("chrono-cache")
        .args(["pack-files", "--host-root", BUILD, "--output"])
        .arg(&archive)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    let write = serde_json::to_writer(child.stdin.take().ok_or("missing cache input")?, &request);
    let output = child.wait_with_output()?;
    if !output.status.success() {
        return Err(format!("chrono-cache pack-files exited {}", output.status).into());
    }
    write?;
    let receipt: Receipt = serde_json::from_slice(&output.stdout)?;
    if !receipt.group_sizes.keys().eq(index.keys())
        || fs::metadata(&archive)?.len() != receipt.bytes
    {
        return Err("chrono-cache receipt differs from the selected archive".into());
    }
    let descriptor = json!({"artifact_kind":"compiler","members":index.keys().collect::<Vec<_>>(),
        "sha256":receipt.sha256,"bytes":receipt.bytes,"module_sizes":receipt.group_sizes});
    let manifest = format!("{}\n", json!({"identity":identity,"shard":descriptor}));
    fs::write(staging.path().join("manifest.json"), manifest.as_bytes())?;
    if let Err(err) = fs::rename(staging.path(), directory) {
        if !directory.symlink_metadata()?.is_dir() {
            return Err(err.into());
        }
        // The workflow owns this per-attempt, per-batch directory. Keep a previous
        // archive and manifest visible together until the replacement pair is ready.
        for entry in fs::read_dir(directory)? {
            let entry = entry?;
            if !entry.file_type()?.is_file()
                || !matches!(
                    entry.file_name().to_str(),
                    Some("compiler.tar.gz" | "manifest.json")
                )
            {
                return Err(format!(
                    "unexpected entry in Omega product directory: {}",
                    entry.path().display()
                )
                .into());
            }
        }
        rustix::fs::renameat_with(
            rustix::fs::CWD,
            staging.path(),
            rustix::fs::CWD,
            directory,
            rustix::fs::RenameFlags::EXCHANGE,
        )?;
    }
    println!(
        "CURRENT_OMEGA_PRODUCT packed={} bytes={}",
        index.len(),
        receipt.bytes
    );
    Ok(())
}

fn identity(origin: &Origin, attempt: u64, batch: &str) -> Value {
    let os = match env::consts::OS {
        "macos" => "darwin",
        name => name,
    };
    let machine = match env::consts::ARCH {
        "aarch64" => "arm64",
        "x86_64" => "x64",
        name => name,
    };
    json!({"repository":origin.repository,"sha":origin.sha,"run":origin.run,"attempt":origin.attempt,
        "plan":origin.plan,"plan_attempt":origin.attempt,"producer_attempt":attempt,"platform":[os,machine],"batch":batch})
}

pub(super) fn run(plan: &Path, directory: &Path) -> Result<()> {
    #[derive(Deserialize)]
    struct Assignment {
        keys: Vec<String>,
    }
    let (origin, attempt, plan, batches) = products::load::<Assignment>(plan)?;
    for (batch, row) in batches {
        let digits = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
        if !batch
            .split_once('-')
            .is_some_and(|(wave, index)| digits(wave) && digits(index))
        {
            return Err("invalid Omega batch identifier".into());
        }
        let mut selected = BTreeSet::new();
        for key in row.keys {
            let raw = plan
                .compiler_dag
                .units
                .get(&key)
                .ok_or_else(|| format!("unknown assigned unit {key}"))?;
            let unit: Value = serde_json::from_str(raw.get())?;
            if products::needs_product(&unit)? {
                selected.insert(unit["module"].as_str().ok_or("missing module")?.to_owned());
            }
        }
        let mut index = BTreeMap::new();
        for name in selected {
            match member(Path::new(BUILD), &name) {
                Ok(Some(row)) => {
                    index.insert(name, row);
                }
                Ok(None) => (),
                Err(error) => eprintln!("CURRENT_OMEGA_PRODUCT skipped {name}: {error}"),
            }
        }
        if !index.is_empty() {
            let dest = directory.join(format!("current-omega-product-{attempt}-{batch}"));
            write_batch(&dest, index, identity(&origin, attempt, &batch))?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn write(build: &Path, path: &str, content: &[u8]) {
        let path = build.join(path);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, content).unwrap();
    }

    fn setup(build: &Path, prefix: &str, name: &str, outputs: &Value) {
        let lib = format!("{prefix}lib/lean/{name}");
        write(
            build,
            &format!("{lib}.trace"),
            &serde_json::to_vec(&json!({"outputs":outputs})).unwrap(),
        );
        for path in [
            format!("{lib}.olean"),
            format!("{lib}.ilean"),
            format!("{prefix}ir/{name}.c"),
        ] {
            write(build, &path, b"product");
            write(build, &format!("{path}.hash"), b"sidecar");
        }
    }

    #[test]
    fn mixed_assignments_keep_complete_d5_and_reg_products() {
        let dir = tempfile::tempdir().unwrap();
        let build = dir.path().canonicalize().unwrap();
        let outputs = json!({"o":["x.olean"],"i":"x.ilean","c":"x.c"});
        setup(&build, "", "D5/A", &outputs);
        setup(&build, "reg/", "Reg/B", &outputs);
        let reg = member(&build, "Reg.B").unwrap().unwrap();
        assert_eq!(reg.build, "reg");
        assert_eq!(reg.paths.len(), 7);
        assert!(reg.paths.contains("reg/lib/lean/Reg/B.olean.hash"));
        for (path, bytes) in [
            ("ir/D5/A.bc", &b"bitcode"[..]),
            ("lib/lean/D5/A.ir", &b"extra"[..]),
        ] {
            write(&build, path, bytes);
            assert!(member(&build, "D5.A").unwrap().is_none());
            fs::remove_file(build.join(path)).unwrap();
        }
        fs::remove_file(build.join("lib/lean/D5/A.ilean.hash")).unwrap();
        assert!(member(&build, "D5.A").unwrap().is_none());
        assert_eq!(member(&build, "Reg.B").unwrap().unwrap().paths, reg.paths);
    }

    #[test]
    fn trace_requires_declared_facets_and_complete_descriptions() {
        let tmp = tempfile::tempdir().unwrap();
        let build = tmp.path().canonicalize().unwrap();
        let outputs = json!({"m":true,"o":["a","b","c"],"c":"d","i":"e","r":"f","rs":"g"});
        setup(&build, "", "D5/A", &outputs);
        for suffix in ["olean.server", "olean.private", "ir", "ir.sig"] {
            assert!(member(&build, "D5.A").unwrap().is_none());
            for side in ["", ".hash"] {
                write(&build, &format!("lib/lean/D5/A.{suffix}{side}"), b"facet");
            }
        }
        assert_eq!(member(&build, "D5.A").unwrap().unwrap().paths.len(), 15);
        for change in [json!({"o":[]}), json!({"c":""}), json!({"b":"x.bc"})] {
            let mut invalid = outputs.clone();
            for (k, v) in change.as_object().unwrap() {
                invalid[k] = v.clone();
            }
            setup(&build, "", "D5/A", &invalid);
            assert!(member(&build, "D5.A").unwrap().is_none());
        }
        write(&build, "lib/lean/D5/A.trace", b"{");
        assert!(member(&build, "D5.A").is_err());
    }

    #[test]
    fn linked_sidecar_excludes_only_its_module() {
        let tmp = tempfile::tempdir().unwrap();
        let build = tmp.path().canonicalize().unwrap();
        let outputs = json!({"o":["a"],"i":"b","c":"c"});
        setup(&build, "", "D5/A", &outputs);
        setup(&build, "", "D5/B", &outputs);
        let sidecar = build.join("lib/lean/D5/A.ilean.hash");
        fs::remove_file(&sidecar).unwrap();
        std::os::unix::fs::symlink("B.ilean.hash", sidecar).unwrap();
        assert!(member(&build, "D5.A").is_err());
        assert!(member(&build, "D5.B").unwrap().is_some());
    }
}
