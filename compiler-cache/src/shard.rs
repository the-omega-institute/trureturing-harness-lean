#[cfg(not(verus_keep_ghost))]
use crate::{Index, read};
#[cfg(not(verus_keep_ghost))]
use serde::Deserialize;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::collections::{BTreeMap, BTreeSet};
#[cfg(not(verus_keep_ghost))]
use std::error::Error;
#[cfg(not(verus_keep_ghost))]
use std::io::Write;
#[cfg(not(verus_keep_ghost))]
use std::path::Path;
#[cfg(not(verus_keep_ghost))]
use std::process::{Command, Stdio};

#[cfg(not(verus_keep_ghost))]
type Result<T> = std::result::Result<T, Box<dyn Error>>;

#[cfg(not(verus_keep_ghost))]
#[derive(Deserialize)]
struct Member {
    build: String,
    paths: Vec<String>,
    #[serde(default)]
    extra_builds: Vec<String>,
    #[serde(default)]
    plugin_input: bool,
    #[serde(default)]
    report: bool,
    compiler_assembly: Option<Value>,
}

#[cfg(not(verus_keep_ghost))]
fn chrono(program: &Path, args: &[&std::ffi::OsStr], request: Value) -> Result<Value> {
    let mut child = Command::new(program)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    let write = child
        .stdin
        .take()
        .ok_or("missing Chrono stdin")?
        .write_all(&serde_json::to_vec(&request)?);
    let output = child.wait_with_output()?;
    write?;
    if !output.status.success() {
        return Err(format!("Chrono cache exited with {}", output.status).into());
    }
    Ok(serde_json::from_slice(&output.stdout)?)
}

#[cfg(not(verus_keep_ghost))]
fn ordinary_paths(name: &str, row: &Member, stage: &Path) -> Result<()> {
    if name.split('.').any(|part| {
        part.is_empty() || !part.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
    }) || row.build != "."
        || !row.extra_builds.is_empty()
        || row.plugin_input
        || row.report
    {
        return Err("unsupported compiler module layout".into());
    }
    let relative = name.replace('.', "/");
    let trace = format!("lib/lean/{relative}.trace");
    let data: Value = read(&stage.join(&trace))?;
    let outputs = &data["outputs"];
    let oleans = outputs["o"]
        .as_array()
        .ok_or("missing Lake olean outputs")?;
    let module_format = outputs["m"] == true;
    let names = ["olean", "olean.server", "olean.private"];
    if oleans.len() != if module_format { 3 } else { 1 } {
        return Err("invalid Lake olean outputs".into());
    }
    let mut products: Vec<_> = names.iter().copied().zip(oleans).collect();
    products.extend([("ilean", &outputs["i"]), ("c", &outputs["c"])]);
    for (suffix, field) in [("ir.sig", "rs"), ("ir", "r"), ("bc", "b")] {
        if let Some(output) = outputs.get(field) {
            products.push((suffix, output));
        }
    }
    let mut expected = BTreeSet::from([trace]);
    for (suffix, description) in products {
        let dir = if matches!(suffix, "c" | "bc") {
            "ir"
        } else {
            "lib/lean"
        };
        let path = format!("{dir}/{relative}.{suffix}");
        let sidecar = format!("{path}.hash");
        let hash = description
            .as_str()
            .and_then(|s| s.strip_suffix(&format!(".{suffix}")))
            .filter(|s| {
                s.len() == 16
                    && s.bytes()
                        .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
            })
            .ok_or("invalid compiler output in Lake trace")?;
        if std::fs::read(stage.join(&sidecar))? != hash.as_bytes() || !stage.join(&path).is_file() {
            return Err("compiler product differs from its Lake trace".into());
        }
        expected.extend([path, sidecar]);
    }
    if row.paths.len() != expected.len() || row.paths.iter().any(|path| !expected.remove(path)) {
        return Err("archive owner paths differ from the Lake module outputs".into());
    }
    Ok(())
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn install(
    index: &Index,
    name: &str,
    archive: &Path,
    stage: &Path,
    destination: &Path,
    executable: &Path,
) -> Result<()> {
    let target = index
        .targets
        .get(name)
        .ok_or("module missing from compiler index")?;
    let shard = index
        .shards
        .get(&target.shard)
        .ok_or("shard missing from compiler index")?;
    if index.publication.kind != "compiler"
        || shard.artifact_kind != "compiler"
        || !crate::digest(&shard.sha256)
    {
        return Err("invalid compiler shard identity".into());
    }
    let unpacked = chrono(
        executable,
        &[
            "unpack-files".as_ref(),
            "--archive".as_ref(),
            archive.as_os_str(),
            "--output".as_ref(),
            stage.as_os_str(),
        ],
        json!({
            "bytes":shard.bytes, "sha256":shard.sha256, "manifest_path":"shard-members.json", "manifest_max_bytes":128*1024*1024
        }),
    )?;
    let members: BTreeMap<String, Member> = read(&stage.join("shard-members.json"))?;
    let indexed: BTreeSet<_> = shard.members.iter().collect();
    if indexed.len() != shard.members.len() || indexed != members.keys().collect() {
        return Err("physical shard members differ from compiler index".into());
    }
    if let Some(origins) = &shard.origins {
        let expected = json!({"group":shard.group.as_ref().ok_or("missing compiler assembly group")?,"origins":origins});
        if members
            .first_key_value()
            .and_then(|(_, member)| member.compiler_assembly.as_ref())
            != Some(&expected)
        {
            return Err("physical compiler assembly differs from index".into());
        }
    }
    let member = members.get(name).ok_or("module absent from shard")?;
    ordinary_paths(name, member, stage)?;
    let mut paths = BTreeSet::from(["shard-members.json"]);
    for row in members.values() {
        for name in &row.paths {
            let path = Path::new(name);
            if name.split('/').any(|part| matches!(part, "" | "." | ".."))
                || !paths.insert(name)
                || !stage.join(path).is_file()
            {
                return Err("duplicate, missing or unsafe compiler archive member".into());
            }
        }
    }
    if unpacked["members"].as_u64() != Some(paths.len() as u64) {
        return Err("archive contents differ from indexed compiler paths".into());
    }
    let result = chrono(
        executable,
        &[
            "install-groups".as_ref(),
            "--stage".as_ref(),
            stage.as_os_str(),
            "--host-root".as_ref(),
            destination.as_os_str(),
        ],
        json!({"groups":[{"id":name,"paths":member.paths}]}),
    )?;
    if result["restored"] != json!([name]) {
        return Err("local compiler products conflict with the publication".into());
    }
    Ok(())
}
#[cfg(any(test, verus_keep_ghost))]
#[cfg_attr(verus_keep_ghost, verifier::external)]
fn install_fixtures() -> &'static str {
    include_str!("../tests/install.py")
}

#[cfg(test)]
#[test]
fn binds_products_to_the_lake_trace_from_the_command_suite() {
    use std::fs;

    let outputs: Value = crate::fixture_json(install_fixtures(), "INSTALL_OUTPUTS = ");
    let stage = std::env::temp_dir().join(format!("lean-cache-shard-{}", std::process::id()));
    fs::create_dir(&stage).unwrap();
    let result = (|| {
        fs::create_dir_all(stage.join("lib/lean/D5")).unwrap();
        fs::create_dir_all(stage.join("ir/D5")).unwrap();
        let trace = "lib/lean/D5/Example.trace";
        fs::write(stage.join(trace), json!({"outputs": outputs}).to_string()).unwrap();
        let mut paths = vec![trace.to_owned()];
        for (suffix, output) in [
            ("olean", &outputs["o"][0]),
            ("ilean", &outputs["i"]),
            ("c", &outputs["c"]),
        ] {
            let directory = if suffix == "c" { "ir" } else { "lib/lean" };
            let product = format!("{directory}/D5/Example.{suffix}");
            let sidecar = format!("{product}.hash");
            let (hash, _) = output.as_str().unwrap().split_once('.').unwrap();
            fs::write(stage.join(&product), b"Lean product").unwrap();
            fs::write(stage.join(&sidecar), hash).unwrap();
            paths.extend([product, sidecar]);
        }
        let member: Member = serde_json::from_value(json!({"build": ".", "paths": paths})).unwrap();
        let admitted = ordinary_paths("D5.Example", &member, &stage);
        fs::write(stage.join("ir/D5/Example.c.hash"), b"0000000000000000").unwrap();
        (admitted, ordinary_paths("D5.Example", &member, &stage))
    })();
    fs::remove_dir_all(stage).unwrap();
    assert!(result.0.is_ok(), "{:?}", result.0);
    assert_eq!(
        result.1.unwrap_err().to_string(),
        "compiler product differs from its Lake trace"
    );
}
