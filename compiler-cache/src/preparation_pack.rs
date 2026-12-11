//! Admit the source and optional prior layout before creating a PR preparation.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (
    current_work && packages && build && (!sharded || fixed_anchor)
)))]
pub fn material_ready(
    current_work: bool,
    packages: bool,
    build: bool,
    sharded: bool,
    fixed_anchor: bool,
) -> bool {
    current_work && packages && build && (!sharded || fixed_anchor)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures result == (!supplied || matching_target)))]
pub fn accepts_layout(supplied: bool, matching_target: bool) -> bool {
    !supplied || matching_target
}

// Python performs the archive and filesystem observations. Both compilation
// modes bind the same source file while the admission predicates stay verified.
#[cfg_attr(verus_keep_ghost, verifier::external)]
fn observer() -> &'static str {
    include_str!("preparation_pack.py")
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::{accepts_layout, material_ready, observer};
    use crate::{observer_io, pr_preparation, publication_policy};
    use serde_json::{Value, json};
    use std::error::Error;
    use std::ffi::{OsStr, OsString};
    use std::io::{BufReader, Write};
    use std::path::Path;
    use std::process::{Command, Stdio};
    use std::{env, fs::OpenOptions};

    type Outcome<T> = Result<T, Box<dyn Error>>;

    fn observed(stream: &mut impl std::io::BufRead) -> Outcome<Value> {
        let value = observer_io::receive(stream)?;
        match value["error"].as_str() {
            Some(error) => Err(error.to_owned().into()),
            None => Ok(value),
        }
    }

    pub fn run(args: &[OsString]) -> Outcome<()> {
        let usage =
            "expected pack-preparation ROOT DIRECTORY [--anchor SHA [--previous-index FILE]]";
        let [root, directory, options @ ..] = args else {
            return Err(usage.into());
        };
        let (anchor, previous) = match options {
            [] => (None, None),
            [flag, anchor] if flag == "--anchor" => (Some(anchor), None),
            [flag, anchor, option, file] if flag == "--anchor" && option == "--previous-index" => {
                (Some(anchor), Some(file))
            }
            _ => return Err(usage.into()),
        };
        let root = Path::new(root).canonicalize()?;
        let context = pr_preparation::runtime::context(&root, OsStr::new("pack"))?;
        let fixed = anchor
            .and_then(|id| id.to_str())
            .is_some_and(|id| publication_policy::commit_id(id.as_bytes()));
        let mut command = Command::new("python3");
        command
            .args(["-I", "-B", "-c", observer()])
            .arg(env::current_exe()?)
            .arg(&root)
            .arg(directory);
        if let Some(id) = anchor {
            command.arg(id);
        }
        if let Some(file) = previous {
            command.arg(file);
        }
        let mut child = command
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let mut input = child.stdin.take().unwrap();
        let mut output = BufReader::new(child.stdout.take().unwrap());
        let exchange = (|| -> Outcome<Value> {
            let facts = observed(&mut output)?;
            let work = facts["current_work"] == true;
            let packages = facts["packages"] == true;
            let build = facts["build"] == true;
            if !material_ready(work, packages, build, anchor.is_some(), fixed) {
                return Err(if !work {
                    "preparation has no current build-work fact"
                } else if !packages || !build {
                    "preparation native directories are unavailable"
                } else {
                    "sharded preparation requires a fixed dev history anchor"
                }
                .into());
            }
            observer_io::send(&mut input, &json!({"context":context}))?;
            let layout = observed(&mut output)?;
            if !accepts_layout(
                previous.is_some(),
                layout["owner_ref"] == context["source"]["target_ref"],
            ) {
                return Err("preparation base index belongs to a different target".into());
            }
            observer_io::send(&mut input, &json!({"pack":true}))?;
            let done = observed(&mut output)?;
            done.get("material")
                .filter(|v| v.is_object())
                .cloned()
                .ok_or("missing material receipt".into())
        })();
        drop(input);
        drop(output);
        let status = child.wait()?;
        let material = exchange?;
        if !status.success() {
            return Err("preparation archive writer failed".into());
        }
        let source = &context["source"];
        let namespace = if anchor.is_some() {
            "lean-pr-preparation-shards-v1"
        } else {
            "lean-pr-preparation"
        };
        let name = format!(
            "{namespace}-{}-{}",
            source["pr"].as_str().unwrap(),
            source["head"].as_str().unwrap()
        );
        let lines = format!(
            "artifact_name={name}\nartifact_path={}\n",
            Path::new(directory).display()
        );
        if let Some(file) = env::var_os("GITHUB_OUTPUT").filter(|v| !v.is_empty()) {
            OpenOptions::new()
                .create(true)
                .append(true)
                .open(file)?
                .write_all(lines.as_bytes())?;
        }
        let mut receipt = material;
        receipt["source"] = source.clone();
        receipt["runtime"] = context["runtime"].clone();
        receipt["status"] = json!("packed");
        print!("{lines}");
        println!("LEAN_PR_CACHE {receipt}");
        Ok(())
    }
}
