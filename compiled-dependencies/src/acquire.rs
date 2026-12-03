use crate::admission::can_run_reader;
use crate::request::Request;
use serde_json::{Value, json};
use std::collections::BTreeSet;
use std::error::Error;
use std::fs;
use std::io;
use std::os::fd::AsFd;
use std::path::Path;
use std::process::{Command, Stdio};

pub type Failure = Box<dyn Error>;

fn git(root: &Path, args: &[&str]) -> Result<Vec<u8>, Failure> {
    let out = Command::new("git").current_dir(root).args(args).output()?;
    if !out.status.success() {
        return Err(String::from_utf8_lossy(&out.stderr).into_owned().into());
    }
    Ok(out.stdout)
}

fn head(root: &Path) -> Result<String, Failure> {
    Ok(String::from_utf8(git(root, &["rev-parse", "HEAD"])?)?
        .trim()
        .to_owned())
}

fn execute(root: &Path, command: &mut Command) -> Result<i32, Failure> {
    let outcome = command
        .current_dir(root)
        .stdout(Stdio::from(io::stderr().as_fd().try_clone_to_owned()?))
        .status()?;
    use std::os::unix::process::ExitStatusExt;
    Ok(outcome
        .code()
        .unwrap_or_else(|| -outcome.signal().unwrap_or(1)))
}

fn source_changes(root: &Path) -> Result<BTreeSet<String>, Failure> {
    let mut paths = git(root, &["diff", "HEAD", "--name-only", "-z"])?;
    paths.extend(git(
        root,
        &["ls-files", "--others", "--exclude-standard", "-z"],
    )?);
    let mut changes = BTreeSet::new();
    for name in paths.split(|b| *b == 0).filter(|n| !n.is_empty()) {
        let path = String::from_utf8_lossy(name);
        let file = path.rsplit('/').next().unwrap_or_default();
        if file.ends_with(".lean")
            || matches!(
                file,
                "lakefile.toml" | "lakefile.lean" | "lake-manifest.json" | "lean-toolchain"
            )
        {
            changes.insert(path.into_owned());
        }
    }
    Ok(changes)
}

pub fn acquire(root: &Path, query: &Request, no_build: bool) -> Result<(Value, Value), Failure> {
    let revision = head(root)?;
    let empty = json!({"modules":[]});
    let mut receipt = json!({"head":revision, "status":"missing_artifacts","complete":false});
    if revision != query.revision {
        receipt["status"] = json!("revision_mismatch");
        return Ok((empty, receipt));
    }
    if !no_build {
        let targets = format!(
            "LEAN_TARGETS=leanInspector/dependencyReadout {}",
            query.domain.modules.join(" ")
        );
        let code = execute(
            root,
            Command::new("make").args(["--no-print-directory", "lean", &targets]),
        )?;
        receipt["build_exit"] = json!(code);
        if code != 0 {
            receipt["status"] = json!("build_failed");
            return Ok((empty, receipt));
        }
    }
    let program = root.join(".lake/build/lean-inspector/producer/bin/dependencyReadout");
    let restored = root
        .join(".lake/.stratalint-lean-cache-stamp.json")
        .is_file();
    if !can_run_reader(!no_build, program.is_file(), restored) {
        return Ok((empty, receipt));
    }
    let tmp = tempfile::Builder::new()
        .prefix("compiled-dependencies-")
        .tempdir_in(root.join(".lake"))?;
    let input = tmp.path().join("request.json");
    let output = tmp.path().join("raw.json");
    fs::write(
        &input,
        serde_json::to_vec(&json!({"modules":query.domain.modules}))?,
    )?;
    let mut command = if no_build {
        Command::new("lake")
    } else {
        let mut cmd = Command::new("/bin/bash");
        cmd.arg(root.join("tools/scripts/worktree/lean-cache-run.sh"))
            .arg("lake");
        cmd
    };
    command
        .args(["-d", "tools/lean-inspector-reg", "env"])
        .arg(program)
        .arg(input)
        .arg(&output);
    let code = execute(root, &mut command)?;
    receipt["reader_exit"] = json!(code);
    if code != 0 || !output.is_file() {
        receipt["status"] = json!("reader_failed");
        return Ok((empty, receipt));
    }
    let raw = serde_json::from_reader(fs::File::open(output)?)?;
    let changes = source_changes(root)?;
    receipt["modified_source_inputs"] = json!(changes);
    let status = if head(root)? != revision {
        "revision_changed"
    } else if no_build {
        "freshness_unverified"
    } else if !changes.is_empty() {
        "source_revision_modified"
    } else {
        "built"
    };
    receipt["status"] = json!(status);
    receipt["complete"] = json!(status == "built");
    Ok((raw, receipt))
}
