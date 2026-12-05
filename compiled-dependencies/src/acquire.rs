#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[derive(Clone, Copy)]
enum Freshness {
    Changed,
    Prebuilt,
    Modified,
    Built,
}

#[cfg_attr(verus_keep_ghost, verus_spec(outcome => ensures
    (outcome is Changed) == !same_revision,
    (outcome is Prebuilt) == (same_revision && no_build),
    (outcome is Modified) == (same_revision && !no_build && !sources_clean),
    (outcome is Built) == (same_revision && !no_build && sources_clean)))]
fn freshness(same_revision: bool, no_build: bool, sources_clean: bool) -> Freshness {
    if !same_revision {
        Freshness::Changed
    } else if no_build {
        Freshness::Prebuilt
    } else if !sources_clean {
        Freshness::Modified
    } else {
        Freshness::Built
    }
}

#[cfg(not(verus_keep_ghost))]
use crate::admission::can_run_reader;
#[cfg(not(verus_keep_ghost))]
use crate::request::Request;
#[cfg(not(verus_keep_ghost))]
use serde_json::{Value, json};
#[cfg(not(verus_keep_ghost))]
use std::collections::BTreeSet;
#[cfg(not(verus_keep_ghost))]
use std::error::Error;
#[cfg(not(verus_keep_ghost))]
use std::fs;
#[cfg(not(verus_keep_ghost))]
use std::io;
#[cfg(not(verus_keep_ghost))]
use std::os::fd::AsFd;
#[cfg(not(verus_keep_ghost))]
use std::path::Path;
#[cfg(not(verus_keep_ghost))]
use std::process::{Command, Stdio};

#[cfg(not(verus_keep_ghost))]
pub type Failure = Box<dyn Error>;

#[cfg(not(verus_keep_ghost))]
fn git(root: &Path, args: &[&str]) -> Result<Vec<u8>, Failure> {
    let out = Command::new("git").current_dir(root).args(args).output()?;
    if !out.status.success() {
        return Err(String::from_utf8_lossy(&out.stderr).into_owned().into());
    }
    Ok(out.stdout)
}

#[cfg(not(verus_keep_ghost))]
fn head(root: &Path) -> Result<String, Failure> {
    Ok(String::from_utf8(git(root, &["rev-parse", "HEAD"])?)?
        .trim()
        .to_owned())
}

#[cfg(not(verus_keep_ghost))]
fn cache_reader(root: &Path) -> Result<Command, Failure> {
    let mut command = Command::new("/bin/bash");
    command
        .arg(root.join("tools/scripts/worktree/lean-cache-run.sh"))
        .arg("lake");
    let profile = root.join("Meta/lean-build-workspace");
    if profile.join("mise.toml").is_file()
        && std::env::var_os("STRATALINT_LEAN_PRODUCER_DLL").is_none_or(|path| path.is_empty())
    {
        let installed = Command::new("mise")
            .current_dir(profile)
            .args(["where", "http:trureturing-compiled-judge-runtime"])
            .output()?;
        if !installed.status.success() {
            return Err(format!(
                "resolve the Lean build workspace ({}): {}",
                installed.status,
                String::from_utf8_lossy(&installed.stderr)
            )
            .into());
        }
        use std::ffi::OsStr;
        use std::os::unix::ffi::OsStrExt;
        let directory = Path::new(OsStr::from_bytes(
            installed
                .stdout
                .strip_suffix(b"\n")
                .unwrap_or(&installed.stdout),
        ));
        let assembly = directory.join("managed/StrataLint.Lean.dll");
        if !assembly.is_absolute() || !assembly.is_file() {
            return Err(format!(
                "missing Lean cache reader assembly at {}",
                assembly.display()
            )
            .into());
        }
        command.env("STRATALINT_LEAN_PRODUCER_DLL", assembly);
    }
    Ok(command)
}

#[cfg(not(verus_keep_ghost))]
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

#[cfg(not(verus_keep_ghost))]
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

#[cfg(not(verus_keep_ghost))]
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
        cache_reader(root)?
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
    let outcome = freshness(head(root)? == revision, no_build, changes.is_empty());
    let status = match outcome {
        Freshness::Changed => "revision_changed",
        Freshness::Prebuilt => "freshness_unverified",
        Freshness::Modified => "source_revision_modified",
        Freshness::Built => "built",
    };
    receipt["status"] = json!(status);
    receipt["complete"] = json!(matches!(outcome, Freshness::Built));
    Ok((raw, receipt))
}
