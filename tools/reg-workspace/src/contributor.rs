#![cfg(not(verus_keep_ghost))]

use crate::reg_manifest::Result;
use serde_json::json;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};

const RUNTIME: &str = "http:trureturing-compiled-judge-runtime";
const INVENTORY: &str = "http:trureturing-interface-inventory";

fn selected(profile: &Path, tool: &str, binary: Option<&str>) -> Result<PathBuf> {
    let invoke = |args: &[&str]| -> Result<Vec<u8>> {
        let mut command = Command::new("mise");
        command.arg("-C").arg(profile).args(args);
        if tool == INVENTORY {
            command.env("MISE_OVERRIDE_CONFIG_FILENAMES", "reg-interface.toml");
            command.env(
                "MISE_CEILING_PATHS",
                profile.parent().ok_or("invalid profile")?,
            );
        }
        let result = command.stderr(Stdio::inherit()).output()?;
        if !result.status.success() {
            return Err(format!("mise could not select {tool} in {}", profile.display()).into());
        }
        Ok(result.stdout)
    };
    invoke(&["install", tool])?;
    let bytes = match binary {
        Some(name) => invoke(&["which", name, "--tool", tool])?,
        None => invoke(&["where", tool])?,
    };
    let result = PathBuf::from(std::str::from_utf8(&bytes)?.trim_end());
    if !result.is_absolute() {
        return Err("mise returned a relative installation path".into());
    }
    Ok(result)
}

fn validate(target: &Path) -> Result<()> {
    let verifier = match std::env::var_os("TRURETURING_REG_MANIFEST").filter(|p| !p.is_empty()) {
        Some(path) => PathBuf::from(path),
        None => selected(
            &target.join(".config/mise/conf.d"),
            INVENTORY,
            Some("trureturing-reg-manifest"),
        )?,
    };
    let snapshot = json!({
        "root_manifest": fs::read_to_string(target.join("lake-manifest.json"))?,
        "reg_manifest": fs::read_to_string(target.join("Reg/lake-manifest.json"))?,
        "reg_lakefile": fs::read_to_string(target.join("Reg/lakefile.toml"))?,
    });
    let mut child = Command::new(verifier)
        .stdin(Stdio::piped())
        .stdout(Stdio::null())
        .spawn()?;
    let input = child.stdin.take().ok_or("could not open verifier input")?;
    let written = {
        let mut input = input;
        input.write_all(&serde_json::to_vec(&snapshot)?)
    };
    let status = child.wait()?;
    written?;
    if !status.success() {
        return Err("Reg manifest rejected contributor checkout".into());
    }
    Ok(())
}

pub(super) fn run(phase: &str, source: &Path, target: &Path) -> ExitCode {
    if phase != "check" && phase != "prepare" {
        return ExitCode::from(2);
    }
    if phase == "check"
        && (!fs::symlink_metadata(target.join("tools")).is_ok_and(|v| v.is_dir())
            || !target
                .join(".config/mise/conf.d/reg-interface.toml")
                .is_file())
    {
        return ExitCode::from(78);
    }
    let distribution = match selected(&source.join("Meta/local-gate"), RUNTIME, None) {
        Ok(path) => path,
        Err(error) => {
            eprintln!("Reg workspace: {error}");
            return ExitCode::FAILURE;
        }
    };
    let outcome = if phase == "check" {
        validate(target)
            .and_then(|_| {
                crate::materialized::restore(target, &distribution, "check-materialized-pins")
            })
            .and_then(|_| crate::materialized::restore(target, &distribution, "admit-materialized"))
    } else {
        crate::materialized::restore(target, &distribution, "restore-materialized")
            .and_then(|_| crate::cli::prepare_and_check(target))
            .and_then(|_| crate::materialized::restore(target, &distribution, "check-materialized"))
    };
    match outcome {
        Ok(()) => {
            println!("{{}}");
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("Reg workspace: {error}");
            if phase == "check" {
                ExitCode::from(78)
            } else {
                ExitCode::FAILURE
            }
        }
    }
}
