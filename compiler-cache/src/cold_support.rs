//! Admission for the historical aggregate-backed cold compiler entry.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

enum SparseRoute {
    Skip,
    SameCheckout,
    CompareAggregate,
}

#[cfg_attr(verus_keep_ghost, verus_spec(route => ensures
    (route == SparseRoute::Skip) <==> !has_preparer,
    (route == SparseRoute::SameCheckout) <==> (has_preparer && same_checkout),
    (route == SparseRoute::CompareAggregate) <==> (has_preparer && !same_checkout),
))]
fn sparse_route(has_preparer: bool, same_checkout: bool) -> SparseRoute {
    if !has_preparer {
        SparseRoute::Skip
    } else if same_checkout {
        SparseRoute::SameCheckout
    } else {
        SparseRoute::CompareAggregate
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(accepted => ensures
    accepted == (has_preparer && (same_checkout || (valid_consumer_pin && matching_pin))),
))]
fn sparse_supported(
    has_preparer: bool,
    same_checkout: bool,
    valid_consumer_pin: bool,
    matching_pin: bool,
) -> bool {
    match sparse_route(has_preparer, same_checkout) {
        SparseRoute::Skip => false,
        SparseRoute::SameCheckout => true,
        SparseRoute::CompareAggregate => valid_consumer_pin && matching_pin,
    }
}

#[cfg(not(verus_keep_ghost))]
pub mod runtime {
    use super::{SparseRoute, sparse_route, sparse_supported};
    use crate::publication_policy::{commit_id, equal_bytes, lowercase_hex};
    use std::env;
    use std::ffi::{OsStr, OsString};
    use std::fs::OpenOptions;
    use std::io::{self, Write};
    use std::os::unix::process::ExitStatusExt;
    use std::path::Path;
    use std::process::{Command, ExitCode, ExitStatus, Stdio};

    const ACTION: &str = ".github/actions/lean-compile-layer/action.yml";
    const DRIVER: &str = "tools/scripts/worktree/lean_compile_layers.py";
    const PREPARER: &str = ".github/actions/lean-cache-release-seed/prepare-compiler.sh";
    const PIN: &str = "Meta/tools-release.json";

    fn code(status: ExitStatus) -> u8 {
        status
            .code()
            .unwrap_or_else(|| 128 + status.signal().unwrap_or(0)) as u8
    }

    fn observe(command: &mut Command) -> io::Result<(u8, Vec<u8>)> {
        let output = command.stderr(Stdio::inherit()).output()?;
        let mut value = output.stdout;
        while value.last() == Some(&b'\n') {
            value.pop();
        }
        Ok((code(output.status), value))
    }

    fn emit(line: &[u8]) -> io::Result<()> {
        let path = env::var_os("GITHUB_OUTPUT")
            .filter(|path| !path.is_empty())
            .ok_or_else(|| io::Error::other("GITHUB_OUTPUT is required"))?;
        OpenOptions::new()
            .create(true)
            .append(true)
            .open(path)?
            .write_all(line)
    }

    fn support(consumer: &OsStr) -> io::Result<u8> {
        if !Path::new(ACTION).is_file() {
            return Ok(0);
        }

        // The selected source owns aggregate installation and its archive checks.
        let installed = Command::new("python3")
            .arg(".github/scripts/install-tools.py")
            .status()?;
        if !installed.success() {
            return Ok(code(installed));
        }
        if !Path::new(DRIVER).is_file() {
            return Ok(1);
        }
        emit(b"supported=true\n")?;

        let has_preparer = Path::new(PREPARER).is_file();
        if !has_preparer {
            return Ok(0);
        }
        if !commit_id(consumer.as_encoded_bytes()) {
            return Err(io::Error::other(
                "expected a full sparse consumer commit SHA",
            ));
        }
        let (exit, selected) = observe(Command::new("git").args(["rev-parse", "HEAD"]))?;
        if exit != 0 {
            return Ok(exit);
        }
        if !commit_id(&selected) {
            return Err(io::Error::other(
                "expected a full selected-source commit SHA",
            ));
        }
        let same_checkout = equal_bytes(&selected, consumer.as_encoded_bytes());
        let (valid_pin, matching_pin) = match sparse_route(has_preparer, same_checkout) {
            SparseRoute::CompareAggregate => {
                let repo = env::var("GITHUB_REPOSITORY").map_err(io::Error::other)?;
                let consumer = consumer.to_str().expect("validated ASCII SHA");
                let endpoint = format!("repos/{repo}/contents/{PIN}?ref={consumer}");
                let (exit, upstream) = observe(Command::new("gh").args([
                    "api",
                    "-H",
                    "Accept: application/vnd.github.raw+json",
                    &endpoint,
                    "--jq",
                    ".sha256",
                ]))?;
                if exit != 0 {
                    return Ok(exit);
                }
                let valid_pin = lowercase_hex(&upstream, 64);
                if !valid_pin {
                    return Ok(1);
                }
                let (exit, local) = observe(Command::new("jq").args(["-er", ".sha256", PIN]))?;
                // The historical RHS is a command substitution inside a comparison.
                (valid_pin, exit == 0 && equal_bytes(&local, &upstream))
            }
            _ => (false, false),
        };
        if sparse_supported(has_preparer, same_checkout, valid_pin, matching_pin) {
            emit(b"sparse=true\n")?;
        }
        Ok(0)
    }

    pub fn run(args: &[OsString]) -> ExitCode {
        let [flag, consumer] = args else {
            eprintln!("usage: cold-compiler-support --sparse-consumer SHA");
            return ExitCode::from(2);
        };
        if flag != "--sparse-consumer" {
            eprintln!("usage: cold-compiler-support --sparse-consumer SHA");
            return ExitCode::from(2);
        }
        match support(consumer) {
            Ok(code) => ExitCode::from(code),
            Err(error) => {
                eprintln!("cold-compiler-support: {error}");
                ExitCode::FAILURE
            }
        }
    }
}
