#[path = "../route_policy.rs"]
mod route_policy;

use route_policy::Route;
use serde_json::{Value, json};
use std::ffi::{OsStr, OsString};
use std::io;
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};

#[derive(Default)]
struct Request {
    root: PathBuf,
    mode: OsString,
    tag: String,
    targets: Vec<OsString>,
    source_ref: OsString,
    source_commit: OsString,
    indexed: bool,
}

impl Request {
    fn parse(args: &[OsString]) -> Option<Self> {
        let mut request = Self {
            root: ".".into(),
            mode: "production".into(),
            ..Self::default()
        };
        let mut args = args.iter();
        while let Some(arg) = args.next() {
            match arg.to_str()? {
                "--repository" => request.root = args.next()?.into(),
                "--mode" => request.mode = args.next()?.clone(),
                "--tag" => request.tag = args.next()?.to_str()?.to_owned(),
                "--target" => request.targets.push(args.next()?.clone()),
                "--source-ref" => request.source_ref = args.next()?.clone(),
                "--source-commit" => request.source_commit = args.next()?.clone(),
                "--indexed" => request.indexed = true,
                "--refresh-stale" => (),
                _ => return None,
            }
        }
        Some(request)
    }

    fn source(&self) -> Option<&str> {
        let prefix = "lean-modules-";
        if route_policy::addressed_tag(self.tag.as_bytes(), prefix.as_bytes()) {
            self.tag.get(prefix.len()..)
        } else {
            None
        }
    }
}

fn git(root: &Path, args: &[&str]) -> io::Result<String> {
    let output = Command::new("git")
        .arg("-C")
        .arg(root)
        .arg("rev-parse")
        .args(args)
        .output()?;
    if !output.status.success() {
        return Err(io::Error::other(String::from_utf8_lossy(&output.stderr)));
    }
    Ok(String::from_utf8(output.stdout)
        .map_err(io::Error::other)?
        .trim_end()
        .to_owned())
}

fn route(request: Option<&Request>) -> io::Result<Route> {
    let Some(req) = request else {
        return Ok(Route::Compatibility);
    };
    let repo = std::env::var_os("STRATALINT_CACHE_REPO");
    let eligible = route_policy::eligible(
        true,
        req.mode == "production",
        req.indexed,
        req.source_ref.is_empty() && req.source_commit.is_empty(),
        req.source().is_some(),
        req.targets.len(),
        repo.as_deref()
            .is_none_or(|value| value == OsStr::new("the-omega-institute/trureturing")),
    );
    if !eligible {
        return Ok(Route::Compatibility);
    }
    let root = req.root.canonicalize()?;
    let at_root = Path::new(&git(&root, &["--show-toplevel"])?) == root;
    let common = git(&root, &["--path-format=absolute", "--git-common-dir"])?;
    let linked = git(&root, &["--absolute-git-dir"])? != common;
    let head = git(&root, &["--verify", "HEAD"])?;
    let ci = std::env::var_os("GITHUB_ACTIONS").as_deref() == Some(OsStr::new("true"));
    let seeded = std::env::var("STRATALINT_ACTIONS_CACHE_SEEDED")
        .is_ok_and(|v| v == "1" || v.eq_ignore_ascii_case("true"));
    Ok(route_policy::route(
        eligible,
        at_root,
        ci,
        linked,
        seeded,
        req.source() == Some(&head),
    ))
}

fn receipt(record: Value) {
    println!("LEAN_CACHE_FETCH {record}");
}

fn compatibility(component: &Path, args: &[OsString], legacy: bool) -> io::Result<ExitCode> {
    if Path::new("Meta/tools-release.json").is_file() && Path::new("Makefile").is_file() {
        let install = Command::new("make").arg("install-tools").status()?;
        if !install.success() {
            return Ok(ExitCode::from(install.code().unwrap_or(1) as u8));
        }
    }
    let mut reader = Command::new("/bin/bash");
    reader
        .arg("tools/scripts/worktree/lean-cache-publish.sh")
        .arg("fetch")
        .args(args);
    if legacy {
        reader.env_remove("TRURETURING_COMPILER_CACHE_COMPONENT");
    } else {
        reader.env("TRURETURING_COMPILER_CACHE_COMPONENT", component);
    }
    Err(reader.exec())
}

fn run() -> io::Result<ExitCode> {
    let executable = std::env::current_exe()?;
    let component = executable
        .parent()
        .ok_or_else(|| io::Error::other("missing installation directory"))?;
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    if std::env::var_os("LEAN_COMPILER_CACHE").as_deref() == Some(OsStr::new("bundle")) {
        return compatibility(component, &args, true);
    }
    let request = Request::parse(&args);
    match route(request.as_ref())? {
        Route::Compatibility => return compatibility(component, &args, false),
        Route::SkipCi => {
            receipt(json!({"status":"skipped", "reason":"CI does not consume Release seeds"}))
        }
        Route::RefuseLinked => {
            receipt(
                json!({"status":"refused", "reason":"linked worktree: release archive disabled"}),
            );
            return Ok(ExitCode::FAILURE);
        }
        Route::SkipSeeded => {
            receipt(json!({"status":"skipped", "reason":"Actions supplied an applicable seed"}))
        }
        Route::Addressed => {
            let request = request.expect("addressed requests have parsed arguments");
            let result = Command::new("python3")
                .arg(component.join("fetch.py"))
                .arg(request.root)
                .arg(&request.tag)
                .arg(&request.targets[0])
                .status()?;
            if result.code() == Some(75) {
                return compatibility(component, &args, false);
            }
            return Ok(ExitCode::from(result.code().unwrap_or(1) as u8));
        }
    }
    Ok(ExitCode::SUCCESS)
}

fn main() -> ExitCode {
    run().unwrap_or_else(|error| {
        receipt(json!({"status":"miss","reason":error.to_string()}));
        ExitCode::FAILURE
    })
}
