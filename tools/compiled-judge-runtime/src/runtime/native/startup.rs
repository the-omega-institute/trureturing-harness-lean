use super::{
    command, directories, exec_error, kind, require_file, run_driver, File, OpenOptions, Path,
    Result, CACHE_LAUNCHER, INTERFACE_PIN, REG_CONFIG,
};
use crate::startup_policy::{
    commit_id, consumer_response, preparation, sparse_support, Consumer, Preparation,
};
use std::env;
use std::ffi::{OsStr, OsString};
use std::fs;
use std::io::Write;
use std::os::unix::ffi::OsStrExt;
use std::process::Command;

const STARTUP: &str = "Meta/compiler-release-startup/mise.toml";
const SPARSE: &str = "Meta/sparse-compiler-handoff/mise.toml";
const LAYER: &str = "Meta/compiler-layer-build/mise.toml";
const PLAN: &str = ".lake/lean-release-sparse-plan.json";
const RUNTIME: &str = "trureturing-compiled-judge-runtime";
const PUBLICATION: &str = "trureturing-compiler-publication";

pub(super) enum Startup<'a> {
    Support(&'a OsStr),
    Register,
    Layer,
    Select(&'a [OsString]),
    Install(&'a [OsString]),
    Prepare(&'a [OsString]),
}

impl<'a> Startup<'a> {
    pub(super) fn parse(args: &'a [OsString]) -> Option<Self> {
        let (operation, rest) = args.split_first()?;
        let mode = rest.first().and_then(|arg| arg.to_str());
        let valid_mode = matches!(mode, Some("production" | "verification"));
        match (operation.to_str()?, rest) {
            ("support", [sha]) if commit_id(sha.as_bytes()) => Some(Self::Support(sha)),
            ("register", []) => Some(Self::Register),
            ("register-layer", []) => Some(Self::Layer),
            ("select", _)
                if valid_mode
                    && (rest.len() == 1
                        || (rest.len() == 2 && rest[1] == "--previous-commit-only")) =>
            {
                Some(Self::Select(rest))
            }
            ("install", [_, _, _, _]) if valid_mode => Some(Self::Install(rest)),
            ("prepare", [_]) if valid_mode => Some(Self::Prepare(rest)),
            _ => None,
        }
    }

    pub(super) fn validate_source(&self, root: &Path) -> Result<()> {
        for path in [
            STARTUP,
            INTERFACE_PIN,
            ".config/mise/conf.d/reg-workspace.toml",
            "Makefile",
            "lakefile.toml",
            "lake-manifest.json",
            "lean-toolchain",
            "Reg/lakefile.toml",
            "Reg/lake-manifest.json",
        ] {
            source_file(root, path)?;
        }
        if matches!(self, Self::Layer) {
            source_file(root, LAYER)?;
        }
        Ok(())
    }

    pub(super) fn run(
        self,
        root: &Path,
        package: &Path,
        config: &Path,
        interfaces: &[(&str, std::path::PathBuf)],
        guard: &File,
    ) -> Result<u8> {
        let sparse = optional_source(root, SPARSE)?;
        let mut environment = Command::new("/bin/bash");
        environment
            .current_dir(root)
            .env(REG_CONFIG, config)
            .env(
                "TRURETURING_RELEASE_COMPILER_PROFILE",
                root.join(STARTUP).parent().unwrap(),
            )
            .envs(interfaces.iter().cloned());
        let dll = package.join("managed/StrataLint.Lean.dll");
        require_file(&dll)?;
        environment.env("STRATALINT_LEAN_PRODUCER_DLL", dll);
        match self {
            Self::Support(sha) => {
                let consumer = if sparse {
                    observe_consumer(root, sha)?
                } else {
                    Consumer::MissingPin
                };
                let supported = sparse_support(sparse, consumer)
                    .ok_or("could not read the consumer's sparse compiler pin")?;
                let outputs = if supported {
                    b"supported=true\nsparse=true\n".as_slice()
                } else {
                    b"supported=true\n"
                };
                let path = env::var_os("GITHUB_OUTPUT").ok_or("GITHUB_OUTPUT is required")?;
                emit_environment(&environment)?;
                append(&path, outputs)?;
                return Ok(0);
            }
            Self::Register => {
                emit_environment(&environment)?;
                return Ok(0);
            }
            Self::Layer => {
                let runtime = tool(
                    root,
                    LAYER,
                    "http:trureturing-compiled-judge-runtime",
                    RUNTIME,
                )?;
                environment.env("LEAN_COMPILE_LAYER_RUNTIME", runtime);
                emit_environment(&environment)?;
                return Ok(0);
            }
            Self::Select(args) => {
                environment = publication(root, sparse, "select-release-base", args, environment)?;
            }
            Self::Install(args) => {
                environment = publication(root, sparse, "install-sparse-base", args, environment)?;
            }
            Self::Prepare(args) => {
                let has_plan = env::var_os("LEAN_CACHE_SPARSE_PLAN").is_some_and(|v| !v.is_empty())
                    || kind(&root.join(PLAN))?.is_some();
                environment
                    .env("FULL_BUILD", "1")
                    .env("STRATALINT_ACCEPT_COLD_BUILD", "1")
                    .env("PYTHONUNBUFFERED", "1");
                match preparation(sparse, has_plan) {
                    Preparation::Publication => {
                        environment =
                            publication(root, sparse, "prepare-sparse-base", args, environment)?;
                    }
                    Preparation::Full => {
                        let launcher = package.join(CACHE_LAUNCHER);
                        require_file(&launcher)?;
                        environment.arg(launcher).arg("--build-release");
                    }
                    Preparation::Refuse => {
                        eprintln!(
                            "release-startup: a sparse plan requires its selected publication pin"
                        );
                        return Ok(2);
                    }
                }
            }
        }
        Ok(run_driver(&mut environment, "release-startup", guard))
    }
}

fn git(root: &Path) -> Command {
    let mut git = command("git");
    git.current_dir(root)
        .env("GIT_NO_LAZY_FETCH", "1")
        .env_remove("GIT_DIR")
        .env_remove("GIT_WORK_TREE")
        .env_remove("GIT_INDEX_FILE");
    git
}

fn source_file(root: &Path, path: &str) -> Result<Vec<u8>> {
    let relative = Path::new(path);
    directories(root, relative.parent().unwrap(), false)?;
    let file = root.join(relative);
    require_file(&file)?;
    let actual = fs::read(&file)?;
    let expected = super::checked_output(git(root).args(["show", &format!("HEAD:{path}")]), path)?;
    if actual != expected {
        return Err(format!("{path} differs from the selected checkout").into());
    }
    Ok(actual)
}

fn optional_source(root: &Path, path: &str) -> Result<bool> {
    let parent = Path::new(path).parent().unwrap();
    if !directories(root, parent, false)? || kind(&root.join(path))?.is_none() {
        let output = super::checked_output(git(root).args(["ls-tree", "HEAD", "--", path]), path)?;
        if output.is_empty() {
            return Ok(false);
        }
    }
    source_file(root, path)?;
    Ok(true)
}

fn observe_consumer(root: &Path, sha: &OsStr) -> Result<Consumer> {
    let selected = super::checked_output(
        git(root).args(["rev-parse", "--verify", "HEAD"]),
        "selected source",
    )?;
    if selected.strip_suffix(b"\n") == Some(sha.as_bytes()) {
        return Ok(Consumer::SameCheckout);
    }
    let repo = env::var("GITHUB_REPOSITORY")?;
    let endpoint = format!(
        "repos/{repo}/contents/{SPARSE}?ref={}",
        sha.to_str().unwrap()
    );
    let response = command("gh")
        .current_dir(root)
        .args([
            "api",
            "--include",
            "-H",
            "Accept: application/vnd.github.raw+json",
            &endpoint,
        ])
        .output();
    let response = match response {
        Ok(response) => response,
        Err(error) => {
            exec_error("gh", error);
            return Ok(Consumer::Unavailable);
        }
    };
    let mut lines = response.stdout.split_inclusive(|byte| *byte == b'\n');
    let line = lines.next().unwrap_or_default();
    let mut words = line.split(u8::is_ascii_whitespace);
    let status = match (words.next(), words.next()) {
        (Some(b"HTTP/1.1" | b"HTTP/2.0" | b"HTTP/2"), Some(b"404")) => 404,
        (Some(b"HTTP/1.1" | b"HTTP/2.0" | b"HTTP/2"), Some(b"200")) => 200,
        _ => 0,
    };
    let success = response.status.success();
    let matching = if success && status == 200 {
        let mut offset = line.len();
        let mut body = None;
        for header in lines {
            offset += header.len();
            if header == b"\r\n" || header == b"\n" {
                body = Some(&response.stdout[offset..]);
                break;
            }
        }
        body.map(|body| source_file(root, SPARSE).map(|local| body == local))
            .transpose()?
    } else {
        None
    };
    let consumer = consumer_response(success, status, matching);
    if matches!(consumer, Consumer::Unavailable) {
        eprint!("{}", String::from_utf8_lossy(&response.stderr));
    }
    Ok(consumer)
}

fn tool(root: &Path, pin: &str, backend: &str, executable: &str) -> Result<std::path::PathBuf> {
    source_file(root, pin)?;
    let path = root.join(pin);
    let config = path.parent().unwrap();
    super::install_tool(config, "mise.toml", backend)?;
    super::which(config, "mise.toml", backend, executable)
}

fn publication(
    root: &Path,
    sparse: bool,
    operation: &str,
    args: &[OsString],
    environment: Command,
) -> Result<Command> {
    let pin = if sparse { SPARSE } else { STARTUP };
    let executable = tool(root, pin, "http:trureturing-compiler-cache", PUBLICATION)?;
    let mut publisher = command(executable);
    publisher
        .current_dir(root)
        .envs(
            environment
                .get_envs()
                .filter_map(|(key, value)| value.map(|value| (key, value))),
        )
        .arg(operation)
        .args(args);
    if !sparse {
        publisher
            .env_remove("LEAN_CACHE_RELEASE_SPARSE")
            .env_remove("LEAN_CACHE_RELEASE_SPARSE_ONLY");
    }
    Ok(publisher)
}

fn append(path: &OsStr, bytes: &[u8]) -> Result<()> {
    OpenOptions::new()
        .create(true)
        .append(true)
        .open(path)?
        .write_all(bytes)?;
    Ok(())
}

fn emit_environment(command: &Command) -> Result<()> {
    if let Some(path) = env::var_os("GITHUB_ENV").filter(|path| !path.is_empty()) {
        let mut bytes = Vec::new();
        for (name, value) in command.get_envs() {
            if let Some(value) = value {
                if value.as_bytes().iter().any(|b| matches!(b, b'\r' | b'\n')) {
                    return Err("cannot write a multiline compiler path to GITHUB_ENV".into());
                }
                writeln!(
                    bytes,
                    "{}={}",
                    name.to_string_lossy(),
                    value.to_str().ok_or("non-UTF-8 compiler path")?
                )?;
            }
        }
        append(&path, &bytes)?;
    }
    Ok(())
}
