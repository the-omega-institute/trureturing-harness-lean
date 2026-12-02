mod policy;

use policy::{after_attempt, Attempt};
use std::env;
use std::ffi::OsString;
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::os::unix::ffi::OsStrExt;
use std::os::unix::fs::PermissionsExt;
use std::os::unix::process::ExitStatusExt;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, ExitStatus};
use std::thread;
use std::time::Duration;

const USAGE: &str =
    "usage: trureturing-lean-toolchain TOOLCHAIN_FILE [--attempts N] [--github-path FILE]";
type Failure = (u8, String);
type Result<T> = std::result::Result<T, Failure>;

struct Options {
    toolchain_file: PathBuf,
    attempts: u64,
    github_path: Option<PathBuf>,
}

fn options(mut args: impl Iterator<Item = OsString>) -> Result<Options> {
    let usage = || (64, USAGE.to_owned());
    let file = args.next().filter(|s| !s.is_empty()).ok_or_else(usage)?;
    let mut parsed = Options {
        toolchain_file: PathBuf::from(file),
        attempts: 3,
        github_path: None,
    };
    while let Some(option) = args.next() {
        let value = args.next().filter(|s| !s.is_empty()).ok_or_else(usage)?;
        if option == "--attempts" {
            let text = value.to_str().ok_or_else(usage)?;
            if text.starts_with('0') || !text.bytes().all(|c| c.is_ascii_digit()) {
                return Err(usage());
            }
            parsed.attempts = text.parse().map_err(|_| usage())?;
        } else if option == "--github-path" {
            parsed.github_path = Some(PathBuf::from(value));
        } else {
            return Err(usage());
        }
    }
    Ok(parsed)
}

fn toolchain(path: &Path) -> Result<String> {
    let value = fs::read_to_string(path)
        .map_err(|e| (1, format!("read {}: {e}", path.display())))?
        .replace(['\r', '\n'], "");
    if value.is_empty() {
        return Err((1, format!("empty toolchain in {}", path.display())));
    }
    Ok(value)
}

fn command(command: &mut Command) -> Result<()> {
    let program = command.get_program().to_string_lossy().into_owned();
    let status: ExitStatus = command
        .status()
        .map_err(|e| (1, format!("{program}: {e}")))?;
    if status.success() {
        Ok(())
    } else {
        let code = status
            .code()
            .unwrap_or_else(|| 128 + status.signal().unwrap_or(0));
        Err((code as u8, format!("{program} exited with {status}")))
    }
}

fn install(mut child: Command, label: &str, attempts: u64, delay: Duration) -> Result<()> {
    let mut number = 1;
    loop {
        let result = command(&mut child);
        if let Err((_, detail)) = &result {
            eprintln!("{label} attempt {number} failed: {detail}");
        }
        match after_attempt(result.is_ok(), number, attempts) {
            Attempt::Installed => return Ok(()),
            Attempt::Exhausted => {
                return Err((1, format!("{label} failed after {number} attempt(s)")))
            }
            Attempt::Retry(next) => {
                thread::sleep(delay);
                number = next;
            }
        }
    }
}

fn append_path(file: &Path, dir: &Path) -> Result<()> {
    let mut entry = dir.as_os_str().as_bytes().to_vec();
    if entry.contains(&b'\n') || entry.contains(&b'\r') {
        return Err((1, "elan bin path contains a line break".into()));
    }
    entry.push(b'\n');
    OpenOptions::new()
        .create(true)
        .append(true)
        .open(file)
        .and_then(|mut f| f.write_all(&entry))
        .map_err(|e| (1, format!("append to {}: {e}", file.display())))
}

fn setup(opts: Options) -> Result<()> {
    let elan_dir = env::var_os("ELAN_HOME")
        .filter(|s| !s.is_empty())
        .map(PathBuf::from)
        .or_else(|| {
            env::var_os("HOME")
                .filter(|s| !s.is_empty())
                .map(|s| PathBuf::from(s).join(".elan"))
        })
        .ok_or_else(|| (1, "missing elan home directory".to_owned()))?;
    let bin = elan_dir.join("bin");
    let elan = bin.join("elan");
    let pin = if opts.github_path.is_some() {
        Some(toolchain(&opts.toolchain_file)?)
    } else {
        None
    };
    let existing =
        fs::metadata(&elan).is_ok_and(|m| m.is_file() && m.permissions().mode() & 0o111 != 0);
    if !existing {
        let mut init = Command::new("elan-init");
        init.env("ELAN_HOME", &elan_dir).args([
            "-y",
            "--default-toolchain",
            "none",
            "--no-modify-path",
        ]);
        install(init, "elan install", opts.attempts, Duration::from_secs(5))?;
    }
    if let Some(file) = opts.github_path {
        append_path(&file, &bin)?;
    }
    let pin = match pin {
        Some(value) => value,
        None => toolchain(&opts.toolchain_file)?,
    };
    let mut fetch = Command::new(&elan);
    fetch
        .env("ELAN_HOME", &elan_dir)
        .args(["toolchain", "install", "--", pin.as_str()]);
    install(
        fetch,
        "elan toolchain install",
        opts.attempts,
        Duration::from_secs(15),
    )?;
    command(
        Command::new(&elan)
            .env("ELAN_HOME", &elan_dir)
            .args(["default", "--"])
            .arg(pin),
    )?;
    command(
        Command::new(bin.join("lake"))
            .env("ELAN_HOME", &elan_dir)
            .arg("--version"),
    )
}

fn main() -> ExitCode {
    match options(env::args_os().skip(1)).and_then(setup) {
        Ok(()) => ExitCode::SUCCESS,
        Err((code, detail)) => {
            eprintln!("{detail}");
            ExitCode::from(code)
        }
    }
}
