#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
mod policy;

#[cfg(not(verus_keep_ghost))]
mod setup {
    use crate::policy::{installation, Installation};
    use std::env;
    use std::ffi::{OsStr, OsString};
    use std::fs::{self, OpenOptions};
    use std::io::{self, Write};
    use std::os::unix::ffi::{OsStrExt, OsStringExt};
    use std::os::unix::fs::PermissionsExt;
    use std::os::unix::process::ExitStatusExt;
    use std::path::{Path, PathBuf};
    use std::process::Command;
    use std::thread;
    use std::time::Duration;

    pub struct Options {
        file: PathBuf,
        attempts: u64,
        github_path: Option<PathBuf>,
    }

    impl Options {
        pub fn parse() -> Option<Self> {
            let mut args = env::args_os().skip(1);
            let file = args.next().filter(|arg| !arg.is_empty())?.into();
            let mut options = Self {
                file,
                attempts: 3,
                github_path: None,
            };
            while let Some(flag) = args.next() {
                let value = args.next().filter(|arg| !arg.is_empty())?;
                match flag.to_str()? {
                    "--attempts" => {
                        let digits = value.to_str()?;
                        if digits.starts_with('0') || !digits.bytes().all(|b| b.is_ascii_digit()) {
                            return None;
                        }
                        options.attempts = digits.parse().ok()?;
                    }
                    "--github-path" => options.github_path = Some(value.into()),
                    _ => return None,
                }
            }
            Some(options)
        }
    }

    fn read_toolchain(file: &Path) -> io::Result<OsString> {
        let mut content = fs::read(file)?;
        content.retain(|b| !matches!(b, b'\r' | b'\n'));
        if content.is_empty() {
            return Err(io::Error::other("empty lean-toolchain file"));
        }
        Ok(OsString::from_vec(content))
    }

    fn elan_bin() -> io::Result<PathBuf> {
        if let Some(root) = env::var_os("ELAN_HOME").filter(|v| !v.is_empty()) {
            return Ok(PathBuf::from(root).join("bin"));
        }
        let user = env::var_os("HOME")
            .filter(|v| !v.is_empty())
            .ok_or_else(|| io::Error::other("missing Elan home"))?;
        Ok(PathBuf::from(user).join(".elan/bin"))
    }

    fn ensure(
        cached: bool,
        attempts: u64,
        delay: Duration,
        label: &str,
        command: &mut Command,
    ) -> io::Result<()> {
        let mut remaining = attempts;
        let mut installed = false;
        loop {
            match installation(cached, installed, remaining) {
                Installation::Ready => return Ok(()),
                Installation::Exhausted => {
                    return Err(io::Error::other(format!(
                        "{label} exhausted {attempts} attempts"
                    )))
                }
                Installation::Run => {
                    if remaining < attempts {
                        thread::sleep(delay);
                    }
                    remaining -= 1;
                    installed = match command.status() {
                        Ok(status) => status.success(),
                        Err(error) => {
                            eprintln!("{error}");
                            false
                        }
                    };
                    if !installed {
                        eprintln!("{label} attempt {} failed", attempts - remaining);
                    }
                }
            }
        }
    }

    fn installed(manager: &Path, name: &OsStr) -> bool {
        let Ok(list) = Command::new(manager).args(["toolchain", "list"]).output() else {
            return false;
        };
        list.status.success()
            && list.stdout.split(|&b| b == b'\n').any(|line| {
                line.split(|b| b.is_ascii_whitespace())
                    .find(|part| !part.is_empty())
                    == Some(name.as_bytes())
            })
    }

    fn status_code(command: &mut Command) -> io::Result<i32> {
        match command.status() {
            Ok(status) => Ok(status
                .code()
                .unwrap_or_else(|| 128 + status.signal().unwrap_or(1))),
            Err(error) => {
                let code = match error.kind() {
                    io::ErrorKind::NotFound => 127,
                    io::ErrorKind::PermissionDenied => 126,
                    _ => return Err(error),
                };
                eprintln!("{error}");
                Ok(code)
            }
        }
    }

    pub fn run(options: Options) -> io::Result<i32> {
        let bin = elan_bin()?;
        let manager = bin.join("elan");
        let early = options
            .github_path
            .as_ref()
            .map(|_| read_toolchain(&options.file))
            .transpose()?;
        let available = manager
            .metadata()
            .is_ok_and(|m| m.is_file() && m.permissions().mode() & 0o111 != 0);
        ensure(
            available,
            options.attempts,
            Duration::from_secs(5),
            "elan install",
            Command::new("elan-init").args([
                "-y",
                "--default-toolchain",
                "none",
                "--no-modify-path",
            ]),
        )?;
        if let Some(path) = options.github_path {
            let mut output = OpenOptions::new().create(true).append(true).open(path)?;
            let mut line = bin.as_os_str().as_bytes().to_vec();
            line.push(b'\n');
            output.write_all(&line)?;
        }
        let name = match early {
            Some(name) => name,
            None => read_toolchain(&options.file)?,
        };
        ensure(
            installed(&manager, &name),
            options.attempts,
            Duration::from_secs(15),
            "elan toolchain install",
            Command::new(&manager)
                .args(["toolchain", "install"])
                .arg(&name),
        )?;
        let selected = status_code(Command::new(&manager).arg("default").arg(&name))?;
        if selected != 0 {
            return Ok(selected);
        }
        status_code(Command::new(bin.join("lake")).arg("--version"))
    }
}

#[cfg(not(verus_keep_ghost))]
fn main() {
    let Some(options) = setup::Options::parse() else {
        eprintln!(
            "usage: trureturing-lean-toolchain TOOLCHAIN_FILE [--attempts N] [--github-path FILE]"
        );
        std::process::exit(64);
    };
    match setup::run(options) {
        Ok(code) => std::process::exit(code),
        Err(error) => {
            eprintln!("{error}");
            std::process::exit(1);
        }
    }
}

#[cfg(any(test, verus_keep_ghost))]
#[cfg_attr(verus_keep_ghost, verifier::external)]
fn command_cases() -> &'static str {
    include_str!("../../../tests/lean_toolchain.py")
}

#[cfg(test)]
mod admission_tests {
    use super::policy::{installation, Installation};
    #[test]
    fn installation_matches_command_cases() {
        let inputs = super::command_cases()
            .lines()
            .find_map(|line| line.strip_prefix("DECISIONS = \""))
            .unwrap()
            .strip_suffix('"')
            .unwrap();
        for case in inputs.split_whitespace() {
            let values = case.split(',').collect::<Vec<_>>();
            let [cached, installed, count, action] = values[..] else {
                panic!("invalid fixture {case}");
            };
            let expected = match action {
                "ready" => Installation::Ready,
                "run" => Installation::Run,
                "exhausted" => Installation::Exhausted,
                _ => panic!("unknown action {action}"),
            };
            assert_eq!(
                installation(cached == "1", installed == "1", count.parse().unwrap()),
                expected
            );
        }
    }
}
