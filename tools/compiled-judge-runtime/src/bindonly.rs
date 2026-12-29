#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
pub enum Outcome {
    Closed,
    Timeout,
    MissingMathlib,
    InvalidStatement,
    Open,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == Outcome::Closed) <==> (code == 0),
    (result == Outcome::Timeout) <==> (code == 124),
    (result == Outcome::MissingMathlib) <==> (code != 0 && code != 124 && missing),
    (result == Outcome::InvalidStatement) <==> (code != 0 && code != 124 && !missing && invalid),
    (result == Outcome::Open) <==> (code != 0 && code != 124 && !missing && !invalid),
))]
pub fn classify(code: i32, missing: bool, invalid: bool) -> Outcome {
    match code {
        0 => Outcome::Closed,
        124 => Outcome::Timeout,
        _ if missing => Outcome::MissingMathlib,
        _ if invalid => Outcome::InvalidStatement,
        _ => Outcome::Open,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(exit => ensures
    (exit == 3) <==> (*outcome == Outcome::Closed),
    (exit == 0) <==> (*outcome == Outcome::Open || *outcome == Outcome::Timeout),
    (exit == 2) <==> (*outcome == Outcome::MissingMathlib || *outcome == Outcome::InvalidStatement),
))]
fn probe_exit(outcome: &Outcome) -> u8 {
    match outcome {
        Outcome::Closed => 3,
        Outcome::Open | Outcome::Timeout => 0,
        Outcome::MissingMathlib | Outcome::InvalidStatement => 2,
    }
}

#[cfg(not(verus_keep_ghost))]
pub mod native {
    use super::{classify, probe_exit, Outcome};
    use crate::public_build;
    use crate::workspace::native::{directories, inherit_guard};
    use std::ffi::{OsStr, OsString};
    use std::fs::{self, File, OpenOptions};
    use std::io::{self, BufRead, BufReader, Write};
    use std::os::unix::fs::{MetadataExt, OpenOptionsExt};
    use std::path::Path;
    use std::time::Instant;

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    fn output_file(path: &Path) -> io::Result<File> {
        let file = OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
            .open(path)?;
        let info = file.metadata()?;
        if !info.is_file() || info.nlink() != 1 {
            return Err(io::Error::other(format!(
                "expected regular output {}",
                path.display()
            )));
        }
        Ok(file)
    }

    fn read_statement(lane: &Path, path: &Path) -> Result<Vec<u8>> {
        if !lane.is_dir() {
            return Err("lane-not-a-directory".into());
        }
        if !lane.join("lakefile.toml").is_file() {
            return Err("lane-has-no-lakefile".into());
        }
        if !path.is_file() {
            return Err("statement-file-missing".into());
        }
        let statement = fs::read(path)?;
        if statement.is_empty() {
            return Err("statement-file-empty".into());
        }
        if !statement.split(|&b| b == b'\n').any(|line| {
            line.trim_ascii_start()
                .strip_prefix(b"theorem")
                .and_then(|tail| tail.first())
                .is_some_and(u8::is_ascii_whitespace)
        }) {
            return Err("statement-file-has-no-theorem".into());
        }
        if statement.windows(2).any(|bytes| bytes == b":=") {
            return Err("statement-file-carries-a-proof".into());
        }
        Ok(statement)
    }

    fn diagnose(code: i32, path: &Path) -> Result<(Outcome, usize)> {
        let mut missing = false;
        let mut other = 0;
        for line in BufReader::new(File::open(path)?).split(b'\n') {
            let line = line?;
            let line = String::from_utf8_lossy(&line);
            missing |= line.contains("unknown module prefix") || line.contains("unknown package");
            if (line.contains("error(") || line.contains("error:"))
                && !line.contains("could not close the goal")
            {
                other += 1;
            }
        }
        Ok((classify(code, missing, other > 0), other))
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn count_diagnostics_from_the_combined_reader_log() {
            let dir = tempfile::tempdir().unwrap();
            let log = dir.path().join("probe.out");
            let search = "probe.lean:4:2: error: could not close the goal\n";
            fs::write(&log, search).unwrap();
            assert_eq!(diagnose(1, &log).unwrap(), (Outcome::Open, 0));
            let mixed = format!(
                "{search}probe.lean:3:3: error(lean.unknownIdentifier): unknown constant\n"
            );
            fs::write(&log, &mixed).unwrap();
            assert_eq!(diagnose(1, &log).unwrap(), (Outcome::InvalidStatement, 1));
            fs::write(
                &log,
                format!("{mixed}error: unknown module prefix 'Mathlib'\n"),
            )
            .unwrap();
            assert_eq!(diagnose(1, &log).unwrap(), (Outcome::MissingMathlib, 2));
        }
    }

    pub fn run(lane: &Path, args: &[OsString]) -> u8 {
        let mut reported_probe = None;
        let mut seconds = 0;
        let result = (|| -> Result<(u8, &'static str, String)> {
            let path = args.first().ok_or("statement-file-missing")?;
            let statement = read_statement(lane, Path::new(path))?;
            let flight = match args.get(1).filter(|f| !f.is_empty()) {
                None => format!("probe-{}", std::process::id()),
                Some(value) => value
                    .to_str()
                    .filter(|s| {
                        s.bytes()
                            .all(|b| b.is_ascii_alphanumeric() || b"._-".contains(&b))
                    })
                    .ok_or("flight-id-not-plain")?
                    .to_owned(),
            };
            let budget = args
                .get(2)
                .filter(|s| !s.is_empty())
                .map(OsString::as_os_str)
                .unwrap_or(OsStr::new("600"));
            if !budget.as_encoded_bytes().iter().all(u8::is_ascii_digit) {
                return Err("timeout-not-a-number".into());
            }
            if args.len() > 3 {
                return Err("too-many-arguments".into());
            }
            let root = lane.canonicalize()?;
            let dir = root.join(".lake/bindonly-probe");
            directories(&root, Path::new(".lake/bindonly-probe"), true)
                .map_err(|_| "cannot-create-probe-dir")?;
            let name = format!("BindOnlyProbe_{flight}.lean");
            let probe = dir.join(&name);
            let mut source = output_file(&probe)?;
            source.try_lock().map_err(|_| "flight-in-use")?;
            source.set_len(0)?;
            writeln!(source, "import Mathlib\n")?;
            source.write_all(&statement)?;
            writeln!(source, " := by\n  exact?")?;
            reported_probe = Some(lane.join(".lake/bindonly-probe").join(&name));
            let ensure_log = output_file(&dir.join(format!("{name}.ensure.log")))?;
            ensure_log.set_len(0)?;
            let path = dir.join(format!("{name}.out"));
            let output = output_file(&path)?;
            output.set_len(0)?;
            let mut make = public_build::build_command("make", &root, false);
            inherit_guard(&mut make, &source);
            let ensure = make
                .args(["lean", "LEAN_TARGETS=Mathlib"])
                .env("LC_ALL", "C")
                .stderr(ensure_log.try_clone()?)
                .stdout(ensure_log)
                .status();
            if !ensure.is_ok_and(|status| status.success()) {
                return Err("ensure-failed".into());
            }
            let started = Instant::now();
            let read = public_build::probe(&root, budget, &probe, &output, &source);
            seconds = started.elapsed().as_secs();
            let code = read.map_err(|err| {
                let _ = writeln!(&output, "{err}");
                "probe-runner-failed"
            })?;
            let (outcome, other) = diagnose(code, &path)?;
            let exit = probe_exit(&outcome);
            let (status, detail) = match outcome {
                Outcome::Closed => ("closed", String::new()),
                Outcome::Timeout => (
                    "open",
                    format!(" reason=timeout budget={}", budget.display()),
                ),
                Outcome::Open => ("open", format!(" exit={code}")),
                Outcome::MissingMathlib => ("error", " reason=mathlib-unavailable-in-lane".into()),
                Outcome::InvalidStatement => (
                    "error",
                    format!(" reason=statement-did-not-elaborate errors={other}"),
                ),
            };
            Ok((exit, status, detail))
        })();
        let (code, status, detail) =
            result.unwrap_or_else(|err| (2, "error", format!(" reason={err}")));
        let probe = reported_probe.as_deref().unwrap_or(Path::new("none"));
        println!(
            "BINDONLY_PROBE status={status} lane={} seconds={seconds} probe={}{detail}",
            lane.display(),
            probe.display()
        );
        code
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;
    #[test]
    fn preserves_the_probe_exit_and_diagnostic_precedence() {
        assert_eq!(classify(1, false, false), Outcome::Open);
        assert_eq!(classify(1, false, true), Outcome::InvalidStatement);
        assert_eq!(classify(1, true, true), Outcome::MissingMathlib);
        assert_eq!(classify(127, false, false), Outcome::Open);
        assert_eq!(classify(0, false, false), Outcome::Closed);
        assert_eq!(classify(124, false, false), Outcome::Timeout);
    }
}
