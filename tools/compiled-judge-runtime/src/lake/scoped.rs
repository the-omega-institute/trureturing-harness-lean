//! Guard the preparation utility and both writers one command at a time.
//! Directly own timeout's group so that a fast child cannot escape cleanup.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result.0 == (code == 124 || code == 137 || expired),
    (code == 0 && expired) ==> result.1 == 124,
    (code != 0 || !expired) ==> result.1 == code,
))]
fn finish(code: u8, expired: bool) -> (bool, u8) {
    (
        code == 124 || code == 137 || expired,
        if code == 0 && expired { 124 } else { code },
    )
}

#[cfg(not(verus_keep_ghost))]
use super::*;
#[cfg(not(verus_keep_ghost))]
use std::{
    io::{Read, Seek, Write},
    os::unix::process::CommandExt,
    time::Instant,
};

#[cfg(not(verus_keep_ghost))]
pub(crate) fn run(
    root: &Path,
    args: &[OsString],
    forward: fn(i32) -> io::Result<()>,
    check_plan: impl FnOnce() -> Result<bool>,
) -> Result<u8> {
    let admission = match admission::enter(root) {
        Ok(owner) => owner,
        Err(failure) => {
            io::stderr().write_all(&failure.render(root)?)?;
            return Ok(2);
        }
    };
    // Recheck the selected group and input table while the physical writer
    // is held, before retiring anything or materializing dependencies.
    if !check_plan()? {
        return Err("scoped command differs from the selected preparation plan".into());
    }
    let state = cache::State::inspect(admission.owned_lake()?);
    let mut receipt = receipt::Receipt::new("ready", root, Some(&admission.pins.identity));
    receipt.method = "lake-local";
    receipt.archive_status = "skipped";
    receipt.archive_skip_reason = Some("scoped build");
    writer::admitted(&admission, state, receipt, false, |bytes| {
        io::stdout().write_all(bytes)?;
        io::stdout().flush()?;
        execute(root, args, forward, true)
    })
}

#[cfg(not(verus_keep_ghost))]
pub(crate) fn full(
    root: &Path,
    args: &[OsString],
    forward: fn(i32) -> io::Result<()>,
    validate: impl Fn() -> Result<()>,
) -> Result<u8> {
    let donor = env::var_os("STRATALINT_LEAN_CACHE_DONOR_REPOSITORY").filter(|d| !d.is_empty());
    if let Some(path) = &donor {
        let text = path.to_str().ok_or("invalid donor repository")?;
        if !writer::valid_donor(
            !text.trim().is_empty(),
            matches!(text, "--path" | "--donor-repository" | "--"),
        ) {
            return Err("invalid donor repository".into());
        }
    }
    writer::full(root, donor.as_deref().map(Path::new), &validate, |bytes| {
        io::stdout().write_all(bytes)?;
        io::stdout().flush()?;
        // Provisioning may have taken time. Check the private module list
        // again immediately before the timed invocation.
        validate()?;
        execute(root, args, forward, false)
    })
}

#[cfg(not(verus_keep_ghost))]
fn save(stream: &mut File, seconds: f64) -> io::Result<()> {
    stream.rewind()?;
    stream.set_len(0)?;
    write!(stream, "{seconds}")?;
    stream.flush()
}

#[cfg(not(verus_keep_ghost))]
fn charge(path: &Path, run: impl FnOnce(f64) -> Result<u8>) -> Result<u8> {
    let mut stream = OpenOptions::new().read(true).write(true).open(path)?;
    stream.try_lock()?;
    let mut value = String::new();
    stream.read_to_string(&mut value)?;
    let invalid = "invalid remaining compute allowance";
    let seconds: f64 = value.trim().parse().map_err(|_| invalid)?;
    if !(0.0..=21600.0).contains(&seconds) {
        return Err(invalid.into());
    }
    if seconds == 0.0 {
        eprintln!("CI_COMPUTE_BUDGET_EXHAUSTED");
        return Ok(124);
    }
    // A crash, spawn failure or interrupted owner cannot leave free time.
    save(&mut stream, 0.0)?;
    let start = Instant::now();
    let result = run(seconds)?;
    let elapsed = start.elapsed().as_secs_f64();
    let (empty, code) = finish(result, elapsed >= seconds);
    let left = if empty { 0.0 } else { seconds - elapsed };
    save(&mut stream, left)?;
    eprintln!("CI_COMPUTE elapsed_seconds={elapsed:.3} remaining_seconds={left:.3} exit={result}");
    Ok(code)
}

#[cfg(not(verus_keep_ghost))]
fn execute(
    root: &Path,
    args: &[OsString],
    send: fn(i32) -> io::Result<()>,
    local: bool,
) -> Result<u8> {
    let (program, tail) = args.split_first().ok_or("missing scoped command")?;
    with_allowance(root, |seconds| {
        let mut cmd = invocation(|name| command(name), program, seconds);
        if local {
            prebuilt::local(&mut cmd);
        }
        cmd.current_dir(root).args(tail);
        command::guarded(
            &mut cmd,
            dependencies::fetch_budget(),
            command::Control::Scoped {
                timed: seconds.is_some(),
                send,
            },
        )
    })
}

#[cfg(not(verus_keep_ghost))]
fn invocation(
    make: impl FnOnce(&OsStr) -> Command,
    program: &OsStr,
    seconds: Option<f64>,
) -> Command {
    let mut cmd = match seconds {
        Some(time) => {
            let mut timer = make(OsStr::new("timeout"));
            timer
                .arg("--kill-after=5s")
                .arg(format!("{time}s"))
                .arg(program)
                .env("STRATALINT_CI_COMPUTE_ACTIVE", "1");
            timer
        }
        None => make(program),
    };
    cmd.env_remove(prebuilt::CANCEL).process_group(0);
    cmd
}

// The parent holds the install lock, but has not acquired either build lock.
// Reap even the utility's descendants before interpreting its one response.
#[cfg(not(verus_keep_ghost))]
pub(crate) fn utility(
    root: &Path,
    make: impl FnOnce(&OsStr) -> Command,
    producer: &Path,
    send: fn(i32) -> io::Result<()>,
    output: &mut Vec<u8>,
) -> Result<u8> {
    with_allowance(root, |seconds| {
        let mut cmd = invocation(make, OsStr::new("dotnet"), seconds);
        cmd.arg(producer).arg("lean-utility-input");
        command::capture(
            &mut cmd,
            dependencies::fetch_budget(),
            command::Control::Scoped {
                timed: seconds.is_some(),
                send,
            },
            output,
        )
    })
}

#[cfg(not(verus_keep_ghost))]
fn with_allowance(root: &Path, launch: impl FnOnce(Option<f64>) -> Result<u8>) -> Result<u8> {
    if !prebuilt::budgeted() {
        return launch(None);
    }
    let file = env::var_os("STRATALINT_CI_COMPUTE_BUDGET").ok_or("missing compute allowance")?;
    charge(&root.join(file), |time| launch(Some(time))).or_else(|e| {
        eprintln!("CI_COMPUTE_ERROR {e}");
        Ok(2)
    })
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::*;

    #[test]
    fn invalid_exhausted_or_busy_allowances_never_start_work() -> Result<()> {
        let file = tempfile::NamedTempFile::new()?;
        let path = file.path();
        for input in ["", "not a time", "-1", "NaN", "inf", "21601"] {
            fs::write(path, input)?;
            assert!(charge(path, |_| panic!()).is_err());
            assert_eq!(fs::read_to_string(path)?, input);
        }
        fs::write(path, "0")?;
        assert_eq!(charge(path, |_| panic!())?, 124);
        fs::write(path, "60")?;
        file.as_file().try_lock()?;
        assert!(charge(path, |_| panic!()).is_err());
        assert_eq!(fs::read_to_string(path)?, "60");
        Ok(())
    }

    #[test]
    fn allowance_is_exclusive_and_zero_until_a_result_is_charged() -> Result<()> {
        let file = tempfile::NamedTempFile::new()?;
        let path = file.path();
        for code in [0, 18, 124, 137] {
            fs::write(path, "60.0\n")?;
            assert_eq!(
                charge(path, |time| {
                    assert_eq!(time, 60.0);
                    assert_eq!(fs::read_to_string(path)?, "0");
                    assert!(file.as_file().try_lock().is_err());
                    Ok(code)
                })?,
                code
            );
            let balance: f64 = fs::read_to_string(path)?.parse()?;
            assert_eq!(balance == 0.0, matches!(code, 124 | 137));
            assert!(balance < 60.0);
        }
        fs::write(path, "60")?;
        assert!(charge(path, |_| Err("spawn failed".into())).is_err());
        assert_eq!(fs::read_to_string(path)?, "0");
        assert_eq!(finish(0, true), (true, 124));
        assert_eq!(finish(18, true), (true, 18));
        Ok(())
    }
}
