#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
mod policy;

mod process;
mod slots;

#[cfg(not(verus_keep_ghost))]
use std::ffi::{OsStr, OsString};
#[cfg(not(verus_keep_ghost))]
use std::os::unix::process::CommandExt;
#[cfg(not(verus_keep_ghost))]
use std::{env, io, process::Command};

#[cfg(not(verus_keep_ghost))]
fn count(value: &OsStr, max: usize, zero: bool) -> Option<usize> {
    let text = value.to_str()?;
    if text.is_empty()
        || !text.bytes().all(|b| b.is_ascii_digit())
        || (text.starts_with('0') && (!zero || text.len() > 1))
    {
        return None;
    }
    let value: usize = text.parse().ok()?;
    (value <= max).then_some(value)
}

#[cfg(not(verus_keep_ghost))]
fn nonempty_env(key: &str) -> Option<OsString> {
    env::var_os(key).filter(|value| !value.is_empty())
}

#[cfg(not(verus_keep_ghost))]
fn capacity(args: &[OsString], mut input: impl FnMut(&str) -> Option<OsString>) -> Option<usize> {
    let [role_flag, role, slot, separator, _, ..] = args else {
        return None;
    };
    if role_flag != "--role" || slot != "--lean-slot" || separator != "--" {
        return None;
    }
    let role = role.to_str()?.as_bytes();
    if !role.first().is_some_and(u8::is_ascii_alphanumeric)
        || !role
            .iter()
            .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || *b == b'-')
    {
        return None;
    }
    if input("STRATALINT_SUPERVISOR_CLOCK").is_some() || input("PREFLIGHT_DEADLINE_AT").is_some() {
        return None;
    }
    if let Some(value) = input("STRATALINT_LOCK_TIMEOUT_SECONDS") {
        count(&value, 86400, false)?;
    }
    if let Some(value) = input("STRATALINT_BUILD_TIMEOUT_SECONDS") {
        count(&value, 86400, true)?;
    }
    match input("STRATALINT_LEAN_MAX_CONCURRENCY") {
        Some(value) => count(&value, 64, false),
        None => Some(5),
    }
}

#[cfg(not(verus_keep_ghost))]
fn supervisor(path: &OsStr, args: &[OsString], native: bool) -> Command {
    let mut command = Command::new(path);
    if native {
        command.args(&args[..2]).args(&args[3..]);
    } else {
        command.args(args);
    }
    command
}

#[cfg(not(verus_keep_ghost))]
fn legacy(path: &OsStr, args: &[OsString]) -> io::Result<i32> {
    Err(supervisor(path, args, false).exec())
}

#[cfg(not(verus_keep_ghost))]
fn run() -> io::Result<i32> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    if args == ["--version"] {
        println!("trureturing-lean-slot {}", env!("CARGO_PKG_VERSION"));
        return Ok(0);
    }
    let [verb, path, original @ ..] = args.as_slice() else {
        return Ok(usage());
    };
    if (verb != "run" && verb != "__hold") || path.is_empty() {
        return Ok(usage());
    }
    let Some(capacity) = capacity(original, nonempty_env) else {
        return legacy(path, original);
    };
    let signals = process::Signals::block()?;
    if verb == "run" {
        // The holder outlives a launcher killed before its child shuts down.
        let mut holder = Command::new(env::current_exe()?);
        holder.arg("__hold").arg(path).args(original);
        return signals.run(holder);
    }

    let root = slots::root(nonempty_env("STRATALINT_SUPERVISOR_ROOT"));
    let lease = slots::acquire(&root, capacity)?;
    let status = signals.run(supervisor(path, original, lease.is_some()));
    if let Some(lease) = lease {
        // An unexpected wait error leaves the record for legacy recovery.
        if status.is_ok() {
            if let Err(error) = lease.release() {
                eprintln!("trureturing-lean-slot: releasing slot: {error}");
            }
        }
    }
    status
}

#[cfg(not(verus_keep_ghost))]
fn usage() -> i32 {
    eprintln!(
        "usage: trureturing-lean-slot run SUPERVISOR --role ROLE --lean-slot -- COMMAND [ARG ...]"
    );
    2
}

#[cfg(not(verus_keep_ghost))]
fn main() {
    let code = run().unwrap_or_else(|error| {
        eprintln!("trureturing-lean-slot: {error}");
        match error.kind() {
            io::ErrorKind::NotFound => 127,
            io::ErrorKind::PermissionDenied => 126,
            _ => 125,
        }
    });
    std::process::exit(code);
}

mod tests;
