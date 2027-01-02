//! Supervise one compiler checkpoint read in the protected Report worker.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ns => ensures ns == 180_000_000_000))]
fn budget_ns() -> u64 {
    180_000_000_000
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok <==> elapsed_ns < 180_000_000_000))]
fn has_time(elapsed_ns: u128) -> bool {
    elapsed_ns < budget_ns() as u128
}

// None directs a retry. All other results are final and go to the worker.
// A normal miss, signal, timeout or service failure cannot consume a retry.
#[cfg_attr(verus_keep_ghost, verus_spec(status => ensures
    status == Some(0u8) <==> code == Some(0i32),
    status.is_none() <==> code == Some(1i32) && !retried && elapsed_ns < 180_000_000_000,
    status == Some(4u8) <==> code == Some(4i32),
    status == Some(65u8) <==> code == Some(65i32),
    status == Some(2u8) <==> code != Some(0i32) && code != Some(4i32) && code != Some(65i32)
        && (code != Some(1i32) || retried || elapsed_ns >= 180_000_000_000),
))]
fn decide(code: Option<i32>, retried: bool, elapsed_ns: u128) -> Option<u8> {
    let remaining = has_time(elapsed_ns);
    match code {
        Some(0) => Some(0),
        Some(1) if !retried && remaining => None,
        Some(4) => Some(4),
        Some(65) => Some(65),
        _ => Some(2),
    }
}

#[cfg(not(verus_keep_ghost))]
use std::{
    fs, io,
    os::unix::fs::PermissionsExt,
    path::Path,
    time::{Duration, Instant},
};

#[cfg(not(verus_keep_ghost))]
pub(super) fn download(args: [String; 4]) -> io::Result<u8> {
    fetch(args, Instant::now, |request, deadline| {
        let job = super::batch::start(request)?;
        match job.wait_until(deadline)? {
            Some(status) => Ok(status.code()),
            None => Err(io::Error::new(
                io::ErrorKind::TimedOut,
                "180 second read budget exhausted",
            )),
        }
    })
}

#[cfg(not(verus_keep_ghost))]
pub(super) fn fetch(
    [id, digest, bytes, target]: [String; 4],
    now: impl Fn() -> Instant,
    mut run: impl FnMut(&[String], Instant) -> io::Result<Option<i32>>,
) -> io::Result<u8> {
    let dest = Path::new(&target);
    let parent = dest.parent().filter(|p| p.is_absolute()).ok_or_else(|| {
        io::Error::new(
            io::ErrorKind::InvalidInput,
            "expected absolute compiler unit destination",
        )
    })?;
    let start = now();
    let deadline = start + Duration::from_nanos(budget_ns());
    let mut request = ["compiler-unit".into(), id, digest, bytes, String::new()];
    let mut retried = false;
    loop {
        // A killed SDK process may leave both the payload and decode scratch.
        // Keep each attempt private on the destination filesystem.
        let stage = tempfile::Builder::new()
            .permissions(fs::Permissions::from_mode(0o700))
            .tempdir_in(parent)?;
        let payload = stage.path().join("payload");
        request[4] = payload.to_str().ok_or(io::ErrorKind::InvalidData)?.into();
        // Staging and cleanup both count against the same deadline.
        if !has_time(now().duration_since(start).as_nanos()) {
            stage.close()?;
            eprintln!(
                "Compiler unit {} exhausted its read budget before launch",
                request[1]
            );
            return Ok(2);
        }
        let result = run(&request, deadline);
        let elapsed = now().duration_since(start);
        let code = result.as_ref().copied().ok().flatten();
        let status = decide(code, retried, elapsed.as_nanos());
        if status == Some(0) {
            fs::rename(payload, dest)?;
        }
        stage.close()?;
        if status != Some(0) {
            let reason = match result {
                Ok(Some(n)) => format!("exit {n}"),
                Ok(None) => "signal".to_owned(),
                Err(error) => error.to_string(),
            };
            let next = match status {
                None => "retrying the same address once",
                Some(65) => "corrupt payload",
                Some(4) => "cache miss",
                _ => "reader unavailable",
            };
            eprintln!(
                "Compiler unit {} attempt {} after {} ms ({reason}), {next}",
                request[1],
                if retried { 2 } else { 1 },
                elapsed.as_millis()
            );
        }
        if let Some(status) = status {
            return Ok(status);
        }
        retried = true;
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::fetch;
    use std::{
        cell::Cell,
        fs, io,
        os::unix::fs::PermissionsExt,
        path::{Path, PathBuf},
        time::{Duration, Instant},
    };

    type Reply = Result<Option<i32>, io::ErrorKind>;
    const CRASH: Reply = Ok(Some(1));

    fn request(destination: &Path) -> [String; 4] {
        [
            "a".repeat(64),
            "b".repeat(64),
            "8".into(),
            destination.to_str().unwrap().into(),
        ]
    }

    fn check(replies: &[Reply], elapsed_ms: u64, status: u8, contents: &[u8]) {
        let root = tempfile::tempdir().unwrap();
        let destination = root.path().join("compiler unit");
        fs::write(&destination, b"original").unwrap();
        let args = request(&destination);
        let start = Instant::now();
        let clock = Cell::new(start);
        let mut previous: Option<PathBuf> = None;
        let mut steps = replies.iter().copied();
        let result = fetch(
            args.clone(),
            || clock.get(),
            |command, deadline| {
                assert_eq!(deadline, start + Duration::from_secs(180));
                assert_eq!(command.len(), 5);
                assert_eq!(command[0], "compiler-unit");
                assert_eq!(command[1..4], args[..3]);
                assert_eq!(fs::read(&destination).unwrap(), b"original");

                let payload = Path::new(&command[4]);
                let stage = payload.parent().unwrap();
                assert!(payload.is_absolute());
                assert_eq!(payload.file_name().unwrap(), "payload");
                assert_eq!(stage.parent(), Some(root.path()));
                assert_eq!(stage.metadata().unwrap().permissions().mode() & 0o077, 0);
                assert!(stage.is_dir() && !payload.try_exists().unwrap());
                if let Some(old) = previous.replace(stage.to_owned()) {
                    assert!(!old.try_exists().unwrap());
                }

                clock.set(start + Duration::from_millis(elapsed_ms));
                let code = steps.next().expect("unexpected compiler attempt")?;
                let data = if code == Some(0) {
                    b"complete"
                } else {
                    b"fragment"
                };
                fs::write(payload, data).unwrap();
                fs::create_dir(stage.join("leftover")).unwrap();
                Ok(code)
            },
        );
        assert_eq!(result.unwrap(), status, "{replies:?}");
        assert_eq!(steps.len(), 0);
        assert!(!previous.unwrap().try_exists().unwrap());
        assert_eq!(fs::read(destination).unwrap(), contents);
    }

    #[test]
    fn only_the_first_crash_can_retry_within_the_original_deadline() {
        check(&[Ok(Some(0))], 1, 0, b"complete");
        check(&[CRASH, Ok(Some(0))], 179_999, 0, b"complete");
        check(&[CRASH, CRASH], 1, 2, b"original");
        check(&[CRASH], 180_000, 2, b"original");
        check(&[CRASH], 180_001, 2, b"original");
    }

    #[test]
    fn terminal_outcomes_preserve_the_destination_on_either_attempt() {
        check(&[Ok(None)], 180_000, 2, b"original");
        for (reply, status) in [
            (Ok(Some(4)), 4),
            (Ok(Some(65)), 65),
            (Ok(Some(2)), 2),
            (Ok(Some(17)), 2),
            (Ok(None), 2),
            (Err(io::ErrorKind::TimedOut), 2),
            (Err(io::ErrorKind::NotFound), 2),
        ] {
            check(&[reply], 1, status, b"original");
            check(&[CRASH, reply], 1, status, b"original");
        }
    }

    #[test]
    fn cleanup_can_consume_the_time_left_for_a_retry() {
        let root = tempfile::tempdir().unwrap();
        let start = Instant::now();
        let tick = Cell::new(0);
        let mut attempts = 0;
        let result = fetch(
            request(&root.path().join("unit")),
            || {
                let t = tick.get();
                tick.set(t + 1);
                start + Duration::from_secs([0, 0, 179, 180][t])
            },
            |_, _| {
                attempts += 1;
                Ok(Some(1))
            },
        );
        assert_eq!(attempts, 1);
        assert_eq!(result.unwrap(), 2);
        assert_eq!(fs::read_dir(root.path()).unwrap().count(), 0);
    }

    #[test]
    fn failed_install_cleans_the_stage_and_leaves_the_destination_intact() {
        let root = tempfile::tempdir().unwrap();
        let destination = root.path().join("occupied");
        fs::create_dir(&destination).unwrap();
        let original = destination.join("original");
        fs::write(&original, b"keep").unwrap();
        let mut stage = None;
        let result = fetch(request(&destination), Instant::now, |command, _| {
            let payload = Path::new(&command[4]);
            assert!(stage.is_none());
            stage = Some(payload.parent().unwrap().to_owned());
            fs::write(payload, b"complete").unwrap();
            Ok(Some(0))
        });
        assert!(result.is_err());
        assert!(!stage.unwrap().try_exists().unwrap());
        assert_eq!(fs::read(original).unwrap(), b"keep");
    }
}
