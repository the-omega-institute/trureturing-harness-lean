//! The assignment inventory and ordinary cache caller own different retry policies.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(not(verus_keep_ghost), derive(Debug, PartialEq, Eq))]
enum Action {
    Hit,
    Missing,
    Corrupt,
    Retry,
    Failed(Option<i32>),
    Timeout,
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result == Action::Hit) == (!timeout && code == Some(0i32)),
    (result == Action::Missing) == (!timeout && (code == Some(4i32) || snapshot && code == Some(2i32))),
    (result == Action::Corrupt) == (!timeout && snapshot && code == Some(65i32)),
    (result == Action::Retry) == (timeout && !snapshot && !retried && remaining),
    (result == Action::Timeout) == (timeout && (snapshot || retried || !remaining)),
    (result == Action::Failed(code)) == (!timeout && code != Some(0i32) && code != Some(4i32)
        && (!snapshot || (code != Some(2i32) && code != Some(65i32))))
))]
fn classify(
    snapshot: bool,
    code: Option<i32>,
    timeout: bool,
    retried: bool,
    remaining: bool,
) -> Action {
    if timeout {
        if !snapshot && !retried && remaining {
            return Action::Retry;
        }
        return Action::Timeout;
    }
    match code {
        Some(0) => Action::Hit,
        Some(4) => Action::Missing,
        Some(2) if snapshot => Action::Missing,
        Some(65) if snapshot => Action::Corrupt,
        _ => Action::Failed(code),
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) use native::{address, read};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{classify, Action};
    use crate::{
        compiler_install::runtime::{archive_unit, field},
        report_cache::{batch, compiler_input, reuse::Result},
        report_shard::InstallMask,
    };
    use serde_json::Value;
    use std::{
        fs::{self, File},
        io::{self, ErrorKind},
        path::Path,
        time::{Duration, Instant},
    };

    type Run<'a> = dyn FnMut(&[String], Instant) -> io::Result<Option<i32>> + 'a;

    // The inventory delegates its GET to compiler_input, which owns the
    // 180-second window and single crash retry. Never retry its reply here.
    fn download(
        address: [String; 4],
        size: u64,
        snapshot: bool,
        deadline: Instant,
        run: &mut Run<'_>,
    ) -> Result<Action> {
        if snapshot {
            let code = compiler_input::fetch(address, Instant::now, run)?;
            return Ok(classify(true, Some(i32::from(code)), false, false, false));
        }
        let budget = Duration::from_secs_f64((120.0 + size as f64 / 524288.0).min(1800.0));
        let [id, sha, bytes, dest] = address;
        let mut retried = false;
        loop {
            let now = Instant::now();
            if now >= deadline {
                return Err("compiler cache read budget expired".into());
            }
            let target = Path::new(&dest);
            let stage = tempfile::tempdir_in(target.parent().ok_or("missing cache directory")?)?;
            let path = stage.path().join("payload");
            let args = [
                "compiler-unit".to_owned(),
                id.clone(),
                sha.clone(),
                bytes.clone(),
                path.to_str().ok_or("invalid cache destination")?.to_owned(),
            ];
            let action = match run(&args, deadline.min(now + budget)) {
                Err(error) if error.kind() == ErrorKind::TimedOut => {
                    classify(false, None, true, retried, Instant::now() < deadline)
                }
                Err(error) => return Err(error.into()),
                Ok(code) => classify(false, code, false, retried, false),
            };
            if action == Action::Hit {
                fs::rename(path, target)?;
            }
            stage.close()?;
            if action != Action::Retry {
                return Ok(action);
            }
            retried = true;
            eprintln!("Compiler cache GET timed out for {id}, retrying once");
        }
    }

    pub(in crate::report_cache::publish_compilers) fn address(row: &Value) -> Result<&str> {
        let fingerprint = archive_unit(row)?.ok_or("invalid compiler cache unit identity")?;
        Ok(row
            .get("cache_id")
            .map_or(Some(fingerprint), Value::as_str)
            .ok_or("invalid compiler cache id")?)
    }

    pub(in crate::report_cache::publish_compilers) fn read(
        lake: &Path,
        row: &Value,
        size: u64,
        snapshot: bool,
        deadline: Instant,
    ) -> Result<Option<File>> {
        let key = address(row)?;
        let mask = InstallMask::block()?;
        let scratch = tempfile::tempdir_in(lake)?;
        let payload = scratch.path().join("unit");
        let address = [
            key.to_owned(),
            field(row, "sha256")?.to_owned(),
            size.to_string(),
            payload
                .to_str()
                .ok_or("invalid compiler cache directory")?
                .to_owned(),
        ];
        let result = download(address, size, snapshot, deadline, &mut |args, until| {
            mask.check()?;
            let job = batch::start_with_mask(args, Some(&mask))?;
            let status = job
                .wait_checked(until, || mask.check())?
                .ok_or_else(|| io::Error::from(ErrorKind::TimedOut))?;
            Ok(status.code())
        });
        mask.check()?;
        let output = match result? {
            Action::Hit => {
                if Instant::now() >= deadline {
                    return Err("compiler cache read budget expired".into());
                }
                Some(File::open(payload)?)
            }
            Action::Missing => None,
            Action::Corrupt => {
                return Err(format!(
                    "compiler cache payload differs from its protected address: {key}"
                )
                .into())
            }
            Action::Failed(Some(code)) => {
                return Err(format!(
                    "compiler cache GET for {key} returned non-zero exit status {code}."
                )
                .into())
            }
            Action::Failed(None) => {
                return Err(format!("compiler cache GET for {key} terminated by signal").into())
            }
            Action::Timeout | Action::Retry => {
                return Err(io::Error::new(
                    ErrorKind::TimedOut,
                    format!("compiler cache GET timed out for {key}"),
                )
                .into())
            }
        };
        scratch.close()?;
        mask.check()?;
        Ok(output)
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        #[test]
        fn expired_ordinary_budget_never_launches_a_child() {
            let result = download(Default::default(), 1, false, Instant::now(), &mut |_, _| {
                panic!("unexpected read")
            });
            assert_eq!(
                result.unwrap_err().to_string(),
                "compiler cache read budget expired"
            );
        }

        #[test]
        fn snapshot_retries_crashes_and_plain_reader_retries_timeout() -> Result<()> {
            for (snapshot, replies, expected) in [
                (true, vec![-2], Action::Missing),
                (false, vec![-2], Action::Failed(None)),
                (false, vec![1], Action::Failed(Some(1))),
                (true, vec![1, 0], Action::Hit),
                (true, vec![1, 1], Action::Missing),
                (true, vec![4], Action::Missing),
                (false, vec![4], Action::Missing),
                (true, vec![2], Action::Missing),
                (false, vec![2], Action::Failed(Some(2))),
                (true, vec![65], Action::Corrupt),
                (false, vec![65], Action::Failed(Some(65))),
                (true, vec![-1], Action::Missing),
                (false, vec![-1, -1], Action::Timeout),
                (false, vec![-1, 0], Action::Hit),
                (false, vec![-1, 4], Action::Missing),
            ] {
                let root = tempfile::tempdir()?;
                let file = root.path().join("compiler");
                let mut replies = replies.into_iter();
                let start = Instant::now();
                let status = download(
                    [
                        "key".into(),
                        "sha".into(),
                        "524288".into(),
                        file.to_str().unwrap().into(),
                    ],
                    524288,
                    snapshot,
                    start + Duration::from_secs(300),
                    &mut |args, until| {
                        assert_eq!(&args[..4], ["compiler-unit", "key", "sha", "524288"]);
                        let seconds = if snapshot { 180 } else { 121 };
                        assert!(until >= start + Duration::from_secs(seconds));
                        assert!(until <= Instant::now() + Duration::from_secs(seconds));
                        let payload = Path::new(&args[4]);
                        assert!(!payload.exists());
                        let code = replies.next().expect("unexpected retry");
                        fs::write(payload, if code == 0 { "good" } else { "partial" })?;
                        if code == -1 {
                            return Err(ErrorKind::TimedOut.into());
                        }
                        Ok((code != -2).then_some(code))
                    },
                )?;
                assert_eq!(status, expected);
                assert!(replies.next().is_none());
                if expected == Action::Hit {
                    assert_eq!(fs::read(&file)?, b"good");
                    fs::remove_file(file)?;
                }
                assert_eq!(fs::read_dir(root.path())?.count(), 0);
            }
            Ok(())
        }
    }
}
