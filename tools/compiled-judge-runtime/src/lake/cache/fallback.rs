//! Decide once from the preparation stream. The second command owns its own stdout.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(found => ensures
    found == (already || (warm && zero)),
))]
fn observe(already: bool, warm: bool, zero: bool) -> bool {
    already || (warm && zero)
}

#[cfg_attr(verus_keep_ghost, verus_spec(count => ensures
    count <= 1,
    (count == 1) <==> (preparation == 0 && (!valid || !complete)),
))]
fn requests(preparation: u8, valid: bool, complete: bool) -> u8 {
    if preparation != 0 || (valid && complete) {
        0
    } else {
        1
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(code => ensures
    preparation != 0 ==> code == preparation,
    preparation == 0 && second.is_none() ==> code == 0,
    preparation == 0 && second.is_some() ==> code == second.unwrap(),
))]
fn status(preparation: u8, second: Option<u8>) -> u8 {
    if preparation != 0 {
        preparation
    } else {
        second.unwrap_or(0)
    }
}

#[cfg(not(verus_keep_ghost))]
pub(super) use native::{finish, Log};
#[cfg(not(verus_keep_ghost))]
mod native {
    use super::super::*;
    use std::io::Write;
    // The same log receives only the first command's stdout, including the
    // empty stream on a refusal. Never truncate through a stale link.
    pub(in crate::lake::cache) struct Log {
        directory: PathBuf,
        file: File,
    }
    impl Log {
        #[cfg(test)]
        pub(super) fn for_test(path: &Path) -> Self {
            Self {
                directory: path.parent().unwrap().to_owned(),
                file: File::create(path).unwrap(),
            }
        }

        pub(in crate::lake::cache) fn open(root: &Path) -> Result<Self> {
            let directory = PathBuf::from(env::var_os("RUNNER_TEMP").ok_or("missing RUNNER_TEMP")?);
            if !observation::outside_lake(root, &directory) {
                return Err("runner log would touch .lake".into());
            }
            let directory = directory.canonicalize()?;
            let path = directory.join("lean-compile-dependencies.log");
            let file = tempfile::NamedTempFile::new_in(&directory)?
                .persist(&path)
                .map_err(|e| e.error)?;
            Ok(Self { directory, file })
        }
    }

    // Ignore non-receipt lines. Finish decoding even after a hit: a later
    // malformed value invalidates the entire stream just as jq -s did.
    pub(in crate::lake::cache) fn complete(bytes: &[u8]) -> serde_json::Result<bool> {
        let mut hit = false;
        for payload in bytes
            .split(|&c| c == b'\n')
            .filter_map(|l| l.strip_prefix(b"LEAN_CACHE "))
        {
            for row in serde_json::Deserializer::from_slice(payload).into_iter::<Value>() {
                let row = row?;
                hit = super::observe(
                    hit,
                    row["mathlib_olean_state"] == "warm",
                    row["mathlib_missing_olean_files"].as_f64() == Some(0.0),
                );
            }
        }
        Ok(hit)
    }

    pub(in crate::lake::cache) fn finish(
        log: &mut Log,
        preparation: u8,
        bytes: &[u8],
        fetch: impl FnOnce(&Path) -> Result<u8>,
    ) -> Result<u8> {
        log.file.write_all(bytes)?;
        log.file.flush()?;
        let receipt = if preparation == 0 {
            complete(bytes)
        } else {
            Ok(false)
        };
        if let Err(e) = &receipt {
            command::diagnostic(format_args!("lean-compile-dependencies: {e}"));
        }
        let second = match super::requests(preparation, receipt.is_ok(), receipt.unwrap_or(false)) {
            0 => None,
            1 => Some(fetch(&log.directory)?),
            _ => unreachable!(),
        };
        Ok(super::status(preparation, second))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn failed_preparation_keeps_its_log_and_never_invokes_the_writer() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("log");
        let mut log = Log::for_test(&path);
        assert_eq!(
            finish(&mut log, 29, b"original\n", |_| panic!("late fetch")).unwrap(),
            29
        );
        assert_eq!(std::fs::read(&path).unwrap(), b"original\n");
        let mut called = 0;
        assert_eq!(
            finish(&mut log, 0, b"", |_| {
                called += 1;
                Ok(27)
            })
            .unwrap(),
            27
        );
        assert_eq!(called, 1);
    }

    #[test]
    fn only_a_complete_receipt_in_an_intact_stream_skips_the_fetch() {
        let warm = r#"LEAN_CACHE {"mathlib_olean_state":"warm","mathlib_missing_olean_files":0}"#;
        let cold = warm.replace("warm", "cold");
        let missing = warm.replace(":0", ":2");
        for (i, (bytes, expected)) in [
            (warm.to_owned(), false),
            (cold.clone(), true),
            (warm.replace(":0", ":null"), true),
            (warm.replace("warm", "probe_failed"), true),
            (missing.clone(), true),
            (String::new(), true),
            (format!("noise\n{warm}\n"), false),
            (format!("{missing}\n{cold}"), true),
            (format!("{warm}\n{cold}"), false),
            (format!("{warm}\nLEAN_CACHE {{"), true),
            (warm.replace(":0", ":\"0\""), true),
            ("LEAN_CACHE {}".into(), true),
            (warm.replace(":0", ":false"), true),
            (warm.replace(":0", ":0.0"), false),
        ]
        .into_iter()
        .enumerate()
        {
            let value = native::complete(bytes.as_bytes());
            assert_eq!(
                requests(0, value.is_ok(), value.unwrap_or(false)),
                u8::from(expected),
                "case {i}"
            );
        }
        assert_eq!(requests(29, false, false), 0);
        assert_eq!(status(29, None), 29);
        assert_eq!(status(0, Some(27)), 27);
    }
}
