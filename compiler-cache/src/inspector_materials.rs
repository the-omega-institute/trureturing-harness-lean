//! The statement spool protocol consumed by reportInspector.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (size <= 65536 && (size > 0 || has_data))
))]
fn valid_chunk(size: u64, has_data: bool) -> bool {
    size <= 65536 && (size != 0 || has_data)
}

#[cfg_attr(verus_keep_ghost, verus_spec(n => ensures
    n <= 65536 && n <= remaining && (n == remaining || n == 65536)
))]
fn block_len(remaining: u64) -> u64 {
    if remaining < 65536 { remaining } else { 65536 }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use flate2::{Compression, GzBuilder};
    use std::{
        ffi::OsString,
        fs::{self, File},
        io::{self, BufRead, Read, Write},
        path::Path,
        process::ExitCode,
    };

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    fn length(line: &[u8], chunk: bool) -> Result<u64> {
        if chunk && line == b"0\n" {
            return Ok(0);
        }
        let digits = line.strip_suffix(b"\n").unwrap_or_default();
        if digits.is_empty() || digits[0] == b'0' || !digits.iter().all(u8::is_ascii_digit) {
            let kind = if chunk { "chunk" } else { "frame" };
            return Err(format!("invalid or missing material {kind} length").into());
        }
        // An oversized decimal is still a frame length. Read until EOF, without
        // allocating space for the advertised length.
        if digits.len() > 4300 {
            return Err(format!("Exceeds the limit (4300 digits) for integer string conversion: value has {} digits; use sys.set_int_max_str_digits() to increase the limit",digits.len()).into());
        }
        Ok(std::str::from_utf8(digits)?.parse().unwrap_or(u64::MAX))
    }

    fn body(input: &mut impl BufRead, out: &mut impl Write, fixed: Option<u64>) -> Result<()> {
        let mut data = [0u8; 65536];
        let mut any = false;
        let mut line = Vec::new();
        loop {
            let mut left = if let Some(n) = fixed {
                n
            } else {
                line.clear();
                input.by_ref().take(32).read_until(b'\n', &mut line)?;
                let n = length(&line, true)?;
                if !valid_chunk(n, any) {
                    return Err(if n == 0 {
                        "empty material frame"
                    } else {
                        "material chunk exceeds writer buffer"
                    }
                    .into());
                }
                if n == 0 {
                    return Ok(());
                }
                n
            };
            while left != 0 {
                let n = input.read(&mut data[..block_len(left) as usize])?;
                if n == 0 {
                    return Err("truncated material frame".into());
                }
                out.write_all(&data[..n])?;
                left -= n as u64;
                any = true;
            }
            if fixed.is_some() {
                return Ok(());
            }
        }
    }

    pub(crate) fn close_file(file: File) -> io::Result<()> {
        use std::os::fd::IntoRawFd;
        // SAFETY: consume the sole owner. Never retry close on an error, since
        // the OS may already have reassigned the descriptor.
        if unsafe { libc::close(file.into_raw_fd()) } == 0 {
            Ok(())
        } else {
            Err(io::Error::last_os_error())
        }
    }

    fn stream(input: &mut impl BufRead, output: &mut impl Write, spool: &Path) -> Result<()> {
        stream_with(input, output, spool, close_file)
    }

    fn stream_with(
        input: &mut impl BufRead,
        output: &mut impl Write,
        spool: &Path,
        mut close: impl FnMut(File) -> io::Result<()>,
    ) -> Result<()> {
        fs::create_dir_all(spool)
            .map_err(|e| crate::inspector_prepare::runtime::io_message(&e, spool))?;
        let mut line = Vec::new();
        for index in 0u64.. {
            line.clear();
            input.read_until(b'\n', &mut line)?;
            if line == b"done\n" {
                output.write_all(b"done\n")?;
                output.flush()?;
                return Ok(());
            }
            let fixed = if line == b"chunks\n" {
                None
            } else {
                Some(length(&line, false)?)
            };
            let dest = spool.join(format!("{index}.statement.gz"));
            let tmp = spool.join(format!("{index}.statement.gz.tmp"));
            let result = (|| -> Result<()> {
                let raw = File::create_new(&tmp)
                    .map_err(|e| crate::inspector_prepare::runtime::io_message(&e, &tmp))?;
                let mut out = GzBuilder::new()
                    .mtime(0)
                    .operating_system(255)
                    .write(raw, Compression::new(6));
                body(input, &mut out, fixed)?;
                close(out.finish()?)?;
                fs::rename(&tmp, &dest).map_err(|e| {
                    format!(
                        "{} -> '{}'",
                        crate::inspector_prepare::runtime::io_message(&e, &tmp),
                        dest.display()
                    )
                })?;
                Ok(())
            })();
            // The old writer unlinks the temporary name even if exclusive open failed.
            if let Err(e) = fs::remove_file(&tmp) {
                if e.kind() != io::ErrorKind::NotFound {
                    return Err(crate::inspector_prepare::runtime::io_message(&e, &tmp).into());
                }
            }
            result?;
            output.write_all(b"ok\n")?;
            output.flush()?;
        }
        unreachable!()
    }

    pub(crate) fn run(args: &[OsString]) -> ExitCode {
        let [spool] = args else {
            eprintln!(
                "usage: materials.py compact SPOOL_REPORT SPOOL_DIR OUTPUT | stream SPOOL_DIR"
            );
            return ExitCode::from(2);
        };
        match stream(
            &mut io::stdin().lock(),
            &mut io::stdout().lock(),
            Path::new(spool),
        ) {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("lean-report-materials: {error}");
                ExitCode::FAILURE
            }
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        #[test]
        fn lengths_are_decimal_and_chunk_zero_needs_data() {
            for s in [b"00\n".as_slice(), b"01\n", b"-1\n", b"1", b"1\r\n", b""] {
                assert!(length(s, false).is_err());
                assert!(length(s, true).is_err());
            }
            assert!(length(b"0\n", false).is_err());
            assert!(!valid_chunk(0, false));
            assert!(valid_chunk(0, true));
            assert!(valid_chunk(65536, false));
            assert!(!valid_chunk(65537, true));
        }

        #[test]
        fn close_error_prevents_replace_and_acknowledgement() -> Result<()> {
            let dir =
                std::env::temp_dir().join(format!("inspector-close-{}", uuid::Uuid::new_v4()));
            fs::create_dir(&dir)?;
            fs::write(dir.join("1.statement.gz"), b"prior")?;
            let mut output = Vec::new();
            let mut closed = 0;
            let error = stream_with(
                &mut b"1\na1\nbdone\n".as_slice(),
                &mut output,
                &dir,
                |file| {
                    close_file(file)?;
                    closed += 1;
                    if closed == 2 {
                        return Err(io::Error::from_raw_os_error(libc::ENOSPC));
                    }
                    Ok(())
                },
            )
            .unwrap_err();
            assert_eq!(
                error.downcast_ref::<io::Error>().unwrap().raw_os_error(),
                Some(libc::ENOSPC)
            );
            assert_eq!(output, b"ok\n");
            assert!(dir.join("0.statement.gz").is_file());
            assert_eq!(fs::read(dir.join("1.statement.gz"))?, b"prior");
            assert!(!dir.join("1.statement.gz.tmp").exists());
            fs::remove_dir_all(dir)?;
            Ok(())
        }

        #[test]
        fn acknowledge_after_replace_and_preserve_completed_prefix() -> Result<()> {
            let dir =
                std::env::temp_dir().join(format!("inspector-stream-{}", uuid::Uuid::new_v4()));
            fs::create_dir(&dir)?;
            fs::write(dir.join("2.statement.gz"), b"prior")?;
            let mut output = Vec::new();
            let error = stream(
                &mut b"3\nabcchunks\n1\na2\nbc0\n5\nxy".as_slice(),
                &mut output,
                &dir,
            )
            .unwrap_err();
            assert_eq!(error.to_string(), "truncated material frame");
            assert_eq!(output, b"ok\nok\n");
            assert_eq!(
                fs::read(dir.join("0.statement.gz"))?,
                fs::read(dir.join("1.statement.gz"))?
            );
            assert_eq!(fs::read(dir.join("2.statement.gz"))?, b"prior");
            assert!(!dir.join("2.statement.gz.tmp").exists());
            stream(&mut b"done\n".as_slice(), &mut output, &dir)?;
            assert_eq!(output, b"ok\nok\ndone\n");
            fs::remove_dir_all(dir)?;
            Ok(())
        }
    }
}
