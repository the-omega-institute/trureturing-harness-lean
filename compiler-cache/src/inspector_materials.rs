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

#[cfg_attr(verus_keep_ghost, verus_spec(n => ensures
    n == if leading == 2 { 2usize } else if leading > 0 { 1usize } else { 0usize }
))]
fn root_slashes(leading: usize) -> usize {
    match leading {
        0 | 2 => leading,
        _ => 1,
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use flate2::{Compression, GzBuilder};
    use std::{
        ffi::{OsStr, OsString},
        fs::{self, File},
        io::{self, BufRead, Read, Write},
        os::{
            fd::{AsFd, BorrowedFd},
            unix::ffi::OsStrExt,
        },
        path::{Path, PathBuf},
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
                read_until_retry(&mut input.by_ref().take(32), b'\n', &mut line)?;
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
                let n = read_retry(input, &mut data[..block_len(left) as usize])?;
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

    // StdoutLock treats EBADF as a successful write. A lost acknowledgement
    // must stop the stream before the next frame can be published.
    struct Replies<'a>(BorrowedFd<'a>);

    impl Write for Replies<'_> {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            rustix::io::write(self.0, bytes).map_err(Into::into)
        }

        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }

    fn io_detail(error: &io::Error) -> String {
        let text = error.to_string();
        match error.raw_os_error() {
            Some(code) => {
                let reason = text.split(" (os error ").next().unwrap_or(&text);
                format!("[Errno {code}] {reason}")
            }
            None => text,
        }
    }

    #[derive(Debug)]
    struct ReplyError(io::Error);

    impl std::fmt::Display for ReplyError {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str(&io_detail(&self.0))
        }
    }

    impl std::error::Error for ReplyError {}

    fn reply(output: &mut impl Write, line: &[u8]) -> Result<()> {
        output
            .write_all(line)
            .and_then(|()| output.flush())
            .map_err(ReplyError)?;
        Ok(())
    }

    fn read_retry(input: &mut impl Read, buffer: &mut [u8]) -> io::Result<usize> {
        loop {
            match input.read(buffer) {
                Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
                result => return result,
            }
        }
    }

    fn read_until_retry(
        input: &mut impl BufRead,
        delimiter: u8,
        buffer: &mut Vec<u8>,
    ) -> io::Result<usize> {
        loop {
            match input.read_until(delimiter, buffer) {
                Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
                result => return result,
            }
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
            read_until_retry(input, b'\n', &mut line)?;
            if line == b"done\n" {
                return reply(output, b"done\n");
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
                // The nested gzip/file contexts report a close failure even
                // when the input frame was also truncated.
                let frame = body(input, &mut out, fixed);
                close(out.finish()?)?;
                frame?;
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
            reply(output, b"ok\n")?;
        }
        unreachable!()
    }

    // Match pathlib.Path before mkdir. Resolving ".." here would change the
    // destination when an intermediate component is a symlink.
    fn spool_path(arg: &OsStr) -> PathBuf {
        let bytes = arg.as_bytes();
        let leading = bytes.iter().take_while(|&&b| b == b'/').count();
        let mut path = PathBuf::from(OsStr::from_bytes(&bytes[..root_slashes(leading)]));
        for part in bytes.split(|&b| b == b'/') {
            if !part.is_empty() && part != b"." {
                path.push(OsStr::from_bytes(part));
            }
        }
        path
    }

    fn directory_input(input: impl AsFd) -> bool {
        use rustix::fs::{FileType, fstat};
        fstat(input).is_ok_and(|s| FileType::from_raw_mode(s.st_mode) == FileType::Directory)
    }

    pub(crate) fn run(args: &[OsString]) -> ExitCode {
        // The original interpreter rejects a directory before executing the
        // writer. Do not consume a byte from the Inspector pipe to test it.
        let stdin = io::stdin();
        if directory_input(&stdin) {
            eprintln!("lean-report-materials: <stdin> is a directory, cannot continue");
            return ExitCode::FAILURE;
        }
        let [spool] = args else {
            eprintln!(
                "usage: materials.py compact SPOOL_REPORT SPOOL_DIR OUTPUT | stream SPOOL_DIR"
            );
            return ExitCode::from(2);
        };
        let stdout = io::stdout().lock();
        match stream(
            &mut stdin.lock(),
            &mut Replies(stdout.as_fd()),
            &spool_path(spool),
        ) {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                if let Some(reply) = error.downcast_ref::<ReplyError>() {
                    eprintln!("lean-report-materials: {reply}");
                    // The legacy writer also fails its final stdout flush.
                    let class = if reply.0.raw_os_error() == Some(libc::EPIPE) {
                        "BrokenPipeError"
                    } else {
                        "OSError"
                    };
                    eprintln!(
                        "Exception ignored in: <_io.TextIOWrapper name='<stdout>' mode='w' encoding='utf-8'>\n{class}: {reply}"
                    );
                    return ExitCode::from(120);
                }
                if let Some(io) = error.downcast_ref::<io::Error>() {
                    eprintln!("lean-report-materials: {}", io_detail(io));
                } else {
                    eprintln!("lean-report-materials: {error}");
                }
                ExitCode::FAILURE
            }
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        #[test]
        fn spool_paths_match_posix_pathlib_without_resolving_parents() {
            for (arg, expected) in [
                ("./a//b/./", "a/b"),
                ("a/../b/", "a/../b"),
                ("//a/./b", "//a/b"),
                ("///a////b", "/a/b"),
                ("/.", "/"),
                ("//", "//"),
            ] {
                assert_eq!(spool_path(OsStr::new(arg)).as_os_str(), expected);
            }
            for arg in ["", ".", "./."] {
                assert_eq!(spool_path(OsStr::new(arg)).join("file").as_os_str(), "file");
            }
            let raw = OsStr::from_bytes(b"./a/\xff/");
            assert_eq!(spool_path(raw).as_os_str().as_bytes(), b"a/\xff");
        }

        #[test]
        fn new_spool_with_trailing_dot_accepts_its_first_frame() -> Result<()> {
            let dir =
                std::env::temp_dir().join(format!("inspector-spool-{}", uuid::Uuid::new_v4()));
            let spool = spool_path(dir.join(".").as_os_str());
            let mut output = Vec::new();
            stream(&mut b"1\nxdone\n".as_slice(), &mut output, &spool)?;
            assert_eq!(output, b"ok\ndone\n");
            assert!(dir.join("0.statement.gz").is_file());
            fs::remove_dir_all(dir)?;
            Ok(())
        }

        #[test]
        fn directory_is_detected_without_reading_a_frame() -> Result<()> {
            let dir = File::open(std::env::temp_dir())?;
            assert!(directory_input(&dir));
            let (mut reader, mut writer) = std::io::pipe()?;
            writer.write_all(b"done\n")?;
            drop(writer);
            assert!(!directory_input(&reader));
            let mut bytes = Vec::new();
            reader.read_to_end(&mut bytes)?;
            assert_eq!(bytes, b"done\n");
            Ok(())
        }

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

        struct Interrupting {
            inner: io::Cursor<Vec<u8>>,
            interrupted: bool,
        }

        impl Read for Interrupting {
            fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
                if !self.interrupted {
                    self.interrupted = true;
                    return Err(io::Error::from(io::ErrorKind::Interrupted));
                }
                self.inner.read(buffer)
            }
        }

        impl BufRead for Interrupting {
            fn fill_buf(&mut self) -> io::Result<&[u8]> {
                self.inner.fill_buf()
            }

            fn consume(&mut self, amount: usize) {
                self.inner.consume(amount);
            }
        }

        #[test]
        fn interrupted_frame_reads_are_retried() -> Result<()> {
            let mut input = Interrupting {
                inner: io::Cursor::new(b"abc".to_vec()),
                interrupted: false,
            };
            let mut output = Vec::new();
            body(&mut input, &mut output, Some(3))?;
            assert!(input.interrupted);
            assert_eq!(output, b"abc");
            Ok(())
        }

        struct FailedReply;

        impl Write for FailedReply {
            fn write(&mut self, _: &[u8]) -> io::Result<usize> {
                Err(io::Error::from_raw_os_error(libc::EBADF))
            }

            fn flush(&mut self) -> io::Result<()> {
                Ok(())
            }
        }

        #[test]
        fn failed_reply_uses_legacy_errno_diagnostic() {
            let error = reply(&mut FailedReply, b"ok\n").unwrap_err();
            assert!(error.to_string().starts_with("[Errno 9]"));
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
