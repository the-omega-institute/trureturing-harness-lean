//! Inspector writes one chunked statement, waits for its receipt and only then
//! starts the next statement. The final receipt closes the whole stream.
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

#[cfg_attr(verus_keep_ghost, verus_spec(reply => ensures
    (reply is Ok) == (line@ == "chunks\n".spec_bytes() || line@ == "done\n".spec_bytes()),
    reply == Ok::<bool, &str>(true) <==> line@ == "done\n".spec_bytes(),
))]
fn finished(line: &[u8]) -> Result<bool, &'static str> {
    use crate::publication_policy::equal_bytes;
    if equal_bytes(line, "done\n".as_bytes()) {
        Ok(true)
    } else if equal_bytes(line, "chunks\n".as_bytes()) {
        Ok(false)
    } else {
        Err("invalid or missing material frame length")
    }
}

#[cfg(verus_keep_ghost)]
verus! {
    // The specification interprets all digits as an unbounded integer.
    spec fn prefix(bytes: Seq<u8>, count: nat) -> Option<int>
        decreases count,
    {
        if count == 0 {
            Some(0)
        } else {
            let digit = bytes[count as int - 1] as int - 48;
            match prefix(bytes, (count - 1) as nat) {
                Some(previous) if 0 <= digit <= 9 => Some(previous * 10 + digit),
                _ => None,
            }
        }
    }
}

// Cap the accumulator at the first oversized value, but still validate the
// remaining digits. Never allocate a buffer from the advertised length.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    result is Ok ==> result->Ok_0 <= 65536 && (result->Ok_0 > 0 || has_data),
    if line.len() < 2 || line.len() > 32 || line@[line.len()-1] != 10 ||
        (line.len() > 2 && line@[0] == 48) {
        result == Err::<usize, &str>("invalid or missing material chunk length")
    } else {
        match prefix(line@,(line.len()-1) as nat) {
            None => result == Err::<usize, &str>("invalid or missing material chunk length"),
            Some(n) if n > 65536 => result == Err::<usize, &str>("material chunk exceeds writer buffer"),
            Some(n) if n == 0 && !has_data => result == Err::<usize, &str>("empty material frame"),
            Some(n) => result is Ok && result->Ok_0 as int == n,
        }
    },
))]
fn length(line: &[u8], has_data: bool) -> Result<usize, &'static str> {
    let invalid = "invalid or missing material chunk length";
    if line.len() < 2
        || line.len() > 32
        || line[line.len() - 1] != 10
        || (line.len() > 2 && line[0] == 48)
    {
        return Err(invalid);
    }
    let mut i = 0;
    let mut parsed = Some(0usize);
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant 2 <= line.len() <= 32, i < line.len(),
            line@[line.len()-1] == 10, line.len() == 2 || line@[0] != 48,
            (parsed is Some) == (prefix(line@, i as nat) is Some),
            parsed is Some ==> parsed->Some_0 <= 65537,
            parsed is Some ==> parsed->Some_0 as int ==
                if prefix(line@, i as nat)->Some_0 <= 65536 {
                    prefix(line@, i as nat)->Some_0
                } else { 65537int },
        decreases line.len() - i,
    ))]
    while i < line.len() - 1 {
        let byte = line[i];
        parsed = match parsed {
            Some(value) if 48 <= byte && byte <= 57 => {
                let n = value * 10 + (byte - 48) as usize;
                Some(if n <= 65536 { n } else { 65537 })
            }
            _ => None,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            reveal_with_fuel(prefix, 2);
            assert((i+1)-1 == i);
        }
        i += 1;
    }
    match parsed {
        None => Err(invalid),
        Some(n) if n > 65536 => Err("material chunk exceeds writer buffer"),
        Some(0) if !has_data => Err("empty material frame"),
        Some(n) => Ok(n),
    }
}

// A finalization failure takes precedence even if the frame was truncated.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result is Ok) == (frame is Ok && closed is Ok),
    closed is Err ==> result == closed,
    closed is Ok ==> result == frame,
))]
fn ready<E>(frame: Result<(), E>, closed: Result<(), E>) -> Result<(), E> {
    match closed {
        Err(error) => Err(error),
        Ok(()) => frame,
    }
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
        ffi::OsStr,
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

    fn body(input: &mut impl BufRead, out: &mut impl Write) -> Result<()> {
        let mut data = [0u8; 65536];
        let mut any = false;
        let mut line = Vec::with_capacity(32);
        loop {
            line.clear();
            input.by_ref().take(32).read_until(b'\n', &mut line)?;
            let n = length(&line, any)?;
            if n == 0 {
                return Ok(());
            }
            if let Err(error) = input.read_exact(&mut data[..n]) {
                if error.kind() == io::ErrorKind::UnexpectedEof {
                    return Err("truncated material frame".into());
                }
                return Err(error.into());
            }
            out.write_all(&data[..n])?;
            any = true;
        }
    }

    fn close_file(file: File) -> io::Result<()> {
        use std::os::fd::IntoRawFd;
        // SAFETY: consume the sole owner and close exactly once. The descriptor
        // may have been reused by the time a close error reaches this caller.
        unsafe { rustix::io::try_close(file.into_raw_fd()) }.map_err(Into::into)
    }

    // StdoutLock can hide EBADF. A lost acknowledgement must stop the writer.
    struct Replies<'a>(BorrowedFd<'a>);

    impl Write for Replies<'_> {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            rustix::io::write(self.0, bytes).map_err(Into::into)
        }
        fn flush(&mut self) -> io::Result<()> {
            Ok(())
        }
    }

    fn reply(output: &mut impl Write, line: &[u8]) -> io::Result<()> {
        output.write_all(line)?;
        output.flush()
    }

    fn stream(
        input: &mut impl BufRead,
        output: &mut impl Write,
        spool: &Path,
        mut close: impl FnMut(File) -> io::Result<()>,
    ) -> Result<()> {
        use crate::report_shard_verify::runtime::io_message;
        fs::create_dir_all(spool).map_err(|e| io_message(&e, spool))?;
        let mut line = Vec::with_capacity(7);
        for index in 0u64.. {
            line.clear();
            input.by_ref().take(7).read_until(b'\n', &mut line)?;
            if finished(&line)? {
                reply(output, b"done\n")?;
                return Ok(());
            }
            let dest = spool.join(format!("{index}.statement.gz"));
            let tmp = spool.join(format!("{index}.statement.gz.tmp"));
            // A failed exclusive open confers no ownership of the temporary path.
            let raw = File::create_new(&tmp).map_err(|e| io_message(&e, &tmp))?;
            let result = (|| -> Result<()> {
                let mut writer = GzBuilder::new()
                    .mtime(0)
                    .operating_system(255)
                    .write(raw, Compression::new(6));
                let frame = body(input, &mut writer);
                let closed = writer.finish().and_then(&mut close).map_err(Into::into);
                ready(frame, closed)?;
                fs::rename(&tmp, &dest)
                    .map_err(|e| format!("{} -> '{}'", io_message(&e, &tmp), dest.display()))?;
                Ok(())
            })();
            if let Err(error) = result {
                if let Err(cleanup) = fs::remove_file(&tmp) {
                    if cleanup.kind() != io::ErrorKind::NotFound {
                        return Err(format!(
                            "{error} (cleanup failed: {})",
                            io_message(&cleanup, &tmp)
                        )
                        .into());
                    }
                }
                return Err(error);
            }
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

    pub(crate) fn run(spool: &OsStr) -> ExitCode {
        let stdin = io::stdin();
        if directory_input(&stdin) {
            eprintln!("lean-report-materials: <stdin> is a directory, cannot continue");
            return ExitCode::FAILURE;
        }
        let stdout = io::stdout().lock();
        let result = crate::observer_io::catch_file_limit().and_then(|()| {
            stream(
                &mut stdin.lock(),
                &mut Replies(stdout.as_fd()),
                &spool_path(spool),
                close_file,
            )
        });
        match result {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                if let Some(io) = error.downcast_ref::<io::Error>() {
                    eprintln!(
                        "lean-report-materials: {}",
                        crate::report_shard_verify::runtime::io_detail(io)
                    );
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
        use crate::module_promotion::runtime::Scratch;

        #[test]
        fn chunks_are_bounded_and_canonical() {
            let mut out = Vec::new();
            let mut payload = b"65536\n".to_vec();
            payload.extend((0..65536).map(|i| i as u8));
            payload.extend_from_slice(b"1\n\xff0\ndone\n");
            let mut input = payload.as_slice();
            body(&mut input, &mut out).unwrap();
            assert_eq!(&out[..65536], &payload[6..65542]);
            assert_eq!(&out[65536..], b"\xff");
            assert_eq!(input, b"done\n");
            for bad in [
                "",
                "\n",
                "01\n",
                "00\n",
                "1\r\n",
                "-1\n",
                "0",
                "1",
                "1x\n",
                "65537\n",
                "18446744073709551617\n",
                "99999999999999999999999999999999\n",
            ] {
                assert!(length(bad.as_bytes(), true).is_err(), "{bad:?}");
            }
            assert!(length(b"0\n", false).is_err());
            assert_eq!(length(b"0\n", true).unwrap(), 0);
        }

        #[test]
        fn interrupted_reads_resume_at_the_same_byte() {
            struct Input<'a>(&'a [u8], bool);
            impl Read for Input<'_> {
                fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
                    self.1 = !self.1;
                    if self.1 {
                        return Err(io::ErrorKind::Interrupted.into());
                    }
                    self.0.read(buf)
                }
            }
            let mut input = io::BufReader::with_capacity(1, Input(b"3\nabc0\n", false));
            let mut out = Vec::new();
            body(&mut input, &mut out).unwrap();
            assert_eq!(out, b"abc");
        }

        #[test]
        fn only_complete_statements_can_replace_existing_material() {
            let dir = Scratch::named(&std::env::temp_dir(), "materials-reject").unwrap();
            let tmp = dir.0.join("0.statement.gz.tmp");
            let dest = dir.0.join("0.statement.gz");
            fs::write(&dest, b"prior").unwrap();
            let mut out = Vec::new();
            for bad in [
                "",
                "done",
                "chunks",
                "4\ndata",
                "chunks\n0\n",
                "chunks\n2\nx",
                "chunks\n1\nx",
                "chunks\n65537\n",
            ] {
                assert!(
                    stream(&mut bad.as_bytes(), &mut out, &dir.0, close_file).is_err(),
                    "{bad:?}"
                );
                assert!(out.is_empty());
                assert!(!tmp.exists());
                assert_eq!(fs::read(&dest).unwrap(), b"prior");
            }
            let good = &b"chunks\n3\nabc0\ndone\n"[..];
            for mut frame in [good, &b"chunks\n3\nab"[..]] {
                let error = stream(&mut frame, &mut out, &dir.0, |file| {
                    close_file(file)?;
                    Err(io::Error::other("close error"))
                })
                .unwrap_err();
                assert_eq!(error.to_string(), "close error");
                assert!(out.is_empty());
                assert!(!tmp.exists());
                assert_eq!(fs::read(&dest).unwrap(), b"prior");
            }
            let error = stream(&mut &good[..], &mut out, &dir.0, |file| {
                close_file(file)?;
                fs::remove_file(&tmp)?;
                fs::create_dir(&tmp)?;
                Err(io::Error::other("close error"))
            })
            .unwrap_err();
            assert!(
                error
                    .to_string()
                    .starts_with("close error (cleanup failed: ")
            );
            assert!(out.is_empty());
            assert_eq!(fs::read(&dest).unwrap(), b"prior");
            fs::remove_dir(&tmp).unwrap();
            fs::write(&tmp, b"other writer").unwrap();
            assert!(stream(&mut &good[..], &mut out, &dir.0, close_file).is_err());
            assert_eq!(fs::read(&tmp).unwrap(), b"other writer");
            assert_eq!(fs::read(&dest).unwrap(), b"prior");
            fs::remove_file(&tmp).unwrap();
            fs::remove_file(&dest).unwrap();
            fs::create_dir(&dest).unwrap();
            assert!(stream(&mut &good[..], &mut out, &dir.0, close_file).is_err());
            assert!(dest.is_dir());
            assert!(!tmp.exists());
            assert!(out.is_empty());
            fs::remove_dir(&dest).unwrap();
            stream(&mut &good[..], &mut out, &dir.0, close_file).unwrap();
            assert_eq!(out, b"ok\ndone\n");
            assert_eq!(
                &fs::read(&dest).unwrap()[..10],
                b"\x1f\x8b\x08\0\0\0\0\0\0\xff"
            );
        }

        #[test]
        fn path_bytes_and_zero_declarations() {
            for (path, expected) in [("//p///q/.", "//p/q"), ("///p/../x", "/p/../x")] {
                assert_eq!(
                    spool_path(OsStr::new(path)).as_os_str(),
                    OsStr::new(expected)
                );
            }
            let dir = Scratch::named(&std::env::temp_dir(), "materials-empty").unwrap();
            // Some filesystems reject invalid UTF-8 names. Verify the path
            // conversion independently of the filesystem's encoding rules.
            let raw = OsStr::from_bytes(b"./x//\xfa");
            assert_eq!(spool_path(raw).as_os_str().as_bytes(), b"x/\xfa");
            let file = dir.0.join("file");
            fs::write(&file, b"prior").unwrap();
            let mut input = &b"done\n"[..];
            let err = stream(
                &mut input,
                &mut Vec::new(),
                &spool_path(file.join(".").as_os_str()),
                close_file,
            )
            .unwrap_err();
            assert!(
                err.to_string()
                    .starts_with(&format!("[Errno {}]", libc::EEXIST))
            );
            assert_eq!(input, b"done\n");
            let spool = dir.0.join("空");
            let mut out = Vec::new();
            stream(
                &mut &b"done\n"[..],
                &mut out,
                &spool_path(spool.as_os_str()),
                close_file,
            )
            .unwrap();
            assert_eq!(out, b"done\n");
            assert_eq!(fs::read_dir(spool).unwrap().count(), 0);
        }

        #[test]
        fn acknowledgements_handle_short_writes_and_stop_on_a_broken_pipe() {
            #[derive(Default)]
            struct Pipe {
                calls: usize,
                bytes: Vec<u8>,
            }
            impl Write for Pipe {
                fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
                    self.calls += 1;
                    if self.calls == 1 {
                        return Err(io::ErrorKind::Interrupted.into());
                    }
                    self.bytes.push(bytes[0]);
                    Ok(1)
                }
                fn flush(&mut self) -> io::Result<()> {
                    Err(io::ErrorKind::BrokenPipe.into())
                }
            }
            let dir = Scratch::named(&std::env::temp_dir(), "materials-reply").unwrap();
            let mut input = &b"chunks\n1\na0\nchunks\n1\nb0\ndone\n"[..];
            let mut output = Pipe::default();
            let err = stream(&mut input, &mut output, &dir.0, close_file).unwrap_err();
            assert_eq!(
                err.downcast_ref::<io::Error>().unwrap().kind(),
                io::ErrorKind::BrokenPipe
            );
            assert_eq!(output.bytes, b"ok\n");
            assert_eq!(input, b"chunks\n1\nb0\ndone\n");
            assert!(dir.0.join("0.statement.gz").is_file());
            assert!(!dir.0.join("1.statement.gz").exists());
        }
    }
}
