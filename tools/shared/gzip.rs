//! Deterministic gzip streams for worker archives and cached Report facts.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(xfl => ensures
    xfl == (if level == 1u8 { Some(4u8) } else if level == 9u8 { Some(2u8) } else { None }),
))]
fn extra_flags(level: u8) -> Option<u8> {
    match level {
        1 => Some(4),
        9 => Some(2),
        _ => None,
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::Encoder;

// Preserve the DEFLATE block selection of the installed CPython's zlib.
#[cfg(not(verus_keep_ghost))]
mod native {
    use flate2::Crc;
    use libc::{c_char, c_int, c_uint, c_ulong, c_void};
    use std::io::{self, Write};

    #[repr(C)]
    struct Stream {
        next_in: *const u8,
        avail_in: c_uint,
        total_in: c_ulong,
        next_out: *mut u8,
        avail_out: c_uint,
        total_out: c_ulong,
        msg: *const c_char,
        state: *mut c_void,
        zalloc: Option<unsafe extern "C" fn(*mut c_void, c_uint, c_uint) -> *mut c_void>,
        zfree: Option<unsafe extern "C" fn(*mut c_void, *mut c_void)>,
        opaque: *mut c_void,
        data_type: c_int,
        adler: c_ulong,
        reserved: c_ulong,
    }

    #[link(name = "z")]
    unsafe extern "C" {
        fn zlibVersion() -> *const c_char;
        fn deflateInit2_(
            stream: *mut Stream,
            level: c_int,
            method: c_int,
            bits: c_int,
            mem: c_int,
            strategy: c_int,
            version: *const c_char,
            size: c_int,
        ) -> c_int;
        fn deflate(stream: *mut Stream, flush: c_int) -> c_int;
        fn deflateEnd(stream: *mut Stream) -> c_int;
    }

    pub(crate) struct Encoder<W> {
        stream: Box<Stream>,
        buffer: Vec<u8>,
        output: W,
        crc: Crc,
        pub(crate) position: u64,
    }

    impl<W: Write> Encoder<W> {
        pub(crate) fn new(mut output: W, level: u8) -> io::Result<Self> {
            // Empty filename, zero timestamp and unknown OS match gzip.GzipFile.
            let xfl = super::extra_flags(level).ok_or_else(|| {
                io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "invalid gzip compression level",
                )
            })?;
            output.write_all(&[0x1f, 0x8b, 8, 0, 0, 0, 0, 0, xfl, 255])?;
            // SAFETY: z_stream uses nullable pointers, optional callbacks and
            // integers. A zeroed stream requests zlib's default allocator.
            // The Box keeps its address stable through deflateEnd.
            let mut stream: Box<Stream> = Box::new(unsafe { std::mem::zeroed() });
            let status = unsafe {
                deflateInit2_(
                    &mut *stream,
                    c_int::from(level),
                    8,
                    -15,
                    8,
                    0,
                    zlibVersion(),
                    std::mem::size_of::<Stream>() as c_int,
                )
            };
            if status != 0 {
                return Err(io::Error::other(format!(
                    "zlib initialization failed ({status})"
                )));
            }
            Ok(Self {
                stream,
                buffer: vec![0; 65536],
                output,
                crc: Crc::new(),
                position: 0,
            })
        }

        fn compress(&mut self, input: &[u8], finish: bool) -> io::Result<()> {
            let stream = &mut *self.stream;
            stream.next_in = input.as_ptr();
            stream.avail_in = input.len() as c_uint;
            loop {
                stream.next_out = self.buffer.as_mut_ptr();
                stream.avail_out = self.buffer.len() as c_uint;
                // SAFETY: both slices are live for this call. The input is
                // bounded by Write::write and Z_FINISH supplies no input.
                let status = unsafe { deflate(stream, if finish { 4 } else { 0 }) };
                if status != 0 && status != 1 {
                    return Err(io::Error::other(format!(
                        "zlib compression failed ({status})"
                    )));
                }
                self.output
                    .write_all(&self.buffer[..self.buffer.len() - stream.avail_out as usize])?;
                if status == 1 || (!finish && stream.avail_in == 0) {
                    return Ok(());
                }
            }
        }

        pub(crate) fn finish(mut self) -> io::Result<()> {
            self.compress(&[], true)?;
            self.output.write_all(&self.crc.sum().to_le_bytes())?;
            self.output
                .write_all(&(self.position as u32).to_le_bytes())?;
            self.output.flush()
        }
    }

    impl<W: Write> Write for Encoder<W> {
        fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
            let input = &bytes[..bytes.len().min(c_uint::MAX as usize)];
            if !input.is_empty() {
                self.compress(input, false)?;
                self.crc.update(input);
                self.position += input.len() as u64;
            }
            Ok(input.len())
        }

        fn flush(&mut self) -> io::Result<()> {
            self.output.flush()
        }
    }

    impl<W> Drop for Encoder<W> {
        fn drop(&mut self) {
            // SAFETY: only successfully initialized streams reach Drop.
            unsafe {
                deflateEnd(&mut *self.stream);
            }
        }
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::Encoder;
    use sha2::{Digest, Sha256};
    use std::io::Write;

    #[test]
    fn streamed_facts_and_packages_match_single_write_gzip_file() -> std::io::Result<()> {
        for (level, expected) in [
            (
                1,
                "b547e0b586383844a6de711eeec1e42c7848fc43c588e6ee6438a6d49ef66c38",
            ),
            (
                9,
                "472517c7d6c2fad87f29adfe312679a22d89c2c9fbd5dd64c735818b1e708cc0",
            ),
        ] {
            let mut output = Vec::new();
            let mut stream = Encoder::new(&mut output, level)?;
            for i in 0..5000 {
                writeln!(stream, r#"{{"module":"A.{i}","key":"{:064x}"}}"#, i % 137)?;
            }
            stream.finish()?;
            assert_eq!(format!("{:x}", Sha256::digest(output)), expected);
        }
        Ok(())
    }
    #[test]
    fn unsupported_level_leaves_the_destination_unchanged() {
        let mut output = Vec::new();
        assert!(Encoder::new(&mut output, 6).is_err());
        assert!(output.is_empty());
    }
}
