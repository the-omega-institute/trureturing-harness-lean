//! The Inspector uses seekable Python ZipFile output, including ZIP64 local
//! headers chosen before compression. No data descriptors or extra timestamps.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (count > 65535 || bytes > 2147483647 || offset > 2147483647)
))]
fn large_directory(count: u64, bytes: u64, offset: u64) -> bool {
    count > 65535 || bytes > 2147483647 || offset > 2147483647
}

// Smallest integral size whose 105% exceeds the signed ZIP limit.
#[cfg_attr(verus_keep_ghost, verus_spec(wide => ensures
    wide == (if stored { size >= 2147483647 } else { size as int * 105 > 214748364700 })
))]
fn large_member(size: u64, stored: bool) -> bool {
    if stored {
        size >= 2147483647
    } else {
        size > 2045222520
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use runtime::*;

#[cfg(not(verus_keep_ghost))]
mod runtime {
    use flate2::{Compression, Crc, write::DeflateEncoder};
    use sha2::{Digest, Sha256};
    use std::fs::File;
    use std::io::{self, Read, Seek, SeekFrom, Write};
    use std::path::Path;

    const LIMIT: u64 = 0x7fff_ffff;
    const ZIP64: u16 = 45;
    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    // All member names here are fixed ASCII paths or lowercase digest strings.
    struct Entry {
        name: String,
        offset: u64,
        method: u16,
        crc: u32,
        compressed: u64,
        size: u64,
        wide: bool,
    }

    impl Entry {
        fn header(&self, out: &mut File, central: bool) -> io::Result<()> {
            let sizes = if central {
                self.size.max(self.compressed) > LIMIT
            } else {
                self.wide
            };
            let offset = central && self.offset > LIMIT;
            let version: u16 = if self.wide || offset { ZIP64 } else { 20 };
            let extra: u16 = if sizes || offset {
                4 + 16 * u16::from(sizes) + 8 * u16::from(offset)
            } else {
                0
            };
            let mut buf = Vec::with_capacity(80 + self.name.len());
            if central {
                buf.extend(b"PK\x01\x02");
                buf.extend((version | 3 << 8).to_le_bytes());
            } else {
                buf.extend(b"PK\x03\x04");
            }
            for field in [version, 0, self.method, 0, 33] {
                buf.extend(field.to_le_bytes());
            }
            buf.extend(self.crc.to_le_bytes());
            for size in [self.compressed, self.size] {
                buf.extend(if sizes { u32::MAX } else { size as u32 }.to_le_bytes());
            }
            buf.extend((self.name.len() as u16).to_le_bytes());
            buf.extend(extra.to_le_bytes());
            if central {
                buf.extend([0; 6]);
                buf.extend((0o100644_u32 << 16).to_le_bytes());
                buf.extend(if offset { u32::MAX } else { self.offset as u32 }.to_le_bytes());
            }
            buf.extend(self.name.as_bytes());
            if extra != 0 {
                buf.extend(1u16.to_le_bytes());
                buf.extend((extra - 4).to_le_bytes());
                if sizes {
                    buf.extend(self.size.to_le_bytes());
                    buf.extend(self.compressed.to_le_bytes());
                }
                if offset {
                    buf.extend(self.offset.to_le_bytes());
                }
            }
            out.write_all(&buf)
        }
    }

    pub(crate) struct Writer {
        file: File,
        entries: Vec<Entry>,
    }
    impl Writer {
        pub(crate) fn new(path: &Path) -> Result<Self> {
            Ok(Self {
                file: File::create(path)?,
                entries: Vec::new(),
            })
        }
        fn begin(&mut self, name: &str, size: u64, method: u16) -> Result<Entry> {
            // ZipFile.open estimates the deflate bound even for stored files,
            // but zip_files passes a size of zero unless force_zip64 is set.
            let wide = super::large_member(size, method == 0);
            let entry = Entry {
                name: name.to_owned(),
                offset: self.file.stream_position()?,
                method,
                size: 0,
                compressed: 0,
                crc: 0,
                wide,
            };
            entry.header(&mut self.file, false)?;
            Ok(entry)
        }
        fn end(&mut self, mut entry: Entry, start: u64, size: u64, crc: Crc) -> Result<()> {
            let end = self.file.stream_position()?;
            entry.size = size;
            entry.crc = crc.sum();
            entry.compressed = end - start;
            if !entry.wide && size.max(entry.compressed) > LIMIT {
                return Err("File size too large, try using force_zip64".into());
            }
            self.file.seek(SeekFrom::Start(entry.offset))?;
            entry.header(&mut self.file, false)?;
            self.file.seek(SeekFrom::Start(end))?;
            self.entries.push(entry);
            Ok(())
        }
        pub(crate) fn store(&mut self, name: &str, path: &Path) -> Result<()> {
            let mut source = File::open(path)?;
            let entry = self.begin(name, source.metadata()?.len(), 0)?;
            let start = self.file.stream_position()?;
            let (size, crc) = copy(&mut source, &mut self.file, None)?;
            self.end(entry, start, size, crc)
        }
        pub(crate) fn deflate(
            &mut self,
            name: &str,
            size: u64,
            source: &mut impl Read,
        ) -> Result<String> {
            let entry = self.begin(name, size, 8)?;
            let start = self.file.stream_position()?;
            let mut digest = Sha256::new_with_prefix(b"trureturing:statement:v1\0");
            let mut out = DeflateEncoder::new(&mut self.file, Compression::new(6));
            let (size, crc) = copy(source, &mut out, Some(&mut digest))?;
            out.finish()?;
            self.end(entry, start, size, crc)?;
            Ok(format!("{:x}", digest.finalize()))
        }
        pub(crate) fn finish(mut self) -> Result<()> {
            let file = &mut self.file;
            let offset = file.stream_position()?;
            for entry in &self.entries {
                entry.header(file, true)?;
            }
            let count = self.entries.len() as u64;
            let end = file.stream_position()?;
            let size = end - offset;
            if super::large_directory(count, size, offset) {
                file.write_all(b"PK\x06\x06")?;
                file.write_all(&44u64.to_le_bytes())?;
                file.write_all(&ZIP64.to_le_bytes())?;
                file.write_all(&ZIP64.to_le_bytes())?;
                file.write_all(&[0; 8])?;
                for n in [count, count, size, offset] {
                    file.write_all(&n.to_le_bytes())?;
                }
                file.write_all(b"PK\x06\x07")?;
                file.write_all(&[0; 4])?;
                file.write_all(&end.to_le_bytes())?;
                file.write_all(&1u32.to_le_bytes())?;
            }
            file.write_all(b"PK\x05\x06")?;
            file.write_all(&[0; 4])?;
            for _ in 0..2 {
                file.write_all(&u16::try_from(count).unwrap_or(u16::MAX).to_le_bytes())?;
            }
            for n in [size, offset] {
                file.write_all(&u32::try_from(n).unwrap_or(u32::MAX).to_le_bytes())?;
            }
            file.write_all(&[0; 2])?;
            crate::observer_io::close_file(self.file)?;
            Ok(())
        }
    }

    fn copy(
        source: &mut impl Read,
        dest: &mut impl Write,
        mut hash: Option<&mut Sha256>,
    ) -> io::Result<(u64, Crc)> {
        let mut size = 0;
        let mut crc = Crc::new();
        let mut buf = vec![0; 65536];
        loop {
            let n = source.read(&mut buf)?;
            if n == 0 {
                return Ok((size, crc));
            }
            let data = &buf[..n];
            crc.update(data);
            if let Some(digest) = &mut hash {
                digest.update(data);
            }
            dest.write_all(data)?;
            size += n as u64;
        }
    }
}

#[cfg(test)]
pub(crate) fn archive(files: &[(&str, &[u8])], method: rawzip::CompressionMethod) -> Vec<u8> {
    use rawzip::CompressionMethod;
    use std::io::Write;
    let mut zip = rawzip::ZipArchiveWriter::new(Vec::new());
    for &(name, bytes) in files {
        let (mut entry, config) = zip
            .new_file(name)
            .compression_method(method)
            .start()
            .unwrap();
        let descriptor = if method == CompressionMethod::DEFLATE {
            let encoder =
                flate2::write::DeflateEncoder::new(&mut entry, flate2::Compression::default());
            let mut writer = config.wrap(encoder);
            writer.write_all(bytes).unwrap();
            let (encoder, descriptor) = writer.finish().unwrap();
            encoder.finish().unwrap();
            descriptor
        } else {
            let mut writer = config.wrap(&mut entry);
            writer.write_all(bytes).unwrap();
            writer.finish().unwrap().1
        };
        entry.finish(descriptor).unwrap();
    }
    zip.finish().unwrap()
}
