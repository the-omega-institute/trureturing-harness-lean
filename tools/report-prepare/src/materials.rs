//! Preserve the selected Inspector's compressed material streams in sorted order.
#![cfg(not(verus_keep_ghost))]
use crate::policy::{self, Material};
use crate::receipt::Result;
use rawzip::{CompressionMethod, DataDescriptorOutput, ZipArchive, ZipArchiveWriter};
use std::collections::BTreeMap;
use std::fs::File;
use std::io::{self, Read, Seek, SeekFrom, Write};

struct Entry {
    offset: u64,
    compressed: u64,
    crc: u32,
    size: u64,
}

pub(super) struct Spool {
    file: File,
    entries: BTreeMap<String, Entry>,
}
impl Spool {
    pub fn new(dir: &std::path::Path) -> Result<Self> {
        Ok(Self {
            file: tempfile::tempfile_in(dir)?,
            entries: BTreeMap::new(),
        })
    }
    pub fn add(&mut self, file: File) -> Result<()> {
        let mut directory = vec![0; rawzip::MAX_CENTRAL_DIRECTORY_RECORD_SIZE];
        let mut local = vec![0; rawzip::MAX_CENTRAL_DIRECTORY_RECORD_SIZE];
        let archive = ZipArchive::from_file(file, &mut directory)?;
        let mut it = archive.entries(&mut directory);
        let mut count = 0;
        while let Some(info) = it.next_entry()? {
            count += 1;
            let name = std::str::from_utf8(info.file_path().as_bytes())?;
            if !name
                .strip_prefix("sha256/")
                .is_some_and(|s| policy::lower_hex(s.as_bytes(), 64))
                || info.flags().is_encrypted()
                || info.compression_method() != CompressionMethod::DEFLATE
            {
                return Err("expected a plain deflated statement material".into());
            }
            let crc = info.crc32();
            let size = info.uncompressed_size_hint();
            let prev = self.entries.get(name).map(|e| (e.crc, e.size));
            match policy::material(prev, crc, size) {
                Material::Reject => return Err("statement material address collision".into()),
                Material::Reuse => continue,
                Material::Copy => (),
            }
            let entry = archive.get_entry(info.wayfinder())?;
            let header = entry.local_header(&mut local)?;
            if header.file_path().as_bytes() != name.as_bytes()
                || header.flags().is_encrypted()
                || header.compression_method() != CompressionMethod::DEFLATE
            {
                return Err("inconsistent local material header".into());
            }
            let offset = self.file.stream_position()?;
            let compressed = io::copy(&mut entry.reader(), &mut self.file)?;
            if compressed != info.compressed_size_hint() {
                return Err("truncated statement material".into());
            }
            self.entries.insert(
                name.into(),
                Entry {
                    offset,
                    compressed,
                    crc,
                    size,
                },
            );
        }
        if count != archive.entries_hint() {
            return Err("incomplete material directory".into());
        }
        Ok(())
    }
    pub fn finish(mut self, file: File) -> Result<()> {
        let mut zip = ZipArchiveWriter::new(io::BufWriter::new(file));
        for (name, e) in self.entries {
            self.file.seek(SeekFrom::Start(e.offset))?;
            let (mut dest, _) = zip
                .new_file(name.as_str())
                .last_modified(rawzip::time::UtcDateTime::from_unix(315532800))
                .compression_method(CompressionMethod::DEFLATE)
                .unix_permissions(0o100644)
                .start()?;
            if io::copy(&mut (&mut self.file).take(e.compressed), &mut dest)? != e.compressed {
                return Err("truncated private material spool".into());
            }
            dest.finish(DataDescriptorOutput::new(e.crc, e.size))?;
        }
        zip.finish()?.flush()?;
        Ok(())
    }
}
