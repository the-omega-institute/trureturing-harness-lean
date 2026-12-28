//! Read the complete Inspector directory before validating the member bindings.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// A ZIP64 locator addresses the end of the directory, even when a
// prefix precedes the archive. The record occupies the rest of the gap.
#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (offset + size == relative && length + 12 == available),
))]
fn valid_record(offset: u64, size: u64, relative: u64, length: u64, available: u64) -> bool {
    offset <= relative
        && size == relative - offset
        && length <= available
        && available - length == 12
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (cursor == end && (wide || entries <= 65535) && (!outer || entries == 3)),
))]
fn complete_directory(cursor: u64, end: u64, entries: u64, wide: bool, outer: bool) -> bool {
    cursor == end && (wide || entries <= 65535) && (!outer || entries == 3)
}

#[cfg_attr(verus_keep_ghost, verus_spec(next => ensures
    next.is_some() == (cursor + 46 + name + extra + comment <= end),
    next.is_some() ==> next.unwrap() == cursor + 46 + name + extra + comment,
    next.is_some() ==> cursor < next.unwrap() <= end,
))]
fn advance_header(cursor: u64, end: u64, name: u16, extra: u16, comment: u16) -> Option<u64> {
    let step = 46 + u64::from(name) + u64::from(extra) + u64::from(comment);
    if cursor <= end && step <= end - cursor {
        Some(cursor + step)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(start => ensures
    start.is_some() == (size + offset <= end),
    start.is_some() ==> start.unwrap() + size == end && start.unwrap() >= offset,
))]
fn directory_start(end: u64, size: u64, offset: u64) -> Option<u64> {
    if size <= end && end - size >= offset {
        Some(end - size)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures
    ok == (observed_start == start && !duplicates && observed_entries == entries),
))]
fn same_directory(
    start: u64,
    entries: u64,
    observed_start: u64,
    observed_entries: u64,
    duplicates: bool,
) -> bool {
    start == observed_start && !duplicates && observed_entries == entries
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::open;

#[cfg(not(verus_keep_ghost))]
pub(crate) mod native {
    use std::borrow::Borrow;
    use std::fs::File;
    use std::io::{self, Read, Seek, SeekFrom};
    use std::os::unix::fs::FileExt;
    use zip::ZipArchive;

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

    #[derive(Debug)]
    pub(crate) enum DirectoryError {
        MissingFooter,
        Split,
        Locator,
        MissingRecord,
        Record,
        Offset,
        Signature,
        Truncated,
        Count,
        Duplicate,
        Inconsistent,
    }

    impl std::fmt::Display for DirectoryError {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str(match self {
                Self::MissingFooter => "missing end of ZIP directory",
                Self::Split => "multi-disk ZIP64",
                Self::Locator => "invalid ZIP64 locator",
                Self::MissingRecord => "invalid ZIP64 record",
                Self::Record => "invalid ZIP64 record",
                Self::Offset => "invalid directory offset",
                Self::Signature => "invalid central directory entry",
                Self::Truncated => "truncated directory entry",
                Self::Count => "invalid member count",
                Self::Duplicate => "inconsistent Inspector directory",
                Self::Inconsistent => "inconsistent Inspector directory",
            })
        }
    }
    impl std::error::Error for DirectoryError {}

    struct Directory {
        footer: u64,
        comment: u16,
        wide: Option<u64>,
        start: u64,
        entries: u64,
    }

    // The pinned Python reader uses the byte extent of the last directory.
    // Use the directory rules of the paired publisher (5e906a41, #846).
    fn directory(file: &File, outer: bool) -> Result<Directory> {
        let len = file.metadata()?.len();
        let mut tail = vec![0; len.min(65535 + 22) as usize];
        let at = len - tail.len() as u64;
        file.read_exact_at(&mut tail, at)?;
        let magic = b"PK\x05\x06";
        let index = tail
            .len()
            .checked_sub(22)
            .filter(|&i| tail[i..].starts_with(magic) && tail.ends_with(&[0, 0]))
            .or_else(|| tail.windows(4).rposition(|w| w == magic))
            .filter(|&i| tail.len() - i >= 22)
            .ok_or(DirectoryError::MissingFooter)?;
        let record = &tail[index..index + 22];
        let footer = at + index as u64;
        let long = |b: &[u8], i| u32::from_le_bytes(b[i..i + 4].try_into().unwrap());
        let quad = |b: &[u8], i| u64::from_le_bytes(b[i..i + 8].try_into().unwrap());
        let mut locator = [0; 20];
        if footer >= 20 {
            file.read_exact_at(&mut locator, footer - 20)?;
        }
        let (wide, size, offset) = if locator.starts_with(b"PK\x06\x07") {
            if long(&locator, 4) != 0 || long(&locator, 16) > 1 {
                return Err(DirectoryError::Split.into());
            }
            let relative = quad(&locator, 8);
            let last = footer
                .checked_sub(76)
                .filter(|&p| p >= relative)
                .ok_or(DirectoryError::Locator)?;
            let mut wide = [0; 56];
            let mut location = relative;
            file.read_exact_at(&mut wide, location)?;
            if !wide.starts_with(b"PK\x06\x06") && relative != last {
                location = last;
                file.read_exact_at(&mut wide, location)?;
            }
            let size = quad(&wide, 40);
            let offset = quad(&wide, 48);
            if !wide.starts_with(b"PK\x06\x06") {
                return Err(DirectoryError::MissingRecord.into());
            }
            if !super::valid_record(
                offset,
                size,
                relative,
                quad(&wide, 4),
                footer - 20 - location,
            ) {
                return Err(DirectoryError::Record.into());
            }
            (Some(location), size, offset)
        } else {
            (
                None,
                u64::from(long(record, 12)),
                u64::from(long(record, 16)),
            )
        };
        let end = wide.unwrap_or(footer);
        let start = super::directory_start(end, size, offset).ok_or(DirectoryError::Offset)?;
        let mut cursor = start;
        let mut entries = 0;
        while cursor < end {
            if end - cursor < 46 {
                return Err(DirectoryError::Truncated.into());
            }
            let mut header = [0; 46];
            file.read_exact_at(&mut header, cursor)?;
            if !header.starts_with(b"PK\x01\x02") {
                return Err(DirectoryError::Signature.into());
            }
            let field = |i| u16::from_le_bytes([header[i], header[i + 1]]);
            cursor = super::advance_header(cursor, end, field(28), field(30), field(32))
                .ok_or(DirectoryError::Truncated)?;
            entries += 1;
        }
        if !super::complete_directory(cursor, end, entries, wide.is_some(), outer) {
            return Err(DirectoryError::Count.into());
        }
        // ZipFile slices the available comment bytes even for a short comment.
        let declared = u16::from_le_bytes([record[20], record[21]]);
        let comment = declared.min((tail.len() - index - 22) as u16);
        Ok(Directory {
            footer,
            comment,
            wide,
            start,
            entries,
        })
    }

    // zip 9.9 stops at the footer count and expects an exact comment length.
    // Adjust only its view. Keep the source file and its digests intact.
    pub(crate) struct Input<F> {
        file: F,
        position: u64,
        directory: Directory,
    }

    impl<F: Seek> Seek for Input<F> {
        fn seek(&mut self, from: SeekFrom) -> io::Result<u64> {
            self.position = self.file.seek(from)?;
            Ok(self.position)
        }
    }

    impl<F: Read> Read for Input<F> {
        fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
            let n = self.file.read(buf)?;
            let mut patch = |offset: u64, bytes: &[u8]| {
                for (i, &b) in bytes.iter().enumerate() {
                    if let Some(j) = (offset + i as u64).checked_sub(self.position) {
                        if let Some(byte) = buf[..n].get_mut(j as usize) {
                            *byte = b;
                        }
                    }
                }
            };
            let Directory {
                footer,
                wide,
                entries,
                ..
            } = self.directory;
            patch(footer + 20, &self.directory.comment.to_le_bytes());
            if let Some(at) = wide {
                patch(footer + 8, &[255; 4]);
                for field in [24, 32] {
                    patch(at + field, &entries.to_le_bytes());
                }
            } else {
                let [lo, hi] = (entries as u16).to_le_bytes();
                patch(footer + 4, &[0, 0, 0, 0, lo, hi, lo, hi]);
            }
            self.position += n as u64;
            Ok(n)
        }
    }

    pub(crate) fn open<F: Borrow<File> + Read + Seek>(
        mut file: F,
        outer: bool,
    ) -> Result<ZipArchive<Input<F>>> {
        let directory = directory(file.borrow(), outer)?;
        let (start, entries) = (directory.start, directory.entries);
        file.rewind()?;
        let zip = ZipArchive::new(Input {
            file,
            position: 0,
            directory,
        })?;
        if !super::same_directory(
            start,
            entries,
            zip.central_directory_start(),
            zip.len() as u64,
            zip.has_duplicate_names(),
        ) {
            return Err(
                if start == zip.central_directory_start() && zip.has_duplicate_names() {
                    DirectoryError::Duplicate
                } else {
                    DirectoryError::Inconsistent
                }
                .into(),
            );
        }
        Ok(zip)
    }
}
