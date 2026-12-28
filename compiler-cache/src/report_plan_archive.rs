//! Authenticate the compiler plan in a run-scoped module-plan artifact.
use crate::publication_policy::equal_bytes;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, string::StringSliceAdditionalSpecFns};

// The producer subtree travels with the plan. Keep the first plan handle
// and reject any other member outside that subtree, including a second plan.
#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures ({
    let prefix = "compiler-producer/".spec_bytes();
    if name@.len() >= prefix.len() && name@.subrange(0, prefix.len() as int) == prefix {
        result == Ok::<Option<T>, ()>(previous)
    } else if previous is None && name@ == "module-plan.json".spec_bytes() {
        result == Ok::<Option<T>, ()>(Some(entry))
    } else {
        result is Err
    }
})))]
fn member<T>(previous: Option<T>, name: &[u8], entry: T) -> Result<Option<T>, ()> {
    let prefix = "compiler-producer/".as_bytes();
    if name.len() >= prefix.len() && equal_bytes(&name[0..prefix.len()], prefix) {
        Ok(previous)
    } else if previous.is_none() && equal_bytes(name, "module-plan.json".as_bytes()) {
        Ok(Some(entry))
    } else {
        Err(())
    }
}

// A spare byte lets the inflater finish at the exact declared size. An
// overlong stream cannot cause a second allocation or reach the JSON reader.
#[cfg_attr(verus_keep_ghost, verus_spec(limit => ensures
    (limit is Some) == (local@ == "module-plan.json".spec_bytes()
        && !encrypted && consistent && 0 < size <= 134217728),
    limit is Some ==> limit->Some_0 == size + 1,
))]
fn capacity(local: &[u8], encrypted: bool, consistent: bool, size: u64) -> Option<usize> {
    if !encrypted
        && consistent
        && size > 0
        && size <= 128 * 1024 * 1024
        && equal_bytes(local, "module-plan.json".as_bytes())
    {
        Some(size as usize + 1)
    } else {
        None
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result => ensures
    (result is Ok) == (ended && consumed == compressed && actual == expected && crc == claimed),
))]
fn verify_stream(
    ended: bool,
    consumed: u64,
    compressed: usize,
    actual: usize,
    expected: u64,
    crc: u32,
    claimed: u32,
) -> Result<(), &'static str> {
    if ended && consumed == compressed as u64 && actual as u64 == expected && crc == claimed {
        Ok(())
    } else {
        Err("invalid compiler plan stream, length or CRC")
    }
}

enum Decision<T> {
    BadDigest,
    InvalidSource,
    Plan(T),
}

// SHA-256, ZIP and JSON decoding and the installed source reader supply the
// observations. Only an explicit true response authorizes the decoded object.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires decode_plan.requires(()), forall|p: &T| #[trigger] check.requires((source, p)),
    ensures
        digest@ != measured@ ==> result == Ok::<Decision<T>, E>(Decision::BadDigest),
        match result {
            Ok(Decision::BadDigest) => digest@ != measured@,
            Ok(Decision::Plan(plan)) => decode_plan.ensures((), Ok::<T, E>(plan))
                && check.ensures((source, &plan), Ok::<Option<bool>, E>(Some(true))),
            Ok(Decision::InvalidSource) => exists|plan: T, answer: Option<bool>|
                decode_plan.ensures((), Ok::<T, E>(plan))
                && #[trigger] check.ensures((source, &plan), Ok::<Option<bool>, E>(answer))
                && answer != Some(true),
            Err(error) => decode_plan.ensures((), Err::<T, E>(error))
                || exists|plan: T| #[trigger] decode_plan.ensures((), Ok::<T, E>(plan))
                    && check.ensures((source, &plan), Err::<Option<bool>, E>(error)),
        },
))]
fn authenticate<T, E, F, C>(
    source: &str,
    digest: &[u8],
    measured: &[u8],
    decode_plan: F,
    check: C,
) -> Result<Decision<T>, E>
where
    F: FnOnce() -> Result<T, E>,
    C: FnOnce(&str, &T) -> Result<Option<bool>, E>,
{
    if !equal_bytes(digest, measured) {
        return Ok(Decision::BadDigest);
    }
    let plan = decode_plan()?;
    let answer = check(source, &plan)?;
    if answer == Some(true) {
        Ok(Decision::Plan(plan))
    } else {
        Ok(Decision::InvalidSource)
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) mod runtime {
    use super::*;
    use crate::compiler_pin::runtime::PinResult;
    use crate::report_pin::runtime::ReportReads;
    use crate::sparse_manifest::runtime::decode;
    use flate2::{Decompress, FlushDecompress, Status};
    use rawzip::{CompressionMethod, ZipArchive};
    use serde_json::{Value, json};
    use sha2::{Digest, Sha256};

    fn unpack(raw: &[u8]) -> PinResult<Value> {
        let archive = ZipArchive::from_slice(raw)?;
        let mut entries = archive.entries();
        let mut plan = None;
        while let Some(entry) = entries.next_entry()? {
            plan = member(plan, entry.file_path().as_bytes(), entry)
                .map_err(|()| "unexpected or duplicate compiler plan archive member")?;
        }
        let entry = plan.ok_or("missing module-plan.json")?;
        let file = archive.get_entry(entry.wayfinder())?;
        let local = file.local_header();
        let method = entry.compression_method();
        let size = entry.uncompressed_size_hint();
        let limit = capacity(
            local.file_path().as_bytes(),
            [entry.flags(), local.flags()]
                .iter()
                .any(|flags| flags.is_encrypted() || flags.has_strong_encryption()),
            method == local.compression_method(),
            size,
        )
        .ok_or("invalid compiler plan member")?;

        let data = file.data();
        let mut inflated = Vec::new();
        let (bytes, ended, consumed) = match method {
            CompressionMethod::STORE => (data, true, data.len() as u64),
            CompressionMethod::DEFLATE => {
                inflated.try_reserve_exact(limit)?;
                let mut decoder = Decompress::new(false);
                let state = decoder.decompress_vec(data, &mut inflated, FlushDecompress::Finish)?;
                (
                    inflated.as_slice(),
                    state == Status::StreamEnd,
                    decoder.total_in(),
                )
            }
            _ => return Err("unsupported compiler plan compression".into()),
        };
        verify_stream(
            ended,
            consumed,
            data.len(),
            bytes.len(),
            size,
            rawzip::crc32(bytes),
            entry.crc32(),
        )?;
        let plan = decode(bytes)?;
        if !plan.is_object() {
            return Err("expected a compiler plan object".into());
        }
        Ok(plan)
    }

    pub(crate) fn read(
        reads: &impl ReportReads,
        source: &str,
        digest: &str,
        raw: &[u8],
    ) -> PinResult<Value> {
        let measured = format!("sha256:{:x}", Sha256::digest(raw));
        match authenticate(
            source,
            digest.as_bytes(),
            measured.as_bytes(),
            || unpack(raw),
            |source, plan| {
                let request = json!([
                    source,
                    plan["schema"],
                    plan["source"],
                    plan["version"],
                    plan["kind"],
                    plan["compiler_dag"].is_object()
                ]);
                Ok(reads.checks("report-plan-source", request)?.as_bool())
            },
        )? {
            Decision::BadDigest => Err("compiler plan artifact differs from its digest".into()),
            Decision::InvalidSource => {
                Err(format!("invalid compiler plan metadata for source {source}").into())
            }
            Decision::Plan(plan) => Ok(plan),
        }
    }

    #[cfg(test)]
    pub(crate) mod tests {
        use super::*;
        use crate::compiler_pin::runtime::Reads;
        use std::{cell::Cell, io::Write, path::Path};

        const SOURCE: &str = "0123456789abcdef0123456789abcdef01234567";
        const PLAN: &str = "module-plan.json";

        #[derive(Default)]
        struct Mock(Cell<Option<(Value, PinResult<Value>)>>);

        impl Reads for Mock {
            fn api(&self, _: &str) -> PinResult<Value> {
                unreachable!()
            }
            fn optional(&self, _: &str) -> PinResult<Option<Value>> {
                unreachable!()
            }
            fn pages(&self, _: &str) -> PinResult<Vec<Value>> {
                unreachable!()
            }
            fn asset(&self, _: u64) -> PinResult<Vec<u8>> {
                unreachable!()
            }
            fn history(&self, _: &str, _: Option<&str>) -> PinResult<Vec<String>> {
                unreachable!()
            }
            fn download(&self, _: &str, _: &str, _: &Path) -> PinResult<()> {
                unreachable!()
            }
        }

        impl ReportReads for Mock {
            fn repository(&self) -> &str {
                unreachable!()
            }
            fn wait(&self) {
                unreachable!()
            }
            fn artifact(&self, _: u64) -> PinResult<Vec<u8>> {
                unreachable!()
            }
            fn checks(&self, operation: &str, request: Value) -> PinResult<Value> {
                let (expected, reply) = self.0.take().expect("unexpected source check");
                assert_eq!(operation, "report-plan-source");
                assert_eq!(request, expected);
                reply
            }
        }

        pub(crate) fn archive(files: &[(&str, &[u8])], method: CompressionMethod) -> Vec<u8> {
            let mut zip = rawzip::ZipArchiveWriter::new(Vec::new());
            for &(name, bytes) in files {
                let (mut entry, config) = zip
                    .new_file(name)
                    .compression_method(method)
                    .start()
                    .unwrap();
                let descriptor = if method == CompressionMethod::DEFLATE {
                    let encoder = flate2::write::DeflateEncoder::new(
                        &mut entry,
                        flate2::Compression::default(),
                    );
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

        fn digest(raw: &[u8]) -> String {
            format!("sha256:{:x}", Sha256::digest(raw))
        }

        fn reject(raw: &[u8]) {
            assert!(read(&Mock::default(), SOURCE, &digest(raw), raw).is_err());
        }

        #[test]
        fn returns_the_checked_plan_and_hashes_the_whole_artifact() {
            let version = format!("lean-modules-{SOURCE}");
            let plan = json!({"schema":"lean-module-shards-v1","source":SOURCE,"version":version,
                "kind":"compiler","compiler_dag":{"nodes":["A"]},"extra":[42]});
            let bytes = serde_json::to_vec(&plan).unwrap();
            let request = json!([
                SOURCE,
                "lean-module-shards-v1",
                SOURCE,
                version,
                "compiler",
                true
            ]);
            let bare = archive(&[(PLAN, &bytes)], CompressionMethod::STORE);
            let bundle = archive(
                &[
                    ("compiler-producer/a", b"not JSON"),
                    (PLAN, &bytes),
                    ("compiler-producer/sub/b", b"\xff"),
                ],
                CompressionMethod::DEFLATE,
            );
            let mock = Mock::default();
            assert!(read(&mock, SOURCE, &digest(&bare), &bundle).is_err());
            for raw in [bare, bundle] {
                mock.0.set(Some((request.clone(), Ok(json!(true)))));
                assert_eq!(read(&mock, SOURCE, &digest(&raw), &raw).unwrap(), plan);
                assert!(mock.0.take().is_none());
            }
        }

        #[test]
        fn delegates_actual_metadata_and_requires_explicit_approval() {
            let bytes = br#"{"source":"other","compiler_dag":[]}"#;
            let raw = archive(&[(PLAN, bytes)], CompressionMethod::STORE);
            let mock = Mock::default();
            for reply in [
                Ok(json!(false)),
                Ok(json!("true")),
                Err("reader failed".into()),
            ] {
                mock.0.set(Some((
                    json!([SOURCE, null, "other", null, null, false]),
                    reply,
                )));
                assert!(read(&mock, SOURCE, &digest(&raw), &raw).is_err());
                assert!(mock.0.take().is_none());
            }
        }

        #[test]
        fn rejects_missing_extra_or_duplicate_members_and_ambiguous_json() {
            let plan = (PLAN, b"{}".as_slice());
            let producer = ("compiler-producer/plan", b"{}".as_slice());
            reject(b"not a ZIP");
            reject(&archive(&[producer], CompressionMethod::STORE));
            for extra in [plan, ("compiler-producerX/a", b""), ("other", b"")] {
                reject(&archive(&[plan, producer, extra], CompressionMethod::STORE));
            }
            for invalid in [
                b"".as_slice(),
                b"[]",
                b"{}{}",
                br#"{"source":1,"source":2}"#,
                br#"{"extension":[{"a":1,"\u0061":2}]}"#,
            ] {
                reject(&archive(&[(PLAN, invalid)], CompressionMethod::DEFLATE));
            }
        }

        #[test]
        fn checks_headers_size_stream_end_and_crc_before_source() {
            let limit = |size| capacity(PLAN.as_bytes(), false, true, size);
            assert_eq!(limit(0), None);
            assert_eq!(limit(1 << 27), Some((1 << 27) + 1));
            assert_eq!(limit((1 << 27) + 1), None);
            let raw = archive(&[(PLAN, b"{}")], CompressionMethod::DEFLATE);
            let central = raw.windows(4).position(|w| w == b"PK\x01\x02").unwrap();
            // Local name and method, encryption flags and central CRC.
            for (offset, mask) in [
                (30, 1),
                (8, 1),
                (6, 64),
                (central + 8, 1),
                (central + 16, 1),
            ] {
                let mut changed = raw.clone();
                changed[offset] ^= mask;
                reject(&changed);
            }
            // Truncate the compressed stream or include a trailing descriptor byte.
            for delta in [-1i8, 1] {
                let mut changed = raw.clone();
                changed[central + 20] = changed[central + 20].checked_add_signed(delta).unwrap();
                reject(&changed);
            }
            for size in [0u32, 1, 3, (1 << 27) + 1] {
                let mut changed = raw.clone();
                changed[central + 24..central + 28].copy_from_slice(&size.to_le_bytes());
                reject(&changed);
            }
        }
    }
}
