//! Read an admitted whole Report shard from its original address.
use std::collections::BTreeSet;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires vstd::laws_cmp::obeys_cmp::<String>(),
        !old(checked)@.contains(tag) ==> check.requires(()),
    ensures
        checked@ == if !old(checked)@.contains(tag) && result is Ok {
            old(checked)@.insert(tag)
        } else { old(checked)@ },
        old(checked)@.contains(tag) ==> result == Ok::<(), E>(()),
        !old(checked)@.contains(tag) ==> check.ensures((), result),
))]
fn check_once<E>(
    checked: &mut BTreeSet<String>,
    tag: String,
    check: impl FnOnce() -> Result<(), E>,
) -> Result<(), E> {
    if !checked.contains(&tag) {
        check()?;
        checked.insert(tag);
    }
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
    spec fn bound_header(header: Seq<u8>, fingerprint: Seq<u8>) -> bool {
        header.len() == 75 && fingerprint.len() == 64
            && header[0] == 31 && header[1] == 139 && header[2] == 8 && header[3] == 8
            && header[74] == 0
            && (forall|i: int| 0 <= i < fingerprint.len() ==>
                (48 <= #[trigger] fingerprint[i] <= 57 || 97 <= fingerprint[i] <= 102)
                && header[10 + i] == fingerprint[i])
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires bound_header(header@, fingerprint@) ==> persist.requires(()),
    ensures
        !bound_header(header@, fingerprint@) ==> result == Ok::<bool, E>(false),
        bound_header(header@, fingerprint@) ==> match result {
            Ok(written) => written && persist.ensures((), Ok::<(), E>(())),
            Err(error) => persist.ensures((), Err::<(), E>(error)),
        },
))]
fn persist_checked<E>(
    header: &[u8],
    fingerprint: &[u8],
    persist: impl FnOnce() -> Result<(), E>,
) -> Result<bool, E> {
    if !crate::policy::report_header(header, fingerprint) {
        return Ok(false);
    }
    persist()?;
    Ok(true)
}

#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires confirmation == Ok::<bool, E>(true) ==> fetch.requires(()),
    ensures match confirmation {
        Err(error) => result == Err::<bool, E>(error),
        Ok(false) => result == Ok::<bool, E>(false),
        Ok(true) => fetch.ensures((), result),
    },
))]
fn read_confirmed<E>(
    confirmation: Result<bool, E>,
    fetch: impl FnOnce() -> Result<bool, E>,
) -> Result<bool, E> {
    match confirmation {
        Ok(true) => fetch(),
        Ok(false) => Ok(false),
        Err(error) => Err(error),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(skip => ensures
    skip == (!cancelled && !corrupt && (io_failure || http_failure || disconnected || unavailable)),
))]
fn recoverable(
    io_failure: bool,
    http_failure: bool,
    disconnected: bool,
    unavailable: bool,
    cancelled: bool,
    corrupt: bool,
) -> bool {
    !cancelled && !corrupt && (io_failure || http_failure || disconnected || unavailable)
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::copy;

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::{check_once, persist_checked, read_confirmed, recoverable, BTreeSet};
    use crate::{
        compiler_install::runtime::field,
        report_cache::{
            base::{version_source, Publications},
            evidence::{Checkpoints, History, Result},
            transport::Failure,
        },
    };
    use serde_json::Value;
    use std::{error::Error, io, os::unix::fs::FileExt, path::Path};

    fn can_fall_back(error: &(dyn Error + 'static)) -> bool {
        if let Some(error) = error.downcast_ref::<io::Error>() {
            return recoverable(
                true,
                false,
                false,
                false,
                error.kind() == io::ErrorKind::Interrupted,
                false,
            );
        }
        error.downcast_ref::<Failure>().is_some_and(|error| {
            recoverable(
                false,
                error.status.is_some(),
                error.interrupted,
                error.transfer_unavailable,
                false,
                error.corrupt,
            )
        })
    }

    fn allow_fallback<T>(group: &str, result: Result<T>) -> Result<Option<T>> {
        match result {
            Ok(value) => Ok(Some(value)),
            Err(error) if can_fall_back(error.as_ref()) => {
                eprintln!("Previous report shard {group} unavailable: {error}");
                Ok(None)
            }
            Err(error) => Err(error),
        }
    }

    /// Publish a checked download at the destination without replacing an existing path.
    pub(crate) fn copy(
        remote: &mut (impl History + Checkpoints + Publications),
        checked: &mut BTreeSet<String>,
        version: &str,
        group: &str,
        row: &Value,
        dest: &Path,
    ) -> Result<bool> {
        check_once(checked, version.to_owned(), || {
            remote.check_tag(version, version_source(version, true, false)?)
        })?;
        let address = field(row, "version")?;
        check_once(checked, address.to_owned(), || {
            remote.check_tag(address, version_source(address, true, true)?)
        })?;

        let confirmation = remote.confirmed(false, group, row);
        read_confirmed(confirmation, || {
            let size = row["bytes"]
                .as_u64()
                .ok_or("missing promoted Report shard size")?;
            let parent = dest
                .parent()
                .filter(|path| !path.as_os_str().is_empty())
                .unwrap_or(Path::new("."));
            // The worker owns this private directory across process cancellation.
            // Keep network requests interruptible until the last byte.
            let staged = tempfile::NamedTempFile::new_in(parent);
            let Some(staged) = allow_fallback(group, staged.map_err(Into::into))? else {
                return Ok(false);
            };
            let transfer = remote.shard(
                false,
                address,
                field(row, "asset")?,
                field(row, "key")?,
                field(row, "sha256")?,
                size,
                staged.as_file(),
            );
            if allow_fallback(group, transfer)?.is_none() {
                return Ok(false);
            }

            let mut header = [0; 75];
            let mut read = 0;
            while read < header.len() {
                let count = staged.as_file().read_at(&mut header[read..], read as u64)?;
                if count == 0 {
                    break;
                }
                read += count;
            }
            if !persist_checked(
                &header[..read],
                field(row, "fingerprint")?.as_bytes(),
                || {
                    staged
                        .persist_noclobber(dest)
                        .map_err(|error| error.error)?;
                    Ok::<(), io::Error>(())
                },
            )? {
                return Err(format!(
                    "embedded report fingerprint differs from promoted index: {group}"
                )
                .into());
            }
            Ok(true)
        })
    }
}

#[cfg(all(test, not(verus_keep_ghost)))]
mod tests {
    use super::copy;
    use crate::report_cache::{
        base::{Catalog, Publications},
        evidence::{Checkpoints, History, Result},
        transport::Failure,
    };
    use serde_json::{json, Value};
    use std::{
        collections::BTreeSet,
        fs::{self, File},
        io,
        os::unix::fs::FileExt,
    };

    const BASE: &str = "lean-modules-eeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeeee-report";
    const PART: &str = "lean-modules-ffffffffffffffffffffffffffffffffffffffff-report-part-3";
    const OTHER_PART: &str = "lean-modules-ffffffffffffffffffffffffffffffffffffffff-report-part-2";
    const ASSET: &str = "old.tar.gz-report";
    const FINGERPRINT: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    const SHA: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";

    fn row(version: &str) -> Value {
        json!({"version": version, "asset": ASSET, "key": ASSET, "sha256": SHA,
               "bytes": 75, "fingerprint": FINGERPRINT})
    }

    fn header() -> Vec<u8> {
        let mut bytes = vec![0; 75];
        bytes[..4].copy_from_slice(&[31, 139, 8, 8]);
        bytes[10..74].copy_from_slice(FINGERPRINT.as_bytes());
        bytes
    }

    struct Remote {
        calls: Vec<String>,
        invalid_tag: Option<&'static str>,
        metadata: Result<bool>,
        download: Result<Vec<u8>>,
    }

    impl Default for Remote {
        fn default() -> Self {
            Self {
                calls: Vec::new(),
                invalid_tag: None,
                metadata: Ok(true),
                download: Ok(header()),
            }
        }
    }

    impl Checkpoints for Remote {
        fn check_tag(&mut self, tag: &str, source: &str) -> Result<()> {
            assert_eq!(
                source,
                &tag["lean-modules-".len().."lean-modules-".len() + 40]
            );
            self.calls.push(format!("tag {tag}"));
            if self.invalid_tag == Some(tag) {
                return Err("tag differs from its source".into());
            }
            Ok(())
        }

        fn layout(&mut self, _: &str) -> Result<Option<Value>> {
            panic!("unexpected layout read")
        }
        fn parts(&mut self, _: &str) -> Result<Vec<String>> {
            panic!("unexpected parts read")
        }
        fn assets(&mut self, _: &str) -> Result<Option<Catalog>> {
            panic!("unexpected asset listing")
        }
        fn matches(&self, _: &str, _: &str, _: &Value, _: &str, _: &str) -> Result<bool> {
            panic!("unexpected remote header read")
        }
    }

    impl History for Remote {
        fn latest(&mut self, _: bool) -> Result<Option<Value>> {
            panic!("unexpected history search")
        }
        fn published(&mut self, _: &str) -> Result<Option<Value>> {
            panic!("unexpected index lookup")
        }

        fn confirmed(&mut self, compiler: bool, group: &str, row: &Value) -> Result<bool> {
            assert!(!compiler);
            assert_eq!(row["asset"], ASSET);
            self.calls.push(format!("confirm {group}"));
            std::mem::replace(&mut self.metadata, Ok(true))
        }
    }

    impl Publications for Remote {
        fn index(&mut self, _: &str, _: bool) -> Result<Value> {
            panic!("unexpected index read")
        }

        fn shard(
            &mut self,
            combined: bool,
            version: &str,
            asset: &str,
            key: &str,
            sha: &str,
            size: u64,
            dest: &File,
        ) -> Result<()> {
            assert!(!combined);
            assert_eq!((asset, key, sha, size), (ASSET, ASSET, SHA, 75));
            self.calls.push(format!("read {version}"));
            match std::mem::replace(&mut self.download, Ok(header())) {
                Ok(bytes) => Ok(dest.write_all_at(&bytes, 0)?),
                Err(error) => {
                    dest.write_all_at(b"partial download", 0)?;
                    Err(error)
                }
            }
        }
    }

    #[test]
    fn unconfirmed_release_never_reads_the_shard_even_with_a_cache_hit() {
        let mut remote = Remote {
            metadata: Ok(false),
            ..Remote::default()
        };
        let mut checked = BTreeSet::new();
        let dir = tempfile::tempdir().unwrap();
        let dest = dir.path().join("missing").join(ASSET);
        assert!(!copy(&mut remote, &mut checked, BASE, "A", &row(PART), &dest).unwrap());
        assert_eq!(
            remote.calls,
            [
                format!("tag {BASE}"),
                format!("tag {PART}"),
                "confirm A".into()
            ]
        );
        assert_eq!(dir.path().read_dir().unwrap().count(), 0);
    }

    #[test]
    fn checks_tags_in_order_and_reuses_them_across_parts() {
        let mut remote = Remote::default();
        let mut checked = BTreeSet::new();
        let dir = tempfile::tempdir().unwrap();
        for (group, version) in [("A", PART), ("B", OTHER_PART), ("C", PART), ("D", BASE)] {
            let dest = dir.path().join(group);
            assert!(copy(&mut remote, &mut checked, BASE, group, &row(version), &dest).unwrap());
            assert_eq!(fs::read(dest).unwrap(), header());
        }
        assert_eq!(
            remote.calls,
            [
                format!("tag {BASE}"),
                format!("tag {PART}"),
                "confirm A".into(),
                format!("read {PART}"),
                format!("tag {OTHER_PART}"),
                "confirm B".into(),
                format!("read {OTHER_PART}"),
                "confirm C".into(),
                format!("read {PART}"),
                "confirm D".into(),
                format!("read {BASE}")
            ]
        );
        assert_eq!(
            checked,
            BTreeSet::from([BASE, PART, OTHER_PART].map(str::to_owned))
        );
        assert_eq!(dir.path().read_dir().unwrap().count(), 4);
    }

    #[test]
    fn propagates_tag_and_confirmation_errors_before_downloading() {
        let mut remote = Remote {
            invalid_tag: Some(PART),
            ..Remote::default()
        };
        let mut checked = BTreeSet::new();
        let dir = tempfile::tempdir().unwrap();
        let dest = dir.path().join(ASSET);
        let error = copy(&mut remote, &mut checked, BASE, "A", &row(PART), &dest).unwrap_err();
        assert!(error.to_string().contains("tag differs"));
        assert_eq!(checked, BTreeSet::from([BASE.to_owned()]));
        remote.invalid_tag = None;
        remote.metadata = Err(Failure::http(503).into());
        let error = copy(&mut remote, &mut checked, BASE, "A", &row(PART), &dest).unwrap_err();
        assert_eq!(error.downcast_ref::<Failure>().unwrap().status, Some(503));
        assert_eq!(
            remote.calls,
            [
                format!("tag {BASE}"),
                format!("tag {PART}"),
                format!("tag {PART}"),
                "confirm A".into()
            ]
        );
        assert_eq!(dir.path().read_dir().unwrap().count(), 0);
    }

    #[test]
    fn continues_after_staging_and_transfer_failures() {
        let mut remote = Remote::default();
        let mut checked = BTreeSet::new();
        let dir = tempfile::tempdir().unwrap();
        let dest = dir.path().join(ASSET);
        let missing_parent = dir.path().join("missing").join(ASSET);
        assert!(!copy(
            &mut remote,
            &mut checked,
            BASE,
            "A",
            &row(PART),
            &missing_parent
        )
        .unwrap());
        assert_eq!(remote.calls.last().map(String::as_str), Some("confirm A"));

        for error in [
            Failure::http(503).into(),
            Failure::interrupted().into(),
            Failure::unavailable("Release operation deadline exhausted").into(),
            io::Error::from_raw_os_error(libc::ENOSPC).into(),
        ] {
            remote.download = Err(error);
            assert!(!copy(&mut remote, &mut checked, BASE, "B", &row(PART), &dest).unwrap());
            assert_eq!(dir.path().read_dir().unwrap().count(), 0);
        }
        assert!(copy(&mut remote, &mut checked, BASE, "C", &row(PART), &dest).unwrap());
        assert_eq!(fs::read(dest).unwrap(), header());
        assert_eq!(dir.path().read_dir().unwrap().count(), 1);
        assert_eq!(
            remote
                .calls
                .iter()
                .filter(|call| call.starts_with("tag "))
                .count(),
            2
        );
    }

    #[test]
    fn rejects_bad_headers_without_leaving_staged_files() {
        let mut remote = Remote::default();
        let mut checked = BTreeSet::new();
        let dir = tempfile::tempdir().unwrap();
        let dest = dir.path().join(ASSET);
        let mut wrong_fingerprint = header();
        wrong_fingerprint[10] = b'b';
        for bytes in [vec![0; 75], header()[..74].to_vec(), wrong_fingerprint] {
            remote.download = Ok(bytes);
            let error = copy(&mut remote, &mut checked, BASE, "B", &row(PART), &dest).unwrap_err();
            assert!(error
                .to_string()
                .contains("embedded report fingerprint differs"));
            assert_eq!(dir.path().read_dir().unwrap().count(), 0);
        }
    }

    #[test]
    fn refuses_to_overwrite_an_existing_destination() {
        let mut remote = Remote::default();
        let mut checked = BTreeSet::new();
        let dir = tempfile::tempdir().unwrap();
        let dest = dir.path().join(ASSET);
        fs::write(&dest, b"existing output").unwrap();
        let error = copy(&mut remote, &mut checked, BASE, "A", &row(PART), &dest).unwrap_err();
        assert_eq!(
            error.downcast_ref::<io::Error>().unwrap().kind(),
            io::ErrorKind::AlreadyExists
        );
        assert_eq!(fs::read(dest).unwrap(), b"existing output");
        assert_eq!(dir.path().read_dir().unwrap().count(), 1);
    }

    #[test]
    fn preserves_corruption_invalid_metadata_and_cancellation() {
        let mut remote = Remote::default();
        let mut checked = BTreeSet::new();
        remote.download = Err(Failure::corrupt("readback differs").into());
        let dir = tempfile::tempdir().unwrap();
        let dest = dir.path().join(ASSET);
        let error = copy(&mut remote, &mut checked, BASE, "A", &row(PART), &dest).unwrap_err();
        assert!(error.downcast_ref::<Failure>().unwrap().corrupt);

        remote.download = Err(Failure::invalid("missing versioned shard").into());
        let error = copy(&mut remote, &mut checked, BASE, "B", &row(PART), &dest).unwrap_err();
        assert_eq!(error.to_string(), "missing versioned shard");

        remote.download = Err(io::Error::from(io::ErrorKind::Interrupted).into());
        let error = copy(&mut remote, &mut checked, BASE, "C", &row(PART), &dest).unwrap_err();
        assert_eq!(
            error.downcast_ref::<io::Error>().unwrap().kind(),
            io::ErrorKind::Interrupted
        );
        assert_eq!(dir.path().read_dir().unwrap().count(), 0);
    }
}
