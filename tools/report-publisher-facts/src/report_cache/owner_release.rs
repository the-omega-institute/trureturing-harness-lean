//! Publish and reuse the immutable Report compiler-owner layout in the primary Release.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_verify)]
pub(super) const REFRESH_NS: u64 = 300_000_000_000;
#[cfg_attr(verus_keep_ghost, verus_verify)]
const MAX_LAYOUT_BYTES: u64 = 128 * 1024 * 1024;

#[cfg_attr(verus_keep_ghost, verus_spec(refresh => ensures
    refresh == match checked {
        None => true,
        Some(last) => now < last || now as int - last as int >= REFRESH_NS,
    },
))]
pub(super) fn needs_refresh(checked: Option<u64>, now: u64) -> bool {
    match checked {
        None => true,
        Some(last) => now < last || now - last >= REFRESH_NS,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(valid => ensures
    valid == (0 < size && size <= MAX_LAYOUT_BYTES),
))]
fn layout_size(size: u64) -> bool {
    size > 0 && size <= MAX_LAYOUT_BYTES
}

struct AssetFields {
    same_name: bool,
    uploaded: bool,
    starter: bool,
    id: u64,
    size: u64,
    valid_digest: bool,
}

enum Action {
    Reuse,
    Remove(u64),
    Build,
    Full,
    Conflict,
}

#[cfg_attr(verus_keep_ghost, verus_spec(action => ensures
    match asset {
        None => (action is Build) == (count < 900) && (action is Full) == (count >= 900),
        Some(a) => {
            let upload = a.same_name && a.uploaded && a.id > 0
                && 0 < a.size && a.size <= MAX_LAYOUT_BYTES && a.valid_digest;
            let remove = may_remove && a.same_name && a.starter && a.id > 0 && a.size == 0;
            &&& (action is Reuse) == upload
            &&& (action is Remove) == remove
            &&& match action { Action::Remove(id) => id == a.id, _ => true }
            &&& (action is Conflict) == (!upload && !remove)
        },
    },
))]
fn choose(asset: Option<&AssetFields>, count: usize, may_remove: bool) -> Action {
    match asset {
        None if crate::publication_policy::occupied_part(false, false, count) => Action::Full,
        None => Action::Build,
        Some(a)
            if a.same_name && a.uploaded && a.id > 0 && layout_size(a.size) && a.valid_digest =>
        {
            Action::Reuse
        }
        Some(a) if may_remove && a.same_name && a.starter && a.id > 0 && a.size == 0 => {
            Action::Remove(a.id)
        }
        Some(_) => Action::Conflict,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(ok => ensures ok == (
    release == current && match slot { Action::Remove(found) => found == id, _ => false }
)))]
fn same_starter(release: u64, id: u64, current: u64, slot: Action) -> bool {
    release == current && matches!(slot, Action::Remove(found) if found == id)
}

#[cfg_attr(verus_keep_ghost, verus_spec(same => ensures
    same == (old_id == id && old_size == size && old_digest@ == digest@),
))]
fn same_upload(
    old_id: u64,
    old_size: u64,
    old_digest: &[u8],
    id: u64,
    size: u64,
    digest: &[u8],
) -> bool {
    old_id == id && old_size == size && crate::publication_policy::equal_bytes(old_digest, digest)
}

// GitHub can report an existing name as 422. The fresh primary Release
// supplies the evidence for recovery in that case and after an unknown result.
#[cfg_attr(verus_keep_ghost, verus_spec(refresh => ensures
    refresh == (!exhausted && match status {
        None => interrupted,
        Some(code) => code == 422 || (500 <= code && code < 600),
    }),
))]
fn reconcile_write(exhausted: bool, interrupted: bool, status: Option<u16>) -> bool {
    !exhausted
        && match status {
            None => interrupted,
            Some(code) => code == 422 || (500 <= code && code < 600),
        }
}

#[cfg_attr(verus_keep_ghost, verus_spec(read => ensures
    read == if write_attempted { None } else { failure },
))]
fn read_failure<T>(write_attempted: bool, failure: Option<T>) -> Option<T> {
    if write_attempted {
        None
    } else {
        failure
    }
}

enum LayoutSlot<T> {
    Existing(T),
    Vacant(u64),
}

// An existing layout goes through the reuse validator. A vacant slot consumes
// the builder once and hands its result to the single primary writer.
#[cfg_attr(verus_keep_ghost, verus_spec(result =>
    requires
        forall|row: R| #[trigger] reuse.requires((row,)),
        build.requires(()),
        forall|id: u64, layout: L| #[trigger] publish.requires((id, layout)),
    ensures
        match slot {
            LayoutSlot::Existing(row) => reuse.ensures((row,), result),
            LayoutSlot::Vacant(id) => {
                ||| result is Err && build.ensures((), Err(result->Err_0))
                ||| exists|layout: L| #[trigger] build.ensures((), Ok(layout))
                    && publish.ensures((id, layout), result)
            },
        },
))]
fn finish<R, L, T, E>(
    slot: LayoutSlot<R>,
    reuse: impl FnOnce(R) -> Result<T, E>,
    build: impl FnOnce() -> Result<L, E>,
    publish: impl FnOnce(u64, L) -> Result<T, E>,
) -> Result<T, E> {
    match slot {
        LayoutSlot::Existing(row) => reuse(row),
        LayoutSlot::Vacant(id) => publish(id, build()?),
    }
}

#[cfg(not(verus_keep_ghost))]
pub(crate) use native::{OwnerDocument, OwnerStore, Owners};

#[cfg(not(verus_keep_ghost))]
mod native {
    use super::super::{
        base::Catalog,
        final_group::{confirmed, Archive, Releases},
        transport::Failure,
    };
    use super::{
        choose, finish, layout_size, needs_refresh, read_failure, reconcile_write, same_upload,
    };
    use super::{same_starter, Action, AssetFields, LayoutSlot};
    use crate::{
        observer_io::wire_json,
        publication_policy::{addressed_tag, report_digest},
    };
    use serde_json::{json, Value};
    use sha2::{Digest, Sha256};
    use std::{
        collections::HashMap,
        io::{Seek, Write},
    };

    type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;
    type Volume = (u64, Catalog);
    use crate::publication_policy::REPORT_OWNERS_ASSET as NAME;

    // Workers compare their assignment to the complete immutable asset.
    // A projection used for validation must never become that assignment.
    pub(crate) struct OwnerDocument {
        pub(crate) layout: Value,
        pub(crate) original: Option<Box<serde_json::value::RawValue>>,
    }

    impl OwnerDocument {
        pub(crate) fn write_frame(&self, out: &mut impl Write) -> Result<()> {
            match &self.original {
                Some(text) => out.write_all(text.get().as_bytes())?,
                None => serde_json::to_writer(&mut *out, &self.layout)?,
            }
            writeln!(out)?;
            out.flush()?;
            Ok(())
        }
    }

    pub(crate) trait OwnerStore: Releases {
        fn check_source(&self, tag: &str, source: &str, allow_absent: bool) -> Result<()>;
        fn fetch_owners(&self, tag: &str, row: &Value) -> Result<OwnerDocument>;
        fn remove_empty_owner(&self, id: u64) -> Result<()>;
    }

    #[derive(Default)]
    pub(crate) struct Owners {
        by_tag: HashMap<String, Memo>,
        write_attempted: bool,
    }

    #[derive(Default)]
    struct Memo {
        checked: Option<u64>,
        verified: Option<Verified>,
    }

    struct Verified {
        id: u64,
        size: u64,
        digest: String,
        document: OwnerDocument,
    }

    fn action(rows: &Catalog, may_remove: bool) -> Action {
        let fields = rows.get(NAME).map(|row| AssetFields {
            same_name: row["name"] == NAME,
            uploaded: row["state"] == "uploaded",
            starter: row["state"] == "starter",
            id: row["id"].as_u64().unwrap_or_default(),
            size: row["size"].as_u64().unwrap_or(u64::MAX),
            valid_digest: row["digest"]
                .as_str()
                .and_then(|digest| digest.strip_prefix("sha256:"))
                .is_some_and(|digest| report_digest(digest.as_bytes())),
        });
        choose(fields.as_ref(), rows.len(), may_remove)
    }

    fn upload_matches(row: &Value, archive: &Archive, digest: &str) -> bool {
        confirmed(
            row["name"] == NAME,
            row["state"] == "uploaded",
            row["size"].as_u64().unwrap_or_default(),
            archive.bytes,
            row["digest"] == digest,
        )
    }

    fn can_reconcile(error: &(dyn std::error::Error + 'static)) -> bool {
        error.downcast_ref::<Failure>().is_some_and(|failure| {
            reconcile_write(
                failure.inventory_wait.is_some(),
                failure.interrupted,
                failure.status,
            )
        })
    }

    fn initial_page(tag: &str, source: &str) -> Value {
        json!({
            "tag_name": tag,
            "name": format!("Lean module report · {}", &source[..8]),
            "body": concat!(
                "Tools use this report to read verification results by module. Available after index verification. ",
                "[Download the latest Truth snapshot and DAG](https://github.com/the-omega-institute/trureturing/releases/latest)"
            ),
            "prerelease": false,
            "target_commitish": source,
            "make_latest": "false",
        })
    }

    fn bound_to_source(layout: &Value, source: &str) -> Result<()> {
        if layout["source"] != source {
            return Err("Report owner layout differs from its source".into());
        }
        Ok(())
    }

    impl Memo {
        fn volume(
            &mut self,
            remote: &mut impl OwnerStore,
            tag: &str,
            source: &str,
            now: u64,
            refresh: bool,
        ) -> Result<Option<Volume>> {
            if refresh {
                self.checked = None;
            }
            let volume = remote.volume(tag, refresh)?;
            if refresh {
                // The Release page reports a name, not the commit behind it.
                remote.check_source(tag, source, volume.is_none())?;
                self.checked = Some(now);
            }
            Ok(volume)
        }

        fn reconcile(
            &mut self,
            remote: &mut impl OwnerStore,
            tag: &str,
            source: &str,
            now: u64,
            write: Box<dyn std::error::Error>,
        ) -> Result<Volume> {
            match self.volume(remote, tag, source, now, true) {
                Ok(volume) => volume.ok_or(write),
                Err(read) => Err(format!(
                    "Report owner write failed ({write}); refresh failed ({read})"
                )
                .into()),
            }
        }

        fn load(&mut self, remote: &impl OwnerStore, tag: &str, row: &Value) -> Result<Verified> {
            let id = row["id"]
                .as_u64()
                .filter(|&id| id > 0)
                .ok_or("invalid Report owner asset ID")?;
            let size = row["size"]
                .as_u64()
                .ok_or("missing Report owner asset size")?;
            let digest = row["digest"]
                .as_str()
                .ok_or("missing Report owner asset digest")?;
            if let Some(cached) = self.verified.take() {
                if same_upload(
                    cached.id,
                    cached.size,
                    cached.digest.as_bytes(),
                    id,
                    size,
                    digest.as_bytes(),
                ) {
                    return Ok(cached);
                }
            }
            Ok(Verified {
                id,
                size,
                digest: digest.to_owned(),
                document: remote.fetch_owners(tag, row)?,
            })
        }

        fn publish(
            &mut self,
            remote: &mut impl OwnerStore,
            tag: &str,
            source: &str,
            now: u64,
            release: u64,
            mut layout: Value,
        ) -> Result<Verified> {
            bound_to_source(&layout, source)?;
            layout.sort_all_objects();
            let data = wire_json(&layout)?;
            let bytes = data.len() as u64;
            if !layout_size(bytes) {
                return Err("invalid Report owner layout size".into());
            }
            let mut file = tempfile::tempfile()?;
            file.write_all(data.as_bytes())?;
            file.rewind()?;
            let sha = format!("{:x}", Sha256::digest(data.as_bytes()));
            let digest = format!("sha256:{sha}");
            drop(data);
            let mut archive = Archive { file, bytes, sha };

            self.checked = None;
            let (current, rows, lost_reply) = match remote.upload(release, NAME, &mut archive) {
                Ok(reply) => {
                    let (current, rows) = self
                        .volume(remote, tag, source, now, true)?
                        .ok_or("missing primary Report Release after owner upload")?;
                    if !upload_matches(&reply, &archive, &digest) {
                        return Err("invalid Report owner upload receipt".into());
                    }
                    (current, rows, None)
                }
                Err(error) if can_reconcile(error.as_ref()) => {
                    let (current, rows) = match self.volume(remote, tag, source, now, true) {
                        Ok(Some(volume)) => volume,
                        Ok(None) => return Err(error),
                        Err(read) => {
                            return Err(format!(
                                "Report owner upload failed ({error}); refresh failed ({read})"
                            )
                            .into())
                        }
                    };
                    (current, rows, Some(error))
                }
                Err(error) => return Err(error),
            };
            if current != release {
                return Err("primary Report Release changed during owner upload".into());
            }
            let row = rows.get(NAME).ok_or_else(|| {
                lost_reply.unwrap_or_else(|| "missing Report owner asset after upload".into())
            })?;
            if !upload_matches(row, &archive, &digest) {
                return Err("immutable Report owner asset conflicts with the upload".into());
            }
            let verified = self.load(remote, tag, row)?;
            if verified.document.original.is_some() || verified.document.layout != layout {
                return Err("primary Report owner layout readback differs".into());
            }
            Ok(verified)
        }
    }

    impl Owners {
        pub(crate) fn read_error(
            &self,
            error: &(dyn std::error::Error + 'static),
        ) -> Option<String> {
            read_failure(self.write_attempted, error.downcast_ref::<Failure>())
                .map(|failure| failure.observation_error())
        }

        pub(crate) fn ensure(
            &mut self,
            remote: &mut impl OwnerStore,
            source: &str,
            now_ns: u64,
            build: impl FnOnce() -> Result<Value>,
            reuse: impl FnOnce(&Value) -> Result<()>,
        ) -> Result<&OwnerDocument> {
            self.write_attempted = false;
            let tag = format!("lean-modules-{source}-report");
            if !addressed_tag(tag.as_bytes(), source.as_bytes(), true) {
                return Err("invalid Report owner source".into());
            }
            let memo = self.by_tag.entry(tag.clone()).or_default();
            let refresh = needs_refresh(memo.checked, now_ns);
            let mut volume = memo.volume(remote, &tag, source, now_ns, refresh)?;
            // A cached absence or starter does not authorize a write.
            if !refresh
                && volume.as_ref().is_none_or(|(_, rows)| {
                    matches!(action(rows, true), Action::Build | Action::Remove(_))
                })
            {
                volume = memo.volume(remote, &tag, source, now_ns, true)?;
            }
            let (release, mut rows) = match volume {
                Some(volume) => volume,
                None => {
                    memo.checked = None;
                    self.write_attempted = true;
                    match remote.create(&tag, initial_page(&tag, source)) {
                        Ok(volume) => {
                            remote.check_source(&tag, source, false)?;
                            volume
                        }
                        Err(error) if can_reconcile(error.as_ref()) => {
                            memo.reconcile(remote, &tag, source, now_ns, error)?
                        }
                        Err(error) => return Err(error),
                    }
                }
            };
            if release == 0 {
                return Err("invalid primary Report Release ID".into());
            }
            if let Action::Remove(id) = action(&rows, true) {
                // Only the serialized primary publisher repairs an interrupted
                // reservation. Re-read its exact Release and slot before DELETE.
                let (current, snapshot) = memo
                    .volume(remote, &tag, source, now_ns, true)?
                    .ok_or("missing primary Report Release before owner starter removal")?;
                if !same_starter(release, id, current, action(&snapshot, true)) {
                    return Err("Report owner reservation changed before removal".into());
                }
                memo.checked = None;
                self.write_attempted = true;
                remote.remove_empty_owner(id)?;
                let (current, fresh) = memo
                    .volume(remote, &tag, source, now_ns, true)?
                    .ok_or("missing primary Report Release after removing owner starter")?;
                if current != release {
                    return Err(
                        "primary Report Release changed during owner starter removal".into(),
                    );
                }
                rows = fresh;
            }
            let slot = match action(&rows, false) {
                Action::Reuse => {
                    let row = rows.get(NAME).ok_or("missing Report owner asset")?;
                    LayoutSlot::Existing(memo.load(remote, &tag, row)?)
                }
                Action::Build => {
                    memo.verified = None;
                    LayoutSlot::Vacant(release)
                }
                Action::Full => {
                    return Err("primary Report Release has no room for the owner layout".into())
                }
                Action::Remove(_) | Action::Conflict => {
                    return Err("unexpected existing Report owner asset".into())
                }
            };
            let verified = finish(
                slot,
                |verified| {
                    bound_to_source(&verified.document.layout, source)?;
                    reuse(&verified.document.layout)?;
                    Ok(verified)
                },
                build,
                |release, layout| {
                    self.write_attempted = true;
                    memo.publish(remote, &tag, source, now_ns, release, layout)
                },
            )?;
            Ok(&memo.verified.insert(verified).document)
        }
    }
}
