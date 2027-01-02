#![cfg(not(verus_keep_ghost))]
use super::base::Catalog;
use super::final_group::{Archive, Releases};
use super::owner_release::{OwnerStore, Owners};
use super::transport::Failure;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{
    cell::RefCell,
    io::{Read, Seek},
    rc::Rc,
};

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

pub(crate) const SOURCE: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
const TAG: &str = "lean-modules-aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa-report";
const OTHER_SOURCE: &str = "dddddddddddddddddddddddddddddddddddddddd";
const NAME: &str = "report-compiler-owners-v1.json";
const RELEASE: u64 = 20;
pub(crate) const ASSET: u64 = 42;
const REFRESH_NS: u64 = 300_000_000_000;
const FIRST_LAYOUT: &str = concat!(
    r#"{"compiler_parent":{"attempt":1,"run":123},"#,
    r#""compiler_plan_digest":"cccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc","#,
    r#""groups":{},"lanes":[],"layout_kind":"compiler-owners","#,
    r#""mathlib":"bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb","mathlib_version":"v4.29.0","#,
    r#""schema":"report-progress-v1","source":"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa"}"#,
);

pub(super) fn layout(attempt: u64) -> Value {
    let mut value: Value = serde_json::from_str(FIRST_LAYOUT).unwrap();
    value["compiler_parent"]["attempt"] = json!(attempt);
    value
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Call {
    Lookup,
    Refresh,
    CheckSource { allow_absent: bool },
    Create,
    Build,
    Remove(u64),
    Upload,
    Fetch(u64),
    Reuse,
}
use Call::*;

#[derive(Default)]
enum UploadFault {
    #[default]
    None,
    LostResponse,
    Conflict(u16),
    Quota,
    InvalidReceipt,
}

enum RefreshChange {
    ReplaceRelease,
    ReplaceStarter,
    CompleteStarter,
    Rebind,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ReadTimeout {
    Refresh(usize),
    RequiredRef,
}

#[derive(Default)]
struct Release {
    rows: Option<Catalog>,
    id_override: Option<u64>,
    source_ref: Option<&'static str>,
    body: Vec<u8>,
}

#[derive(Default)]
pub(crate) struct Store {
    expected_tag: Option<&'static str>,
    calls: Rc<RefCell<Vec<Call>>>,
    release: Rc<RefCell<Release>>,
    cached: Option<Option<(u64, Catalog)>>,
    refreshes: usize,
    read_timeout: Option<ReadTimeout>,
    change_on_second_refresh: Option<RefreshChange>,
    lose_create_response: bool,
    rebind_on_create: bool,
    upload_fault: UploadFault,
    wrong_readback: bool,
    interrupt_fetch: bool,
}

impl Store {
    pub(crate) fn existing() -> Self {
        let store = Self::default();
        store.release.borrow_mut().rows = Some(Catalog::default());
        store.release.borrow_mut().source_ref = Some(SOURCE);
        store
    }

    pub(crate) fn with_starter() -> Self {
        let mut store = Self::existing();
        store.insert(NAME, starter(NAME, ASSET, 0));
        store
    }

    // Each connection has its own catalog cache and shares the service state.
    pub(crate) fn connect(&self) -> Self {
        Self {
            expected_tag: self.expected_tag,
            calls: Rc::clone(&self.calls),
            release: Rc::clone(&self.release),
            ..Self::default()
        }
    }

    pub(crate) fn connect_with_timeout(&self, read: ReadTimeout) -> Self {
        Self {
            read_timeout: Some(read),
            ..self.connect()
        }
    }

    fn insert(&mut self, name: impl Into<String>, row: Value) {
        let mut release = self.release.borrow_mut();
        Catalog::make_mut(release.rows.as_mut().unwrap()).insert(name.into(), row);
    }

    fn other_assets(&mut self, count: usize) {
        for index in 0..count {
            let name = format!("shard-{index}");
            let row = json!({"name": name, "id": 1000 + index, "state": "uploaded", "size": 1});
            self.insert(name, row);
        }
    }

    pub(crate) fn from_body(body: Vec<u8>) -> Self {
        let mut store = Self::existing();
        store.publish(ASSET, body);
        store
    }

    fn publish(&mut self, id: u64, body: Vec<u8>) -> Value {
        let row = json!({"name": NAME, "state": "uploaded", "id": id, "size": body.len(),
            "digest": format!("sha256:{:x}", Sha256::digest(&body))});
        self.release.borrow_mut().body = body;
        self.insert(NAME, row.clone());
        row
    }

    pub(crate) fn take_calls(&self) -> Vec<Call> {
        let mut calls = self.take_trace();
        calls.retain(|call| !matches!(call, CheckSource { .. }));
        calls
    }

    fn take_trace(&self) -> Vec<Call> {
        self.calls.take()
    }

    fn current_volume(&self) -> Option<(u64, Catalog)> {
        let release = self.release.borrow();
        release
            .rows
            .clone()
            .map(|rows| (release.id_override.unwrap_or(RELEASE), rows))
    }

    fn ensure(
        &mut self,
        owners: &mut Owners,
        now_ns: u64,
        build: Option<u64>,
        reuse: Option<u64>,
    ) -> Result<Value> {
        let calls = Rc::clone(&self.calls);
        owners
            .ensure(
                self,
                SOURCE,
                now_ns,
                || {
                    calls.borrow_mut().push(Build);
                    Ok(layout(build.expect("unexpected build")))
                },
                |saved| {
                    calls.borrow_mut().push(Reuse);
                    assert_eq!(*saved, layout(reuse.expect("unexpected reuse")));
                    Ok(())
                },
            )
            .map(|saved| saved.layout.clone())
    }
}

impl Releases for Store {
    fn volume(&mut self, tag: &str, refresh: bool) -> Result<Option<(u64, Catalog)>> {
        assert_eq!(tag, self.expected_tag.unwrap_or(TAG));
        if refresh {
            self.refreshes += 1;
            if self.refreshes == 2 {
                match self.change_on_second_refresh.take() {
                    Some(RefreshChange::ReplaceRelease) => {
                        self.release.borrow_mut().id_override = Some(RELEASE + 1)
                    }
                    Some(RefreshChange::ReplaceStarter) => {
                        self.insert(NAME, starter(NAME, ASSET + 1, 0))
                    }
                    Some(RefreshChange::CompleteStarter) => {
                        self.publish(ASSET, FIRST_LAYOUT.as_bytes().to_vec());
                    }
                    Some(RefreshChange::Rebind) => {
                        self.release.borrow_mut().source_ref = Some(OTHER_SOURCE)
                    }
                    None => (),
                }
            }
        }
        if refresh || self.cached.is_none() {
            self.calls
                .borrow_mut()
                .push(if refresh { Refresh } else { Lookup });
            if refresh && self.read_timeout == Some(ReadTimeout::Refresh(self.refreshes)) {
                return Err(Failure::http(408).into());
            }
            self.cached = Some(self.current_volume());
        }
        Ok(self.cached.as_ref().unwrap().clone())
    }

    fn create(&mut self, tag: &str, page: Value) -> Result<(u64, Catalog)> {
        assert_eq!(tag, TAG);
        assert_eq!(
            page,
            json!({
                "tag_name": TAG, "target_commitish": SOURCE, "make_latest": "false", "prerelease": false,
                "name": "Lean module report · aaaaaaaa",
                "body": concat!("Tools use this report to read verification results by module. ",
                    "Available after index verification. [Download the latest Truth snapshot and DAG]",
                    "(https://github.com/the-omega-institute/trureturing/releases/latest)"),
            })
        );
        self.calls.borrow_mut().push(Create);
        let rows = Catalog::default();
        let mut release = self.release.borrow_mut();
        assert!(release.rows.replace(Catalog::clone(&rows)).is_none());
        release.source_ref = Some(if self.rebind_on_create {
            OTHER_SOURCE
        } else {
            SOURCE
        });
        drop(release);
        if std::mem::take(&mut self.lose_create_response) {
            return Err(Failure::interrupted().into());
        }
        self.cached = Some(self.current_volume());
        Ok((RELEASE, rows))
    }

    fn upload(&mut self, release: u64, name: &str, archive: &mut Archive) -> Result<Value> {
        assert_eq!((release, name), (RELEASE, NAME));
        self.calls.borrow_mut().push(Upload);
        assert!(!self
            .release
            .borrow()
            .rows
            .as_ref()
            .unwrap()
            .contains_key(NAME));
        let mut body = Vec::new();
        archive.file.rewind()?;
        archive.file.read_to_end(&mut body)?;
        assert_eq!(archive.bytes, body.len() as u64);
        assert_eq!(archive.sha, format!("{:x}", Sha256::digest(&body)));
        match std::mem::take(&mut self.upload_fault) {
            UploadFault::None => {
                let row = self.publish(ASSET, body);
                self.cached = Some(self.current_volume());
                Ok(row)
            }
            UploadFault::LostResponse => {
                self.publish(ASSET, body);
                Err(Failure::interrupted().into())
            }
            UploadFault::Quota => {
                let mut failure = Failure::http(429);
                failure.inventory_wait = Some(std::time::Duration::from_secs(60));
                Err(failure.into())
            }
            UploadFault::InvalidReceipt => {
                self.publish(ASSET, body);
                Err(Failure::invalid("invalid cache response").into())
            }
            UploadFault::Conflict(status) => {
                self.publish(ASSET, serde_json::to_vec(&layout(2))?);
                Err(Failure::http(status).into())
            }
        }
    }

    fn cache(&self, _: &str, _: &mut Archive) {
        panic!("the owner layout belongs in the primary Release")
    }
}

impl OwnerStore for Store {
    fn check_source(&self, tag: &str, source: &str, allow_absent: bool) -> Result<()> {
        assert_eq!(tag, self.expected_tag.unwrap_or(TAG));
        assert_eq!(tag, format!("lean-modules-{source}-report"));
        self.calls.borrow_mut().push(CheckSource { allow_absent });
        if !allow_absent && self.read_timeout == Some(ReadTimeout::RequiredRef) {
            return Err(Failure::http(408).into());
        }
        match self.release.borrow().source_ref {
            Some(bound) if bound == source => Ok(()),
            None if allow_absent => Ok(()),
            Some(_) => Err("Report tag points to another source".into()),
            None => Err("Report tag is missing".into()),
        }
    }

    fn fetch_owners(&self, tag: &str, row: &Value) -> Result<super::owner_release::OwnerDocument> {
        assert_eq!(tag, self.expected_tag.unwrap_or(TAG));
        let id = row["id"].as_u64().unwrap();
        self.calls.borrow_mut().push(Fetch(id));
        let release = self.release.borrow();
        let digest = format!("sha256:{:x}", Sha256::digest(&release.body));
        if row["name"] != NAME
            || row["state"] != "uploaded"
            || row["size"] != release.body.len() as u64
            || row["digest"] != digest
        {
            return Err("asset readback differs from its address".into());
        }
        if self.interrupt_fetch {
            return Err(Failure::interrupted().into());
        }
        if self.wrong_readback {
            return crate::owner_layout::decode_owners(&serde_json::to_vec(&layout(2))?);
        }
        crate::owner_layout::decode_owners(&release.body)
    }

    fn remove_empty_owner(&self, id: u64) -> Result<()> {
        self.calls.borrow_mut().push(Remove(id));
        let mut release = self.release.borrow_mut();
        let rows = Catalog::make_mut(release.rows.as_mut().unwrap());
        assert_eq!(rows.remove(NAME), Some(starter(NAME, id, 0)));
        Ok(())
    }
}

fn starter(name: &str, id: u64, size: u64) -> Value {
    json!({"name": name, "id": id, "state": "starter", "size": size})
}

const REQUIRE_REF: Call = CheckSource {
    allow_absent: false,
};
const ALLOW_MISSING_REF: Call = CheckSource { allow_absent: true };

#[test]
fn creates_the_primary_page_and_confirms_the_exact_layout_bytes() -> Result<()> {
    for lost in [false, true] {
        let store = Store::default();
        let mut remote = store.connect();
        remote.lose_create_response = lost;
        let mut owners = Owners::default();
        assert_eq!(remote.ensure(&mut owners, 0, Some(1), None)?, layout(1));
        let mut expected = vec![Refresh, ALLOW_MISSING_REF, Create];
        if lost {
            expected.push(Refresh);
        }
        expected.extend([
            REQUIRE_REF,
            Build,
            Upload,
            Refresh,
            REQUIRE_REF,
            Fetch(ASSET),
        ]);
        assert_eq!(store.take_trace(), expected);
        assert_eq!(store.release.borrow().body, FIRST_LAYOUT.as_bytes());

        assert_eq!(remote.ensure(&mut owners, 1, None, Some(1))?, layout(1));
        assert_eq!(remote.take_calls(), [Reuse]);
    }
    Ok(())
}

#[test]
fn a_fresh_existing_release_requires_the_correct_ref_before_reuse() {
    for source_ref in [None, Some(OTHER_SOURCE)] {
        let mut remote = Store::existing();
        remote.publish(ASSET, FIRST_LAYOUT.as_bytes().to_vec());
        remote.release.borrow_mut().source_ref = source_ref;
        assert!(remote
            .ensure(&mut Owners::default(), 0, None, None)
            .is_err());
        assert_eq!(remote.take_trace(), [Refresh, REQUIRE_REF]);
    }
}

#[test]
fn creation_rejects_a_wrong_ref_before_create_or_build() {
    for rebind_on_create in [false, true] {
        let mut remote = Store {
            rebind_on_create,
            ..Store::default()
        };
        remote.release.borrow_mut().source_ref = (!rebind_on_create).then_some(OTHER_SOURCE);
        assert!(remote
            .ensure(&mut Owners::default(), 0, None, None)
            .is_err());
        let mut expected = vec![Refresh, ALLOW_MISSING_REF];
        if rebind_on_create {
            expected.extend([Create, REQUIRE_REF]);
        }
        assert_eq!(remote.take_trace(), expected);
    }
}

#[test]
fn refreshes_at_300_seconds_and_reuses_only_the_verified_address() -> Result<()> {
    let mut remote = Store::existing();
    let mut owners = Owners::default();
    let start = 13;
    let body = FIRST_LAYOUT.as_bytes().to_vec();
    remote.publish(ASSET, body.clone());
    assert_eq!(remote.ensure(&mut owners, start, None, Some(1))?, layout(1));
    assert_eq!(remote.take_calls(), [Refresh, Fetch(ASSET), Reuse]);
    assert_eq!(
        remote.ensure(&mut owners, start + REFRESH_NS - 1, None, Some(1))?,
        layout(1)
    );
    assert_eq!(remote.take_calls(), [Reuse]);
    assert_eq!(
        remote.ensure(&mut owners, start + REFRESH_NS, None, Some(1))?,
        layout(1)
    );
    assert_eq!(remote.take_calls(), [Refresh, Reuse]);

    // Change only the asset ID, then only the digest at the same ID and size.
    let new_id = ASSET + 1;
    remote.publish(new_id, body);
    assert_eq!(
        remote.ensure(&mut owners, start + 2 * REFRESH_NS, None, Some(1))?,
        layout(1)
    );
    assert_eq!(remote.take_calls(), [Refresh, Fetch(new_id), Reuse]);
    let row = remote.publish(new_id, serde_json::to_vec(&layout(2))?);
    assert_eq!(row["size"], FIRST_LAYOUT.len() as u64);
    assert_eq!(
        remote.ensure(&mut owners, start + 3 * REFRESH_NS, None, Some(2))?,
        layout(2)
    );
    assert_eq!(remote.take_calls(), [Refresh, Fetch(new_id), Reuse]);

    let mut wrong_state = row.clone();
    wrong_state["state"] = json!("starter");
    remote.insert(NAME, wrong_state);
    assert!(remote
        .ensure(&mut owners, start + 4 * REFRESH_NS, None, None)
        .is_err());
    assert_eq!(remote.take_calls(), [Refresh]);

    let mut wrong_size = row;
    wrong_size["size"] = json!(FIRST_LAYOUT.len() + 1);
    remote.insert(NAME, wrong_size);
    assert!(remote
        .ensure(&mut owners, start + 5 * REFRESH_NS, None, None)
        .is_err());
    assert_eq!(remote.take_calls(), [Refresh, Fetch(new_id)]);
    Ok(())
}

#[test]
fn a_new_attempt_reuses_the_historical_layout_even_on_a_full_primary() -> Result<()> {
    let mut remote = Store::existing();
    remote.other_assets(899);
    remote.publish(ASSET, FIRST_LAYOUT.as_bytes().to_vec());
    let mut owners = Owners::default();
    let mut reused = false;
    let saved = owners.ensure(
        &mut remote,
        SOURCE,
        0,
        || panic!("attempt 2 must not build"),
        |saved| {
            reused = true;
            assert_eq!(saved["compiler_parent"], json!({"run": 123, "attempt": 1}));
            Ok(())
        },
    )?;
    assert!(reused);
    assert_eq!(saved.layout, layout(1));
    assert_eq!(remote.take_calls(), [Refresh, Fetch(ASSET)]);
    Ok(())
}

#[test]
fn an_identical_asset_address_in_another_tag_cannot_reuse_the_first_tag() -> Result<()> {
    let mut owners = Owners::default();
    let mut original = Store::existing();
    original.publish(ASSET, FIRST_LAYOUT.as_bytes().to_vec());
    assert_eq!(original.ensure(&mut owners, 0, None, Some(1))?, layout(1));
    assert_eq!(original.take_calls(), [Refresh, Fetch(ASSET), Reuse]);

    let mut other = Store::existing();
    other.expected_tag = Some("lean-modules-dddddddddddddddddddddddddddddddddddddddd-report");
    other.release.borrow_mut().source_ref = Some(OTHER_SOURCE);
    other.publish(ASSET, FIRST_LAYOUT.as_bytes().to_vec());
    assert!(owners
        .ensure(
            &mut other,
            OTHER_SOURCE,
            1,
            || panic!("unexpected build"),
            |_| panic!("wrong source reached reuse"),
        )
        .is_err());
    assert_eq!(other.take_calls(), [Refresh, Fetch(ASSET)]);
    assert_eq!(original.ensure(&mut owners, 2, None, Some(1))?, layout(1));
    assert_eq!(original.take_calls(), [Reuse]);
    Ok(())
}

#[test]
fn full_primary_refuses_a_new_layout_and_only_the_named_empty_starter_is_removed() -> Result<()> {
    const OTHER: &str = "unrelated.json";
    let mut remote = Store::existing();
    remote.other_assets(899);
    remote.insert(OTHER, starter(OTHER, 40, 0));
    let mut owners = Owners::default();
    assert!(remote.ensure(&mut owners, 0, None, None).is_err());
    assert_eq!(remote.take_calls(), [Refresh]);

    for invalid in [starter(NAME, 41, 1), starter(OTHER, 41, 0)] {
        let mut remote = Store::existing();
        remote.insert(NAME, invalid);
        let mut owners = Owners::default();
        assert!(remote.ensure(&mut owners, 0, None, None).is_err());
        assert_eq!(remote.take_calls(), [Refresh]);
    }

    let mut remote = Store::existing();
    remote.other_assets(898);
    remote.insert(OTHER, starter(OTHER, 40, 0));
    remote.insert(NAME, starter(NAME, 41, 0));
    let mut owners = Owners::default();
    assert_eq!(remote.ensure(&mut owners, 0, Some(1), None)?, layout(1));
    assert_eq!(
        remote.take_trace(),
        [
            Refresh,
            REQUIRE_REF,
            Refresh,
            REQUIRE_REF,
            Remove(41),
            Refresh,
            REQUIRE_REF,
            Build,
            Upload,
            Refresh,
            REQUIRE_REF,
            Fetch(ASSET)
        ]
    );
    let (_, rows) = remote.current_volume().unwrap();
    assert_eq!(rows.len(), 900);
    assert_eq!(rows[OTHER], starter(OTHER, 40, 0));
    Ok(())
}

#[test]
fn deletion_refuses_a_replaced_release_or_starter() {
    for (change, release, id, state) in [
        (RefreshChange::ReplaceRelease, RELEASE + 1, ASSET, "starter"),
        (RefreshChange::ReplaceStarter, RELEASE, ASSET + 1, "starter"),
        (RefreshChange::CompleteStarter, RELEASE, ASSET, "uploaded"),
    ] {
        let mut remote = Store::existing();
        remote.insert(NAME, starter(NAME, ASSET, 0));
        remote.change_on_second_refresh = Some(change);
        assert!(remote
            .ensure(&mut Owners::default(), 0, None, None)
            .is_err());
        assert_eq!(
            remote.take_trace(),
            [Refresh, REQUIRE_REF, Refresh, REQUIRE_REF]
        );
        let (current, rows) = remote.current_volume().unwrap();
        assert_eq!(current, release);
        assert_eq!(rows[NAME]["id"], id);
        assert_eq!(rows[NAME]["state"], state);
    }
}

#[test]
fn upload_readback_rejects_a_rebound_ref_even_with_the_same_release_id() {
    for upload_fault in [UploadFault::None, UploadFault::LostResponse] {
        let mut remote = Store {
            change_on_second_refresh: Some(RefreshChange::Rebind),
            upload_fault,
            ..Store::existing()
        };
        assert!(remote
            .ensure(&mut Owners::default(), 0, Some(1), None)
            .is_err());
        assert_eq!(
            remote.take_trace(),
            [Refresh, REQUIRE_REF, Build, Upload, Refresh, REQUIRE_REF]
        );
        assert_eq!(remote.current_volume().unwrap().0, RELEASE);
        assert_eq!(remote.release.borrow().body, FIRST_LAYOUT.as_bytes());
    }
}

#[test]
fn a_lost_upload_response_is_confirmed_by_reading_the_primary() -> Result<()> {
    let mut remote = Store::existing();
    remote.upload_fault = UploadFault::LostResponse;
    let mut owners = Owners::default();
    assert_eq!(remote.ensure(&mut owners, 0, Some(1), None)?, layout(1));
    assert_eq!(
        remote.take_calls(),
        [Refresh, Build, Upload, Refresh, Fetch(ASSET)]
    );
    assert_eq!(remote.ensure(&mut owners, 1, None, Some(1))?, layout(1));
    assert_eq!(remote.take_calls(), [Reuse]);
    Ok(())
}

#[test]
fn rejected_publications_recover_without_another_upload() -> Result<()> {
    for (fault, bad_readback, saved_attempt) in [
        (UploadFault::Conflict(422), false, 2),
        (UploadFault::Conflict(503), false, 2),
        (UploadFault::None, true, 1),
    ] {
        let mut remote = Store {
            upload_fault: fault,
            wrong_readback: bad_readback,
            ..Store::existing()
        };
        let mut owners = Owners::default();
        assert!(remote.ensure(&mut owners, 0, Some(1), None).is_err());
        let mut expected = vec![Refresh, Build, Upload, Refresh];
        if bad_readback {
            expected.push(Fetch(ASSET));
        }
        assert_eq!(remote.take_calls(), expected);

        remote.wrong_readback = false;
        assert_eq!(
            remote.ensure(&mut owners, 1, None, Some(saved_attempt))?,
            layout(saved_attempt)
        );
        assert_eq!(remote.take_calls(), [Fetch(ASSET), Reuse]);
    }
    Ok(())
}

#[test]
fn a_rejected_or_interrupted_receipt_does_not_repeat_a_completed_write() -> Result<()> {
    for invalid in [true, false] {
        let mut remote = Store::existing();
        if invalid {
            remote.upload_fault = UploadFault::InvalidReceipt;
        } else {
            remote.interrupt_fetch = true;
        }
        let mut owners = Owners::default();
        assert!(remote.ensure(&mut owners, 0, Some(1), None).is_err());
        let mut expected = vec![Refresh, Build, Upload];
        if !invalid {
            expected.extend([Refresh, Fetch(ASSET)]);
        }
        assert_eq!(remote.take_calls(), expected);
        remote.interrupt_fetch = false;
        assert_eq!(remote.ensure(&mut owners, 1, None, Some(1))?, layout(1));
        let mut recovery = vec![Fetch(ASSET), Reuse];
        if invalid {
            recovery.insert(0, Refresh);
        }
        assert_eq!(remote.take_calls(), recovery);
    }
    Ok(())
}

#[test]
fn exhausted_quota_stops_before_reconciliation_and_allows_a_fresh_request() -> Result<()> {
    let mut remote = Store::existing();
    remote.upload_fault = UploadFault::Quota;
    let mut owners = Owners::default();
    let failure = remote.ensure(&mut owners, 0, Some(1), None).unwrap_err();
    assert_eq!(failure.downcast_ref::<Failure>().unwrap().status, Some(429));
    assert_eq!(remote.take_calls(), [Refresh, Build, Upload]);
    assert_eq!(
        remote.ensure(&mut owners, REFRESH_NS, Some(1), None)?,
        layout(1)
    );
    assert_eq!(
        remote.take_calls(),
        [Refresh, Build, Upload, Refresh, Fetch(ASSET)]
    );
    Ok(())
}
