#![cfg(not(verus_keep_ghost))]
//! Fixed cache keys and ordered service replies. No API or blob access.
use super::{
    after_probe, assigned, plan, recover, upload, Family::*, Plan::*, Selection, Stage::*,
};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};

const ID: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
const OTHER: &str = "bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";
const SHA: &str = "bef57ec7f53a6d40beb640a780a639c83bc29ac8a9816f1fc6c5c6dcd93c4721";
const NEW: &str = "1111111111111111111111111111111111111111";
const OLD: &str = "2222222222222222222222222222222222222222";
const FACET: &str = "48ebd532a5c894ba2788d1095a78d09767d4341dbd3a9c79d196056ec4bf25d2";
const UNIT: &str = "48b95d48eb49b56dc6db953338d5affa06fff5b2c36c2ec9f35e3548e90284a1";
const CATALOG: &str = "4931b05eef323f2417a53e3cd1c52ce4e07879068405a47e8990590cefcad2e6";

fn row(key: &str, version: &str) -> Value {
    json!({"key":key,"version":version,"ref":"refs/heads/dev","size_in_bytes":6})
}

fn full(first: Value) -> Value {
    let mut rows = vec![json!({"ref":"refs/pull/1/merge"}); 100];
    rows[0] = first;
    json!({"actions_caches":rows, "total_count":1})
}

#[test]
fn lookup_mode_compares_distinct_inputs_with_the_probed_page_count() {
    assert_eq!(plan(Facet, 128, true, true), Prefix);
    assert_eq!(plan(Unit, 129, false, true), Whole);
    assert_eq!(plan(Unit, 129, true, false), PerInput);
    assert_eq!(plan(Facet, 129, false, false), Whole);
    assert_eq!(plan(Facet, 129, true, false), PerInput);
    assert_eq!(plan(Facet, 129, false, true), Probe);
    assert_eq!(plan(Facet, 129, true, true), Probe);
    for total in [None, Some(12_900), Some(1 << 53)] {
        assert_eq!(after_probe(129, total), Whole);
    }
    assert_eq!(after_probe(129, Some(12_901)), PerInput);
}

#[test]
fn prefix_hit_requires_the_same_protected_key_before_url_reuse() {
    let first = format!("lean-report-facet-v1-{ID}-{SHA}-6-{NEW}");
    let hint = format!("lean-report-facet-v1-{ID}-{SHA}-6-{OLD}");
    assert_eq!(Facet.domain().version, FACET);
    assert_eq!(
        Facet.prefix(ID).unwrap(),
        format!("lean-report-facet-v1-{ID}-")
    );
    assert!(Selection::prefix(Facet, OTHER, &hint).is_none());
    assert!(Selection::prefix(Unit, ID, &hint).is_none());
    assert!(Selection::prefix(Facet, ID, &format!("{hint}-extra")).is_none());
    let mut shadow = row(&hint, FACET);
    shadow["ref"] = json!("refs/pull/5/merge");
    let mut wrong = row(&hint, FACET);
    wrong["size_in_bytes"] = json!(7);
    let mut search = Selection::prefix(Facet, ID, &hint).unwrap();
    assert!(search
        .page(&json!({"actions_caches":[shadow,wrong,row(&hint,UNIT),row(&first,FACET)]}))
        .unwrap());
    let hits = search.finish();
    assert_eq!(hits.len(), 1);
    assert!(!hits[0].reuse);
    assert!(!hits[0].exact(Some(&hint)));
    assert!(hits[0].exact(Some(&first)));

    let mut search = Selection::prefix(Facet, ID, &hint).unwrap();
    assert!(!search.page(&full(row(&first, FACET))).unwrap());
    assert!(search
        .page(&json!({"actions_caches":[row(&hint,FACET),row(&first,FACET)]}))
        .unwrap());
    let hits = search.finish();
    assert_eq!(hits.len(), 1);
    assert!(hits[0].reuse && hits[0].exact(Some(&hint)));
    assert_eq!(hits[0].source, OLD);
}

#[test]
fn full_inventory_preserves_page_order_and_stops_on_a_short_page() {
    let first = format!("lean-report-unit-v1-{OTHER}-{SHA}-6-{NEW}");
    let last = format!("lean-report-unit-v1-{ID}-{SHA}-6-{OLD}");
    let mut search = Selection::whole(Unit, &[ID.into(), OTHER.into(), ID.into()]).unwrap();
    assert_eq!(search.request_prefix(), "lean-report-unit-v1-");
    assert!(!search.page(&full(row(&first, UNIT))).unwrap());
    let older = row(&first.replace(NEW, OLD), UNIT);
    let short = json!({"total_count":800, "actions_caches":[older, row(&last, UNIT)]});
    assert!(search.page(&short).unwrap());
    assert!(search.page(&Value::Null).unwrap());
    let hits = search.finish();
    assert_eq!(
        hits.iter().map(|h| h.key.as_str()).collect::<Vec<_>>(),
        [first.as_str(), last.as_str()]
    );
    assert!(hits.iter().all(|h| !h.reuse));

    let mut search = Selection::whole(Unit, &[OTHER.into()]).unwrap();
    assert!(!search.page(&full(row(&first, UNIT))).unwrap());
    assert!(search.page(&json!({"actions_caches":"broken"})).is_err());
    assert_eq!(search.finish()[0].key, first);
    let mut one = Selection::one(Unit, ID).unwrap();
    assert!(one.page(&full(row(&last, UNIT))).unwrap());
    assert!(one.done());
    assert_eq!(one.finish()[0].key, last);
    assert!(Selection::whole(Unit, &[]).unwrap().done());
    assert!(Selection::whole(Unit, &[ID.into(), OLD.into()]).is_err());
}

#[test]
fn malformed_pages_fail_only_when_reached_and_unrequested_rows_never_authorize_a_hit() {
    let mut search = Selection::one(Unit, ID).unwrap();
    let foreign = format!("lean-report-unit-v1-{OTHER}-{SHA}-6-{NEW}");
    let page =
        json!({"actions_caches":[row(&foreign, UNIT), {"version":UNIT, "ref":"refs/heads/dev"}]});
    assert_eq!(search.page(&page), Err("Invalid protected inventory key"));
    assert!(search.finish().is_empty());
    let mut search = Selection::one(Unit, ID).unwrap();
    assert!(search.page(&json!({"actions_caches":[null]})).is_err());
    let mut search = Selection::catalog(ID, Some(&[OLD.into()])).unwrap();
    let wrong = format!("lean-report-catalog-v1-{ID}-{SHA}-6-{NEW}");
    assert!(search
        .page(&json!({"actions_caches":[row(&wrong,CATALOG)]}))
        .unwrap());
    assert!(search.finish().is_empty());
}

#[test]
fn catalog_keeps_the_first_key_for_each_requested_origin() {
    let first = format!("lean-report-catalog-v1-{ID}-{SHA}-6-{NEW}");
    let last = format!("lean-report-catalog-v1-{ID}-{SHA}-6-{OLD}");
    assert_eq!(Catalog.domain().version, CATALOG);
    let mut search = Selection::catalog(ID, Some(&[OLD.into(), NEW.into(), NEW.into()])).unwrap();
    assert_eq!(
        search.request_prefix(),
        format!("lean-report-catalog-v1-{ID}-")
    );
    assert!(!search.page(&full(row(&first, CATALOG))).unwrap());
    let tail = json!({"actions_caches":[
        row(&first.replace(SHA, OTHER), CATALOG),
        row(&last.replace(ID, OTHER), CATALOG),
        row(&last, CATALOG),
        null
    ]});
    assert!(search.page(&tail).unwrap());
    let hits = search.finish();
    assert_eq!(hits.len(), 2);
    assert_eq!(hits[0].key, first);
    assert_eq!(hits[1].key, last);
    let mut unpinned = Selection::catalog(ID, None).unwrap();
    assert!(unpinned.page(&full(row(&first, CATALOG))).unwrap());
    assert_eq!(unpinned.finish()[0].source, NEW);
    assert!(Selection::catalog(ID, Some(&[])).unwrap().done());
    assert!(Selection::catalog(ID, Some(&[ID.into()])).is_err());
    assert!(assigned(Catalog, ID, &last, None).is_err());
    assert!(assigned(Catalog, ID, &last, Some(NEW)).is_err());
    assert!(assigned(Catalog, ID, &last, Some(OLD))
        .unwrap()
        .exact(Some(&last)));
}

#[test]
fn wide_decimal_addresses_remain_visible_only_on_the_original_reader() {
    use crate::report_inventory::addresses;
    let mut search = Selection::one(Unit, ID).unwrap();
    let mut rows = vec![];
    for size in ["9007199254740992", "18446744073709551616"] {
        let key = format!("lean-report-unit-v1-{ID}-{SHA}-{size}-{NEW}");
        let mut wide = row(&key, UNIT);
        wide["size_in_bytes"] = json!(size);
        assert_eq!(
            addresses(json!([true, null, [wide]])).unwrap(),
            json!(["replace", [[ID, key]]])
        );
        assert!(assigned(Unit, ID, &key, None).is_err());
        wide["size_in_bytes"] = json!(size.parse::<f64>().unwrap());
        rows.push(wide);
    }
    let key = format!("lean-report-unit-v1-{ID}-{SHA}-6-{NEW}");
    let mut text = row(&key, UNIT);
    text["size_in_bytes"] = json!("6");
    rows.push(text);
    assert!(search.page(&json!({"actions_caches":rows})).unwrap());
    assert!(search.finish().is_empty());
    assert!(assigned(Unit, OTHER, &key, None).is_err());
    assert!(assigned(Unit, ID, &key.replace(NEW, &"A".repeat(40)), None).is_err());
    let max_key = key.replace("-6-", "-9007199254740991-");
    let max = assigned(Unit, ID, &max_key, None).unwrap();
    assert_eq!(max.bytes, (1 << 53) - 1);
    let wide_hint = key.replace("-6-", "-18446744073709551616-");
    let mut search = Selection::prefix(Unit, ID, &wide_hint).unwrap();
    assert!(search
        .page(&json!({"actions_caches":[row(&key,UNIT)]}))
        .unwrap());
    let hits = search.finish();
    assert!(hits[0].exact(Some(&key)) && !hits[0].reuse);
    assert!(assigned(Unit, ID, &key.replace("-6-", "-06-"), None).is_err());
}

#[test]
fn only_exact_measured_bytes_confirm_an_existing_or_contended_write() {
    assert_eq!(Unit.domain().version, UNIT);
    for (family, prefix) in [
        (Unit, "lean-report-unit-v1"),
        (Catalog, "lean-report-catalog-v1"),
    ] {
        let key = format!("{prefix}-{ID}-{SHA}-6-{NEW}");
        let hit = upload(family, ID, SHA, 6, NEW, 6).unwrap();
        assert_eq!(hit.key, key);
        assert_eq!(hit.id, ID);
        assert!(!hit.exact(None));
        assert!(!hit.exact(Some(&key.replace(NEW, OLD))));
        assert!(hit.exact(Some(&key)));
        assert!(hit.verified(6, &format!("{:x}", Sha256::digest(b"abcdef"))));
        assert!(!hit.verified(6, &format!("{:x}", Sha256::digest(b"broken"))));
        assert!(!hit.verified(5, SHA));
        assert!(!hit.verified(7, SHA));
    }
    assert!(recover(Reserve, None));
    assert!(recover(Reserve, Some(409)));
    assert!(recover(Finalize, None));
    assert!(recover(Finalize, Some(500)));
    assert!(recover(Upload, Some(409)));
    assert!(!recover(Upload, Some(500)));
    assert!(!recover(Upload, Some(429)));
    assert!(!recover(Upload, None));
    assert!(upload(Facet, ID, SHA, 6, NEW, 6).is_err());
    assert!(upload(Unit, ID, SHA, 6, NEW, 7).is_err());
    assert!(upload(Unit, ID, SHA, 0, NEW, 0).is_err());
    assert!(upload(Unit, ID, SHA, 1 << 53, NEW, 1 << 53).is_err());
}
