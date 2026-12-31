#[cfg(test)]
mod tests {
    use crate::report_cache::listing::{decode_page, Listing};
    use serde_json::{json, Value};
    use sha2::{Digest, Sha256};
    use std::{cell::Cell, collections::BTreeMap};

    const SECOND: u64 = 1_000_000_000;
    const HEAD: &str = "2026-12-14T04:03:48.752304Z";
    const OLDER: &str = "2026-12-14T04:03:47Z";

    fn row(units: bool, id: &str, created: &str) -> Value {
        let (kind, wire) = if units {
            ("unit", "raw-unit-tar.gz")
        } else {
            ("facet", "raw-singleton-tar.gz")
        };
        let stem = format!("lean-report-{kind}-v1");
        json!({
            "key": format!("{stem}-{}-{}-123-{}", id.repeat(64), "a".repeat(64), "b".repeat(40)),
            "version": format!("{:x}", Sha256::digest(format!("{stem}/{wire}"))),
            "ref": "refs/heads/dev",
            "size_in_bytes": 123,
            "created_at": created,
        })
    }

    fn key(row: &Value) -> &str {
        row["key"].as_str().unwrap()
    }

    fn with_new_source(mut row: Value) -> Value {
        let (address, _) = key(&row).rsplit_once('-').unwrap();
        row["key"] = json!(format!("{address}-{}", "c".repeat(40)));
        row
    }

    fn expected(rows: &[(&str, &Value)]) -> BTreeMap<String, String> {
        rows.iter()
            .map(|(id, row)| (id.repeat(64), key(row).to_owned()))
            .collect()
    }

    fn page(rows: Vec<Value>) -> String {
        json!({"actions_caches": rows}).to_string()
    }

    fn scan(
        listing: &mut Listing,
        units: bool,
        [started, finished]: [u64; 2],
        pages: impl IntoIterator<Item = String>,
    ) -> &BTreeMap<String, String> {
        let now = Cell::new(started);
        let mut next_page = 1;
        let mut pages = pages.into_iter().peekable();
        let entries = listing
            .refresh(
                units,
                |number| {
                    assert_eq!(number, next_page);
                    next_page += 1;
                    let body = pages.next().expect("unexpected extra page");
                    if pages.peek().is_none() {
                        now.set(finished);
                    }
                    Ok(decode_page(body.as_bytes())?)
                },
                || Ok(now.get()),
            )
            .unwrap();
        assert!(pages.next().is_none(), "scan ended before the final page");
        entries
    }

    #[test]
    fn both_families_paginate_by_rows_and_keep_the_first_key() {
        for units in [false, true] {
            let mut listing = Listing::default();
            let first = row(units, "1", HEAD);
            let duplicate = with_new_source(row(units, "1", "2026-12-14T04:03:48Z"));
            let full: Vec<_> = [first.clone(), duplicate.clone()]
                .into_iter()
                .cycle()
                .take(100)
                .collect();
            let pages = [
                json!({"total_count": 33516, "actions_caches": full}).to_string(),
                json!({"total_count": 33347, "actions_caches": [duplicate]}).to_string(),
            ];
            assert_eq!(
                scan(&mut listing, units, [0, 0], pages),
                &expected(&[("1", &first)])
            );
        }
    }

    #[test]
    fn addresses_require_the_protected_ref_version_and_matching_size() {
        let mut listing = Listing::default();
        let valid = row(false, "1", HEAD);
        let mut wrong_size = row(false, "2", HEAD);
        wrong_size["size_in_bytes"] = json!(122);
        let mut wrong_ref = row(false, "3", HEAD);
        wrong_ref["ref"] = json!("refs/pull/4/merge");
        let mut wrong_version = row(false, "4", HEAD);
        wrong_version["version"] = json!("old");
        assert_eq!(
            scan(
                &mut listing,
                false,
                [0, 0],
                [page(vec![
                    valid.clone(),
                    wrong_size,
                    wrong_ref,
                    wrong_version
                ])],
            ),
            &expected(&[("1", &valid)])
        );
    }

    #[test]
    fn wire_sizes_keep_large_integers_and_match_host_number_types() {
        let mut listing = Listing::default();
        let sizes = [
            ("1", "18446744073709551623", "18446744073709551623", true),
            ("2", "18446744073709551623", "18446744073709551624", false),
            ("3", "123", "123.0", true),
            ("4", "123", r#""123""#, false),
            ("5", "1", "true", true),
        ];
        let mut rows = Vec::new();
        let mut wanted = BTreeMap::new();
        for (id, size, wire_size, accepted) in sizes {
            let mut entry = row(true, id, HEAD);
            entry["key"] = json!(key(&entry).replace("-123-", &format!("-{size}-")));
            if accepted {
                wanted.insert(id.repeat(64), key(&entry).to_owned());
            }
            entry.as_object_mut().unwrap().remove("size_in_bytes");
            // Insert the REST token directly so a Value cannot round the integer first.
            let fields = entry.to_string();
            let fields = fields.strip_prefix('{').unwrap();
            rows.push(format!(r#"{{"size_in_bytes":{wire_size},{fields}"#));
        }
        let body = format!(r#"{{"actions_caches":[{}]}}"#, rows.join(","));
        assert_eq!(scan(&mut listing, true, [0, 0], [body]), &wanted);
    }

    #[test]
    fn full_refresh_window_starts_at_completion_and_is_bounded() {
        for (duration, window) in [
            (SECOND, 300 * SECOND),
            (480 * SECOND + 17, 480 * SECOND + 17),
            (901 * SECOND, 900 * SECOND),
        ] {
            let mut listing = Listing::default();
            let head = row(false, "1", HEAD);
            let refreshed = with_new_source(head.clone());
            let evicted = row(false, "2", HEAD);
            let older = row(false, "3", OLDER);
            let started = 10 * SECOND;
            let finished = started + duration;
            let expires = finished + window;
            scan(
                &mut listing,
                false,
                [started, finished],
                [page(vec![head.clone(); 100]), page(vec![evicted.clone()])],
            );

            let mut full = vec![refreshed.clone(); 99];
            full.push(older.clone());
            let full = page(full);
            assert_eq!(
                scan(&mut listing, false, [expires - 1; 2], [full.clone()]),
                &expected(&[("1", &refreshed), ("2", &evicted), ("3", &older)])
            );
            assert_eq!(
                scan(&mut listing, false, [expires; 2], [full, page(vec![])]),
                &expected(&[("1", &refreshed), ("3", &older)])
            );
        }
    }

    #[test]
    fn cursor_ties_continue_and_a_short_page_replaces_the_listing() {
        let mut listing = Listing::default();
        let head = row(true, "1", HEAD);
        let tied = row(true, "2", HEAD);
        let older = row(true, "3", OLDER);
        let evicted = row(true, "4", HEAD);
        scan(
            &mut listing,
            true,
            [0, 0],
            [page(vec![head.clone(), evicted])],
        );
        assert_eq!(
            scan(
                &mut listing,
                true,
                [SECOND; 2],
                [
                    page(vec![head.clone(); 100]),
                    page(vec![tied.clone(), older.clone()])
                ],
            ),
            &expected(&[("1", &head), ("2", &tied), ("3", &older)])
        );
    }

    #[test]
    fn positional_page_cannot_erase_addresses_or_advance_the_cursor() {
        let mut listing = Listing::default();
        let old = row(true, "1", HEAD);
        let incoming = row(true, "2", OLDER);
        scan(&mut listing, true, [0, 0], [page(vec![old.clone()])]);
        assert!(listing
            .refresh(true, |_| Ok(decode_page(b"[[]]")?), || Ok(SECOND))
            .is_err());
        assert_eq!(
            scan(
                &mut listing,
                true,
                [2 * SECOND; 2],
                [page(vec![incoming.clone(); 100])]
            ),
            &expected(&[("1", &old), ("2", &incoming)])
        );
    }

    #[test]
    fn failed_refresh_keeps_the_previous_entries_and_cursor_for_recovery() {
        let failures = [
            (None, false),
            (Some(r#"{"total_count":100}"#.to_owned()), false),
            (Some(page(vec![json!({})])), false),
            (Some(page(vec![])), true),
        ];
        for (second_page, clock_fails) in failures {
            let mut listing = Listing::default();
            let previous = row(false, "1", "100");
            let partial = row(false, "2", "300");
            let recovered = row(false, "3", "200");
            let older = row(false, "4", "050");
            scan(&mut listing, false, [0, 0], [page(vec![previous.clone()])]);

            let requested = Cell::new(0);
            let mut responses = [Some(page(vec![partial; 100])), second_page].into_iter();
            let result = listing.refresh(
                false,
                |number| {
                    assert_eq!(number, requested.get() + 1);
                    requested.set(number);
                    let body = responses
                        .next()
                        .expect("unexpected retry after page failure")
                        .ok_or("temporary inventory failure")?;
                    Ok(decode_page(body.as_bytes())?)
                },
                || {
                    if clock_fails && requested.get() == 2 {
                        return Err("clock sample failed".into());
                    }
                    Ok(100 * SECOND)
                },
            );
            assert!(result.is_err());
            assert_eq!(requested.get(), 2);

            assert_eq!(
                scan(
                    &mut listing,
                    false,
                    [101 * SECOND; 2],
                    [
                        page(vec![recovered.clone(); 100]),
                        page(vec![older.clone(); 100])
                    ],
                ),
                &expected(&[("1", &previous), ("3", &recovered), ("4", &older)])
            );
        }
    }

    #[test]
    fn listing_session_preserves_request_order_and_recovers_without_crossing_families() {
        use crate::report_cache::{listing_session::serve, transport::Failure};
        let query = |units, backfill| {
            json!({
                "deadline_ns": 73, "units": units, "backfill": backfill,
                "keys": [["D5.Last", "2".repeat(64)], ["missing", "3".repeat(64)],
                         ["D5.First", "1".repeat(64)], ["alias", "2".repeat(64)]]
            })
        };
        let inputs = [
            query(true, false),
            query(false, false),
            query(true, false),
            query(true, true),
        ];
        let mut output = Vec::new();
        let frames = inputs
            .into_iter()
            .map(|q| format!("{q}\n"))
            .collect::<String>();
        let mut expected_pages = [
            (
                true,
                false,
                Ok(vec![row(true, "1", HEAD), row(true, "2", HEAD)]),
            ),
            (false, false, Ok(vec![row(false, "2", HEAD)])),
            (true, false, Err(Failure::http(503))),
            (true, true, Ok(vec![row(true, "2", OLDER); 100])),
        ]
        .into_iter();
        // A failed read leaves the unit cursor intact. An older full page must
        // merge with the two previous unit identities without another GET.
        serve(frames.as_bytes(), &mut output, |deadline| {
            assert_eq!(deadline, 73);
            let (units, backfill, rows) = expected_pages.next().unwrap();
            Ok(move |family, retry, number| {
                assert_eq!((family, retry, number), (units, backfill, 1));
                Ok(decode_page(page(rows.clone()?).as_bytes())?)
            })
        })
        .unwrap();
        assert!(expected_pages.next().is_none());
        let replies: Vec<Value> = serde_json::Deserializer::from_slice(&output)
            .into_iter()
            .collect::<Result<_, _>>()
            .unwrap();
        let one = row(true, "1", HEAD);
        let two = row(true, "2", HEAD);
        let facet = row(false, "2", HEAD);
        let hits = json!([
            ["D5.Last", key(&two)],
            ["D5.First", key(&one)],
            ["alias", key(&two)]
        ]);
        assert_eq!(
            replies,
            [
                json!({"cached":hits,"present":["1".repeat(64),"2".repeat(64)]}),
                json!({"cached":[["D5.Last",key(&facet)],["alias",key(&facet)]],"present":[]}),
                json!(["read-error", "HTTP 503"]),
                json!({"cached":hits,"present":expected(&[("1",&one),("2",&two)])}),
            ]
        );
    }
}
