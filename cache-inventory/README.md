# Lean cache shard inventory

`trureturing-cache-inventory` reads a JSON object on stdin. Its `rows` object maps logical shard names to the original index rows. Each row supplies its release `version`, physical `asset`, unsigned `bytes` and lowercase hexadecimal `sha256`. Its `catalogs` object supplies the observed GitHub asset records for each referenced release. The existing compiler or report publisher validates the release tags and obtains these observations. A known missing release has an empty asset list. A missing observation is an input error.

The command invokes `chrono-host-release match-release-assets` on one release at a time. Logical rows sharing a physical asset retain their own names and metadata. If they request different physical identities, the comparison evaluates each distinct pin. The original row is returned only for a matched physical name in its release with the same size and SHA-256 bytes. Verus checks the size and byte comparison in the production selection. GitHub observations, release grouping, process invocation, JSON decoding and map lookups are exercised by native integration tests.

A successful run writes the matching subset and exits 0. Planning can use this subset. The staging and promotion callers require every requested shard. Malformed input, an unobserved release or a failed or contradictory matcher result exits 2 and emits no partial JSON.

Run `cargo test --locked` from this directory with the pinned Chrono matcher on PATH. The tests exercise aliases, cross-release filenames, conflicting expected identities, absent catalogs and incomplete evidence.
