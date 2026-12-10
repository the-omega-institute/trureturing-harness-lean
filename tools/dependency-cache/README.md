# Lean dependency cache keys

The trureturing current job uses `trureturing-dependency-cache keys --repository DIR` to select its Elan and Lake dependency caches. Put the pinned `chrono-cache` on PATH. The command reads the resolved mathlib revision, raw Lean toolchain pin, FILEMAP registration and dependency archive paths. It prints the snapshot fields and appends their Actions representation to `GITHUB_OUTPUT` when set. The snapshot key includes the run ID and attempt. A failed check exits 2 before publishing the cache selection.

Callers that require both cache layers to be registered pass `--check-project-paths` to `keys`. This validates the project paths under `.lake/build` before emitting the dependency and Elan keys.

The Verus functions govern the cache save decision, archive path bytes and the separator at the end of the selected path root. Native tests exercise the input manifests, checkout-relative path validation, file hashing through Chrono Cache and multiline Actions output.

The current job passes the matched Actions key and outcome to
`trureturing-dependency-cache restore --repository DIR --dependency-key KEY --dependency-outcome OUTCOME`.
A hit requires a successful restore, the selected mathlib and platform partition, a snapshot run and attempt, and a Lake packages directory. The command writes the checkout stamp and reports the accepted key. A valid input digest in the snapshot also records its provenance for a later save. Skipped restores keep local packages. Rejected restores discard the supplied package directory. An already adopted PR artifact bound to this checkout and attempt takes precedence.

Verus checks the production restore decision against the observed action outcome, key, partition and directory status. The native tests exercise key parsing, directory and record operations, adoption identity and the Actions receipt.

The Lean analysis workflow also passes `--project-key KEY --project-outcome OUTCOME` after the dependency arguments. The project receipt reports the snapshot key requested for this run and the key actually matched. A successful project restore removes retired report files directly inside the two report directories and retains the other build products. The command appends `STRATALINT_ACTIONS_CACHE_SEEDED=1` to `GITHUB_ENV` on a project hit and `0` on a miss. An already adopted preparation returns before either layer is changed or the flag is written.

The publication verifier invokes `release-handoff --repository DIR` with the handoff mode (`HANDOFF`), shard availability (`AVAILABLE`), shard completion (`COMPLETE`), resumed shard count (`RESUMED`) and both layers' matched keys and outcomes. The command checks the mode against the shard observations and partial-build sentinel. When both counts are zero it restores both Actions layers. With shards or resumed progress it restores only dependencies. A complete shard seed appends the final seed flag. An inconsistent handoff exits 1 before restore. An unknown non-resumed mode exits 2.

The Lean analysis fixture's three Actions restores consume the Elan key and the
archive path lists, per-run keys and restore prefixes for both cache layers.
Use `keys --repository DIR --with-project` for those fields. Both registrations
must pass before the command appends anything to Actions output. The project
snapshot key uses the same partition, run and attempt as the dependency key.

Use `keys --repository DIR --layer project` to select the host's registered
project paths under `.lake/build`. The command writes the shared partition
fields, project path, run key, restore prefix and sorted archive paths.
The dependency registration may be absent. A bad project registration or an
unknown layer exits 2 before the command appends to `GITHUB_OUTPUT`.
Use `--layer dependency` for the default dependency selection.
