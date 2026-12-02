# Lean dependency cache keys

The trureturing current job uses `trureturing-dependency-cache keys --repository DIR` to select its Elan and Lake dependency caches. Put the pinned `chrono-cache` on PATH. The command reads the resolved mathlib revision, raw Lean toolchain pin, FILEMAP registration and dependency archive paths. It prints the snapshot fields and appends their Actions representation to `GITHUB_OUTPUT` when set. The snapshot key includes the run ID and attempt. A failed check exits 2 before publishing the cache selection.

The Verus functions govern the cache save decision and allowed archive path bytes. Native tests exercise the input manifests, checkout-relative path validation, file hashing through Chrono Cache and multiline Actions output.
