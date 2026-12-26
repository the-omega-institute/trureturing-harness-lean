# Prepare explicit Lean report roots

From the host checkout, `trureturing-report-prepare --targets ROOTS` prepares the producer DLL and passes the original nonempty roots argument to the existing cache owner. Both `make lean-report-prepare LEAN_TARGETS=...` and a frozen refresh batch use this scoped stage. The host retains its separate full-build policy.

The host may supply an absolute existing file in `STRATALINT_LEAN_PRODUCER_DLL`. An empty or absent setting selects the standard .NET project and builds its Release DLL. The process inherits the selected scope reader, donor and lock settings. The cache owner holds its writer lock while discovering and compiling the scope. Successful preparation suppresses the cache child's two streams. On failure their text is replayed to stderr in stdout/stderr order, and the process preserves the child status. A terminating signal yields 128 plus the signal number.

`src/policy.rs` verifies the producer-build decision and the mapping from POSIX process results to exit codes. The process runner supplies exit observations. The filesystem supplies the resolved checkout, file type, paths and temporary streams. .NET, the host's cache guard, workspace, scope discovery and Lake supply their respective build results.

## Inside scoped preparation

The writer can call `trureturing-report-prepare --scope-targets ROOTS` from the staged repository after Lake runs `leanInspector/reportScope`. Pass the original request separately from the single UTF-8 Lake JSON document on stdin. Set `STRATALINT_LEAN_SCOPE_SELECTOR` to the absolute, independently resolved Inspector executable. This internal command does not acquire a lock, build the producer, run Lake or publish a receipt. The caller must keep its existing writer across discovery, selection, build and recording. The public `--targets` path still delegates to the installed cache owner.

The preparer expands the registered Lean sources in `lean-report-inputs.json`. Each request root must appear in the returned report. The report rows must exactly match the registered members of the dependency rows, including paths and imports. Dependency-only sources may come from outside the report set. The preparer passes the checked bytes to the selector with `--preparation-targets`. The selector owns import pruning, independent utility targets and audit enrollment.

On success stdout contains the selector's ordered JSON list of `+Module` arguments. The preparer checks its shape, target namespace and explicit roots. It trusts the selected Inspector for the choice of implicit targets. Selector stderr passes through. A failed selector returns its exit code or 128 plus its signal with no target list. Invalid data and launch failures return 2. Invalid invocation returns 64.

Verus proves the membership decision for the supplied per-name observations and the inventory's path component, byte and required-match decisions. Rust supplies JSON decoding, grammar, order and equality checks, the union of names and the observations from the filesystem. The writer supplies a stable workspace and the pinned executable.

## Recording prepared programs

After a successful scoped build, the writer runs `trureturing-report-prepare record-prepared` in the same physical repository root. Keep the staged workspace, the toolchain environment and the cache writer alive until it returns. The command uses `LEAN` (or `lean` on PATH) with `--print-prefix`. It starts the built `reportWorkspace` only after checking the executable, its Lake trace, its hash sidecar and its byte digest. The reader receives the Inspector Reg workspace and toolchain root as separate arguments. Each query and response is one line of JSON.

The reader supplies module locations, compiled headers, file hashes and the compiler and native build settings. The recorder verifies source and compiler artifacts, import order, native object and link evidence for reportWorkspace, reportInspector and inputDiscovery. An ordinary trace must also match its labels. For a synthetic trace the recorder reconstructs the expected dependency hash. Only a matching file identity and output hash can skip a fresh digest of reportInspector or inputDiscovery. The reader itself always gets a fresh byte check.

Success returns 0 without a result on stdout. Once the reader exits successfully and the observed inputs remain current, the recorder atomically replaces `.lake/build/lean-inspector/producer/report-program-hashes.json` with those two records. A failed check, reader or publication returns 2 with a diagnostic on stderr. The previous memo remains in place. An absent or unreadable memo causes fresh verification.

Verus checks the Lake hash alphabet, import mode, ordinary and synthetic trace decisions, eligibility for a memo hit and the final publication gate. The caller supplies the stable workspace and pinned compiler. The OS supplies file stamps and atomic rename. Rust performs JSON decoding, file and process I/O, ordered trace reconstruction and hash calculations. The writer must still route the full build through this operation before enabling a new host selection.
