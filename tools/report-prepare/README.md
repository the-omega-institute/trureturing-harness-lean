# Prepare scoped Lean reports

The caller owns the installation, locks and checkout for the entire request. This package takes explicit roots. The host has a separate full preparation command.

## Prepare the roots

Run `trureturing-report-prepare --targets ROOTS` in the checkout. Pass all roots together as one argument.

For frozen refresh, set `TRURETURING_FROZEN_RUNTIME` and `STRATALINT_LEAN_SCOPE_SELECTOR` to the absolute executable paths selected by the supervisor. The preparer calls that runtime with `--host-root ABS_ROOT build-report-scope ROOTS`, sets `TRURETURING_REPORT_PREPARE` to its own resolved path and clears the inherited producer DLL. Git settings, the toolchain and inheritable descriptors pass through. An invalid runtime or selector stops the request before entering the supervisor.

When the runtime variable is absent, the host must supply an absolute existing file in `STRATALINT_LEAN_PRODUCER_DLL`. A missing, empty or invalid path fails before starting the cache owner. The cache owner holds its writer lock throughout discovery and compilation. Success suppresses both child streams. On failure the preparer writes stdout followed by stderr to stderr and preserves the child status. A signal yields 128 plus the signal number.

## Compile and record under the writer lock

The three program sources come from the `lean-inspector` directory beside the selected `lean-inspector-reg` view. A private build must resolve each source to its physical staged file. An identical host copy cannot replace it. The receipt remains in the shared output directory and contains no private workspace path.

The supervisor calls `trureturing-report-prepare compile-scope-with-writer --targets ROOTS` in the physical staged checkout. Keep the workspace and both locks until it exits. Supply absolute executable paths for the following variables.

| Variable | Executable |
| --- | --- |
| `TRURETURING_COMPILER_PUBLICATION` | Publication tool supporting `report-utility-workspace --targets ROOTS` |
| `LAKE_BIN` | Selected Lake executable |
| `STRATALINT_LEAN_SCOPE_SELECTOR` | Inspector supporting `--preparation-targets` |

For a callback with a private Inspector view, the supervisor sets the internal `TRURETURING_REPORT_WORKSPACE` to its physical `ABS_ROOT/.lean-build-*/lean-inspector-reg` directory. Discovery, compilation and the receipt reader use that same view. An invalid explicit path fails before external tools run; it never falls back. When the variable is absent, the writer uses `ABS_ROOT/tools/lean-inspector-reg`. The supervisor must replace any inherited value with its own selection and retain the view and guards until the whole inner command and its descendants exit. The path does not grant writer or installation authority. Each callback can retire its view after completion; program outputs and the path-free memo stay under the checkout’s shared `.lake`.

The writer requests one scoped utility workspace from the publication tool. Both preparation and report discovery require the ordered module list to contain every requested root. They convert the utility and scope input maps to the arrays that `leanInspector/reportScope` consumes. Lake receives the independent roots and the full registered module list. The writer saves the canonical utility array for compilation and the receipt reader. The writer checks the returned modules, dependencies and paths before passing the same file to the selector. It checks the selector’s ordered targets and explicit roots before invoking Lake. The build and recorder retain the same private scope and utility inputs until the reader exits. Children inherit the toolchain and Git settings with `FULL_BUILD=0`.

The recorder checks the compiler artifacts, source files, native objects, link traces and executables of `reportWorkspace`, `reportInspector` and `inputDiscovery`. The reader executable always gets a fresh digest. An unchanged file identity and matching output hash allow reuse for the other two programs. Only a successful reader exit and unchanged inputs permit atomic replacement of `.lake/build/lean-inspector/producer/report-program-hashes.json`. A failed check preserves the existing memo.

## Produce a private batch

Run `trureturing-report-prepare produce-scoped-report ROOTS ABS_BATCH` in the physical checkout after preparation. Use the same frozen runtime and selector. The selected Inspector installation must also contain the sibling `trureturing-compiler-publication`. An unset or empty `LAKE_BIN` selects the first executable `lake` on the worker’s PATH. The selected path must be absolute. Discovery and the module build use the same selection through separate runtime calls.

Give the producer exclusive access to a private physical batch directory. It checks the roots and destination before invalidating any previous attestation. It discovers the scope, captures inputs on both sides of the module build, aggregates the module archives, then verifies provenance, rows and statement materials against a fresh capture. Keep batch files, logs and activity outputs separate from registered inputs and canonical reports.

The producer installs the checksum, input attestation, provenance and materials before `report.json`. Each rename is atomic. Readers must wait for the entire command. On replacement failure the producer reverses completed steps. If recovery fails, keep the reported `.previous-` directory. Interruption can leave a partial set.

The default log directory is `ABS_BATCH/report.json.logs`. Override it with `STRATALINT_LEAN_REPORT_LOG_DIR`. The optional `STRATALINT_INSPECTOR_ACTIVITY` points to a separate activity file. After publication the producer writes `work.json` and emits `LEAN_INSPECTOR_SCOPED_WORK` and `SCOPED_LEAN_REPORT` with the report path and digest. The work summary reports the selected module count and the number of distinct modules extracted. Build stdout and stderr are retained as bytes. Invalid extraction events still fail the command. A later log failure can leave new files in place. Only exit 0 authorizes the caller to use them. Invalid invocation returns 64. Data and I/O failures return 2. The parent handles ledger alignment.

Verus checks the routing, status, membership and publication decisions on supplied observations. Rust handles filesystem and process I/O, decoding, hashing and recovery. The process tests use controlled external programs. Real installation and locking need separate integration checks.
