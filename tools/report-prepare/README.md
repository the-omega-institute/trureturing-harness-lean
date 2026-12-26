# Prepare explicit Lean report roots

From the host checkout, pass one nonempty roots argument to `trureturing-report-prepare --targets ROOTS`. This command delegates the whole request to the selected cache owner. The host retains its separate full-build policy.

For frozen refresh, set `TRURETURING_FROZEN_RUNTIME` to the absolute executable of the supervisor that owns the installation. Set `STRATALINT_LEAN_SCOPE_SELECTOR` to the absolute executable selected from the pinned Inspector. An empty, relative, missing or unusable selection returns 2 before entering the supervisor. The preparer invokes that runtime once with `--host-root ABS_ROOT build-report-scope ROOTS` from the same checkout. It passes its own resolved path in `TRURETURING_REPORT_PREPARE`, removes any inherited producer DLL setting and retains the selector, Git settings, toolchain and inherited descriptors. The supervisor holds the locks and calls the inner writer command described below. The caller supplies trusted paths and a stable installation.

When the runtime variable is absent, the host may supply an absolute existing file in `STRATALINT_LEAN_PRODUCER_DLL`. An empty or absent setting selects the standard .NET project and builds its Release DLL. The process inherits the selected scope reader, donor and lock settings. The cache owner holds its writer lock while discovering and compiling the scope. Successful preparation suppresses the cache child's two streams. On failure their text is replayed to stderr in stdout/stderr order, and the process preserves the child status. A terminating signal yields 128 plus the signal number.

`src/policy.rs` verifies the route from runtime presence and executable checks, the producer-build decision and the mapping from POSIX process results to exit codes. The process runner supplies exit observations. The filesystem supplies the resolved checkout, file type, paths and temporary streams. .NET, the host's cache guard, workspace, scope discovery and Lake supply their respective build results.

## Inside scoped preparation

The writer can call `trureturing-report-prepare --scope-targets ROOTS` from the staged repository after Lake runs `leanInspector/reportScope`. Pass the original request separately from the single UTF-8 Lake JSON document on stdin. Set `STRATALINT_LEAN_SCOPE_SELECTOR` to the absolute, independently resolved Inspector executable. This internal command does not acquire a lock, build the producer, run Lake or publish a receipt. The caller must keep its existing writer across discovery, selection, build and recording. The public `--targets` path still delegates to the installed cache owner.

The preparer expands the registered Lean sources in `lean-report-inputs.json`. Each request root must appear in the returned report. The report rows must exactly match the registered members of the dependency rows, including paths and imports. Dependency-only sources may come from outside the report set. The preparer passes the checked bytes to the selector with `--preparation-targets`. The selector owns import pruning, independent utility targets and audit enrollment.

On success stdout contains the selector's ordered JSON list of `+Module` arguments. The preparer checks its shape, target namespace and explicit roots. It trusts the selected Inspector for the choice of implicit targets. Selector stderr passes through. A failed selector returns its exit code or 128 plus its signal with no target list. Invalid data and launch failures return 2. Invalid invocation returns 64.

Verus proves the membership decision for the supplied per-name observations and the inventory's path component, byte and required-match decisions. Rust supplies JSON decoding, grammar, order and equality checks, the union of names and the observations from the filesystem. The writer supplies a stable workspace and the pinned executable.

## Scoped build under an existing writer

The cache supervisor invokes `trureturing-report-prepare compile-scope-with-writer --targets ROOTS` in the physical staged checkout. Pass the whitespace-separated roots as one argument. Keep the workspace, common build lock and cache writer until this command exits. The preparer never acquires or releases these locks and requires no new file descriptor. Resolve the following executables before entry.

| Variable | Required executable |
| --- | --- |
| `TRURETURING_COMPILER_PUBLICATION` | Absolute path to the publication tool supporting `lean-utility-input --with-scope --targets ROOTS` |
| `LAKE_BIN` | Absolute path to the selected executable Lake |
| `STRATALINT_LEAN_SCOPE_SELECTOR` | Absolute path to the Inspector supporting `--preparation-targets` |

Children inherit the toolchain and Git environment with `FULL_BUILD=0`. Discovery ignores inherited scope and utility filenames. The preparer checks the registered roots before calling publication with sorted, unique names. It retains the first utility line including its newline and passes both JSON arrays, the roots and all registered report names to `leanInspector/reportScope` in `tools/lean-inspector-reg`. It checks the returned file and uses the same target selection as `--scope-targets`.

Lake builds `leanInspector/inputDiscovery`, `leanInspector/reportInspector`, `leanInspector/reportWorkspace` and the selected module targets. The build and recorder share the same private `STRATALINT_INSPECTOR_SCOPE_FILE` and `STRATALINT_INSPECTOR_UTILITY_INPUT` until the reader terminates. Recording is mandatory. The later report facet owns report formatting and module inputs.

Publication and discovery replay failed output to stderr in stdout then stderr order, with text decoding and newline normalization. Selector diagnostics pass through. Lake build stdout and stderr stay separate for the supervisor. A failed stage stops the request with its exit code or 128 plus its signal. Usage errors return 64. Launch, data and recording failures return 2. Only a verified, published receipt returns 0.

The production Verus policy checks the stage transition and preservation of failed status. Rust supplies the actual subprocess results and file observations. The Rust process tests use doubles for all external tools. Installed package selection, real Lake inputs and supervisor activation require their own verification.

## Recording prepared programs

The scoped writer calls the recorder directly. For an already prepared build, `trureturing-report-prepare record-prepared` invokes the same recorder from the physical repository root. Keep the staged workspace, the toolchain environment and the cache writer alive until it returns. The command uses `LEAN` (or `lean` on PATH) with `--print-prefix`. It starts the built `reportWorkspace` only after checking the executable, its Lake trace, its hash sidecar and its byte digest. The reader receives the Inspector Reg workspace and toolchain root as separate arguments. Each query and response is one line of JSON.

The reader supplies module locations, compiled headers, file hashes and the compiler and native build settings. The recorder verifies source and compiler artifacts, import order, native object and link evidence for reportWorkspace, reportInspector and inputDiscovery. An ordinary trace must also match its labels. For a synthetic trace the recorder reconstructs the expected dependency hash. Only a matching file identity and output hash can skip a fresh digest of reportInspector or inputDiscovery. The reader itself always gets a fresh byte check.

Success returns 0 without a result on stdout. Once the reader exits successfully and the observed inputs remain current, the recorder atomically replaces `.lake/build/lean-inspector/producer/report-program-hashes.json` with those two records. A failed check, reader or publication returns 2 with a diagnostic on stderr. The previous memo remains in place. An absent or unreadable memo causes fresh verification.

Verus checks the Lake hash alphabet, import mode, ordinary and synthetic trace decisions, eligibility for a memo hit and the final publication gate. The caller supplies the stable workspace and pinned compiler. The OS supplies file stamps and atomic rename. Rust performs JSON decoding, file and process I/O, ordered trace reconstruction and hash calculations. Testing this program alone does not certify the installed supervisor or the lifetime of its locks.

## Discovering inputs for a scoped report

After preparation, the frozen report caller can run `trureturing-report-prepare discover-report-scope ROOTS ABS_PRIVATE_DIR` in the physical staged checkout. Supply the roots as a single argument. The destination must be absent under a private, stable parent. Keep the checkout and the selected installations stable until the command exits. Set absolute executable paths in `TRURETURING_FROZEN_RUNTIME`, `LAKE_BIN` and `STRATALINT_LEAN_SCOPE_SELECTOR`. The caller selects the exact Inspector installation. Both its `bin/trureturing-scoped-report` and its sibling `trureturing-compiler-publication` must be present at their physical paths.

Discovery reads one workspace from the sibling's `report-utility-workspace --targets ROOTS`. It checks that the workspace covers the normalized roots and sends all registered modules, the roots and the ordered utility rows to Lake. The runtime receives `--host-root ABS_ROOT prebuilt -- ABS_LAKE -d ABS_REG script run leanInspector/reportScope ABS_REQUEST ABS_OUT`. Both commands inherit the Git and toolchain settings and open inheritable descriptors. They receive `FULL_BUILD=0` with previous scope, utility and producer selections removed.

On success the directory appears atomically with the canonical `scope-request.json`, Lake's checked `selected-modules.json` unchanged, canonical `utility-input.json` and the two phases' raw streams and exit logs under `logs/`. Canonical files have sorted keys, spaced separators, uppercase UTF-16 escapes for supplementary characters and a final newline. Progress goes to stderr. A failed child stops discovery and replays stdout followed by stderr. Verus checks that only zero continues, exits 1 through 125 keep their value and signals or higher exits yield 1. Data, launch and filesystem failures return 2. Invalid invocation returns 64. A failure leaves any existing destination intact.

The caller owns the successful directory and its lifetime. This entry does not take a build writer, run the preparation selector, build `:moduleReports`, verify or publish a report, or update the ledger. Those stages require separate evidence. The Rust fixtures use process doubles for publication and the runtime.

## Building the selected module reports

Run `trureturing-report-prepare build-scoped-reports ROOTS ABS_DISCOVERY ABS_WORK` in the same checkout, using the original roots and the physical discovery directory. Keep both that directory and the new work path under a private, stable parent. Use the same installed executables as discovery. The caller owns the files and the lifetime of the workspace.

The preparer checks the membership and utility rows, expands the current registration and sends a JSON request on stdin to the selected Inspector with `--capture-inputs -- ABS_ROOT`. The registration must include `report_execution`. System and machine names come from the local kernel. The Inspector observes file digests and environment values. The preparer checks the reply against the requested scope, configuration, selected utilities and execution keys.

After the first capture, the preparer creates the work directory. It copies the selection there, starts fresh module, native and phase logs and sends `--host-root ABS_ROOT prebuilt -- ABS_LAKE -d ABS_REG build :moduleReports` to the runtime. The child receives the two original discovery paths in `STRATALINT_INSPECTOR_SCOPE_FILE` and `STRATALINT_INSPECTOR_UTILITY_INPUT`. The three activity variables point to `module-work.jsonl`, `native-work.jsonl` and `native-phases.jsonl`. The supervisor owns the locks. Lake owns its cache and the actual module archives.

A failed build retains its streams, raw exit log and activity files. It follows discovery's report status mapping and skips the second capture. Capture, consistency and I/O failures return 2. Retry with a fresh work path. A successful build requires another independent capture, including fresh registration expansion. Only exit 0 authorizes the caller to use the first observation in `captured-inputs.json`. The preparer installs that file without overwriting an existing entry. Verus checks the decision from the child status, file stability and equality observations, and the lowercase hex grammar. Rust supplies the observations and compares parsed JSON values.

This command does not aggregate, validate or publish a report. Publication still requires a fresh independent check. The package tests use Rust process doubles and do not certify installed facets or lock ownership.

## Assembling a private scoped bundle

After a successful module build, run `trureturing-report-prepare aggregate-scoped-reports ABS_WORK ABS_PRIVATE_ZIP` in the same physical checkout. Keep that work directory, the module cache and the selected Inspector stable. Use a new private destination and a separate optional `STRATALINT_INSPECTOR_ACTIVITY` log. The caller must check the exit status before using the destination.

The assembler request takes the ordered identities from `captured-inputs.json`. For each selected module, open its three-member archive in `.lake/build/lean-inspector/modules`. Check the regular members, row shape, module binding and origin fields. Lake and the producer own cached row validation and material addresses. Aggregation retains the original origin even when its well-formed digest differs from the row. The later publication verifier must check that digest independently.

The preparer spools canonical rows and raw deflate streams on the destination volume. For template numbers outside the integer representation it preserves the producer’s single-line v4 row or fails if that envelope is missing. Equal material names reuse the first stream only when CRC and uncompressed size agree. The resulting material archive is sorted, with fixed timestamps and regular 0644 entries. ZIP headers can differ from the original writer because the streaming writer uses data descriptors. The compressed material payloads remain unchanged.

The selected Inspector receives `ABS_REQUEST ABS_REPORT` with the row file on stdin. Its sidecar command receives `--write-scoped-sidecars -- ABS_REPORT` with the first observation and module origins on stdin. Require successful completion and the exact acknowledgement `written` followed by LF. The preparer checks the input stamps again and installs the five stored members without replacing an existing destination. It then records optional aggregate activity and prints module and declaration counts. The activity file must be regular and distinct from the selected Inspector, input files and installed ZIP. An error writing either diagnostic after installation can leave a private ZIP without authorizing its consumption. Data and I/O failures return 2. Invocation errors return 64.

Verus checks member admission, material collision and completion decisions. The pinned assembler, serializer, archive libraries, filesystem observations and real compiler inputs are trusted at this boundary. Process tests substitute the assembler and sidecar writer. Private assembly does not publish, update the ledger or replace the later independent capture and validation.

## Checking the ordinary scoped report before private handoff

Run `trureturing-report-prepare stage-scoped-report ROOTS ABS_DISCOVERY ABS_WORK` from the same checkout. Use the original roots as one argument and the private discovery directory from the same invocation. Keep the first capture in `ABS_WORK/captured-inputs.json`. Give aggregation the destination `ABS_WORK/scoped-report.zip`. Require success of each preceding command and use a fresh work directory for each attempt.

The preparer copies only the five expected nonempty files from that ZIP into a temporary directory inside the work directory. It retains the original report basename. It takes a fresh third observation through the selected Inspector, reusing the registered inputs, scope and utility checks from the module build. The provenance must describe ordinary production with one origin per selected module. The recorded inputs and first capture must both match the fresh observation. The same Inspector receives `--verify-captured-inputs -- ABS_REPORT` with schema, report digest, recorded inputs, current capture and expected first capture on stdin. It checks the named checksum and input attestation. Only exit 0 with exactly `accepted` plus LF can advance.

For ordinary reports the selected Inspector streams canonical rows through `--read-canonical-report -- ABS_REPORT stratalint-scoped-lean-report-v2`. A second process runs `--verify-captured-rows`. It receives the selected utilities, ordered identities and one row with its origin per line. Require one `accepted` response followed by LF for each row and successful completion with no extra output from either process. On early failure the preparer closes the pipes and reaps both children.

The preparer uses the same directory, row and statement readers as the compiled judge runtime and report publisher. The row's single-module digest must match its origin. Each declaration must match the type bytes and the identity bound to its source path, kind and key, even for a shared material. Read each referenced member through EOF. Reject missing, duplicate and unused materials. Verus checks the reader policies and the final decision from child completion and distinct address counts. Rust supplies the filesystem, hashing and process observations.

The preparer checks input stamps and compares all five SHA-256 digests across validation. On success it moves the directory to `ABS_WORK/staged` without replacing any entry, returns 0 and writes no stdout. Data, child and I/O failures return 2. Wrong arguments return 64. Verus checks archive member admission, origin counts, capture equality decisions and successful acknowledgement with stable observations. File identity, hashing, archive parsing and the selected Inspector remain trusted observations.

This handoff is private to the caller. Keep it stable. Publication must recheck the same bytes during replacement. The command does not handle protected facts, direct verification, public replacement, a ledger update or installation. Tests exercise the preparer with Rust process doubles for the Inspector.

## Publishing a private frozen batch

Run `trureturing-report-prepare publish-scoped-report ROOTS ABS_DISCOVERY ABS_WORK ABS_BATCH` in the same physical checkout after aggregation. The caller owns an existing, physical private batch directory on a filesystem with hard links. Keep the parent, inputs and installations stable and exclude other writers and readers for the whole operation. The frozen refresh loop reuses this directory. Existing outputs must be regular files. The preparer refuses links at those names and checks for aliases of the canonical report, its sidecars and reuse receipt, the Inspector report ZIP and the seed. This includes protected links to missing destinations.

The command verifies the original ZIP again, including a fresh capture, provenance, rows and materials, in a temporary directory on the batch volume. It ignores any earlier `ABS_WORK/staged`. It changes only the checksum to the lowercase report SHA-256, two spaces, `report.json` and LF. It checks all five digests again and checks the parent identity and prior output stamps before replacement.

The preparer backs up existing members by hard link. It renames the checksum, input attestation, provenance and materials into place in that order, then installs `report.json`. Each rename is atomic. The five renames can expose intermediate states. On a replacement error it reverses completed steps, removing new files where there was no prior member. If restoration itself fails it continues restoring the other members and reports the retained `.previous-` directory on stderr. Keep that directory for recovery. Process termination or power loss during replacement can leave a partial set.

Only exit 0 with empty stdout authorizes the caller to use the batch. Validation and filesystem errors return 2 and invalid invocation returns 64. Verus checks the production decisions for stable, unprotected destinations and sidecar ordering. The filesystem operations and their recovery are exercised by Rust tests. The outer producer owns invalidating a prior attestation after input admission and before discovery, writing activity summaries and handing the result to the deposit writer. The frozen loop still needs that integration.
