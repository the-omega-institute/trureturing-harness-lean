# Lean compiler module restore

## Staging the candidate index

Run `trureturing-compiler-publication stage-module-index PLAN` from the protected source checkout for compiler or report plans. The publisher first looks for an immutable index. On a cold compiler stage it loads the addressed or historical split layouts, checks group ownership and member coverage, and regenerates child keys and fingerprints. Both kinds reuse matching inherited receipts and recover missing physical shards from Releases.

For a coherent compiler plan the publisher calls the checkout's `.github/actions/lean-cache-shards/run.mjs compiler-cache-list unit` with a temporary output path. Each contextual unit uses the cache identities and output digests selected for its dependencies. An incomplete inventory triggers recovery from current-source physical checkpoints. The publisher reads the first tar member, `shard-members.json`, with separate 128 MiB bounds on compressed input and manifest bytes. It checks the assembly address and requires full unit coverage for one output. Child addresses are recomputed after splitting. Missing prerequisites, inconsistent origins and cycles stop publication before upload.

Each shard must match its declared Release asset. The command checks the candidate after upload, returns its bytes on stdout and leaves verification and final publication to the subsequent jobs.

The report writer receives `report_sha256` through `GITHUB_OUTPUT`. A retry that reuses an uploaded index also receives `candidate_sha256`. With `LEAN_MODULE_ACTIONS_CACHE=1` the existing Actions transport stores the verified bytes under the source-specific index key. Cache transport failure is nonfatal.

Verus checks admission against the workflow, source identity and tag, the shard confirmation decisions, and the rules for upload, empty reservation recovery and readback. Git and GitHub responses, filesystem and JSON operations, hashing and cache transport are trusted inputs.

## Verified module index transfer

`trureturing-compiler-publication promote-module-index [--check-published] compiler|report VERSION` reads the matching `LEAN_COMPILER_VERIFIED_INDEX_SHA256` or `LEAN_REPORT_VERIFIED_INDEX_SHA256`. The protected publisher supplies that digest from verification or report readback. The addressed release and its source tag must match the digest-checked staged index. Reports must also name the corresponding compiler version and share history with the current report. Every physical shard must be available with the declared length and digest.

The read-only option checks the published bytes and acceptance label without changing release metadata. The writer requires the matching protected workflow for the project repository. It can recover a single empty upload reservation. It never replaces a conflicting index. It downloads the uploaded bytes before applying a missing acceptance label and verifies the returned asset.

Run the writer from the host checkout so it can use the matching mathlib release in `lake-manifest.json` when shard filenames lack a version. It maintains download links and reused sources, keeping an exact historical page on retry. It removes only confirmed temporary shard labels and local split labels whose layout and recomputed group fingerprint match the verified index. A changed asset or inconsistent update response stops acceptance. [Host adoption](https://github.com/the-omega-institute/trureturing/issues/43701) tracks the protected workflow and rollback.

The production predicates verify repository matching, digest agreement, history admission, all shard confirmations, transfer selection and final acceptance. They trust the protected runner environment, Git and GitHub CLI observations, Serde decoding, filesystem and SHA-256. The command uses the runner's GitHub authorization and Git installation. Run `cargo test --locked --test staged_compiler promote_verified_indexes_without_live_writes` for isolated transfer cases.

## Protected compiler source

The compiler writer runs `trureturing-compiler-publication pin-compiler` before it
checks out a source. The command reads protected `dev` history and GitHub release
records. An eligible `COMPILER_RESUME_SOURCE` takes precedence among unfinished
publications. Otherwise the oldest unfinished source precedes the current tip.

A fresh selection writes one commit to `$RUNNER_TEMP/pin/source` and requests
upload as `generation-pin-$GITHUB_RUN_ID`. A retry restores that run's saved
commit. If previous work depends on an unavailable pin, selection fails. A
queued workflow overtaken before selection sets `skipped_unpinned=true`.
A superseded retry omits this flag. Both skips set an empty `source`,
`upload=false` and `superseded=true` in `$GITHUB_OUTPUT`.

Verus checks the production decisions for retry eligibility, publication
identity, resume ordering and ancestry given the observed inputs. Git, GitHub,
JSON decoding, digest computation and file operations are outside the proofs.

## Report worker companion

The locked compiler build produces `trureturing-report-companion` from the same
Rust command selector as the publisher. Compiler CI stages it under the name
`trureturing-compiler-publication` in a separate directory. The compiler archive
keeps the full publisher. Use the staged companion when assembling the worker.

The companion accepts `inspector-prepare ROOT`, `inspector-batch REQUEST`
and `inspector-materials-stream SPOOL`. The remaining commands read JSON on stdin.
`report-facet-members` writes the Lake membership document,
`pack-report-shard` preserves structured errors, and `report-observed-receipts`
returns the original owner indices. An unsupported receipt returns status 2
with the rolling-reader diagnostic. An unknown command returns status 1 with
the existing usage message. Callers must preserve other failures.

## Report source selection

Run `trureturing-compiler-publication pin-report-phase backlog` to drain an
unfinished Report or `pin-report-phase current` to select a compiler writer
or the latest published compiler on protected `dev`. The Actions environment
supplies the run ID, attempt, repository, server URL, output file and temporary
directory. Set `TRURETURING_REPORT_PHASE` and `TRURETURING_REPORT_SESSION`
to the same absolute path to the installed compiled judge runtime. Its
`report-archive-checks` process decides phase order, writer and session state.

A new decision writes `$RUNNER_TEMP/pin/selection.json` and sets `upload=true`.
Upload that directory as `report-pin-PHASE-RUN_ID`. A retry restores the
selection from that run, including an empty selection. A successful pin with
a missing, duplicate or expired artifact fails. `REPORT_BACKFILL_SOURCE` is
only valid in backlog mode and requires both exact published indexes.

The coordinator reads `source` and `parent_run`. `already_published=true`
suppresses duplicate publication. `cache_source` selects the backfill job.
Verus checks retry eligibility, source binding, ordering and output decisions
over the observations. GitHub responses, archive decoding, subprocess I/O and
the Actions file writes are checked separately.

## Following a compiler plan

A Report coordinator polls `trureturing-compiler-publication follow-compiler-plan SOURCE`
with one JSON object on stdin. Start with `{"preferred_run":null,"session":null}`
or set `preferred_run` to the compiler run selected by the pin. Set
`TRURETURING_REPORT_PLAN`, `TRURETURING_REPORT_SESSION` and `TRURETURING_REPORT_PHASE`
to the same installed runtime. Keep the GitHub and runner environment used
for source selection.

The JSON response has a `state` field. On `reuse`, keep the verified plan.
On `wait`, clear the session and defer new work. On `replace`, validate the
returned `plan` against the checkout before saving it and its `session`.
Pass the entire session back on the next poll and set `preferred_run` to
its `run`. The session records the consuming attempt, artifact ID and digest.
If the latest jobs query fails with HTTP 500, 502, 503 or 504, the reader
can select an inherited plan from the job history.

`trureturing-compiler-publication compiler-published SOURCE` checks the
compiler release once for the coordinator's pinned source. It returns JSON
`true` for a published compiler and `false` for a missing or staged release.
Check the exit status before using either command's response. Neither command
writes the saved plan, Actions outputs, caches or releases.

Verus checks session reuse, job and artifact selection, archive acceptance
and completion decisions over the supplied observations. GitHub transport,
digest computation, decoding and the external reader are tested separately.

## First-parent range for Report restoration

Run `trureturing-compiler-publication report-history TIP REMAINING_MS [MARKER]`
with the protected tip and the remaining positive read budget in milliseconds.
For a distinct marker, supply the JSON observation from
`compare/MARKER...TIP?per_page=1` on stdin. With no marker or equal endpoints
supply JSON `null`. The command uses the runner temporary directory, server
and repository from the publication environment. It issues no GitHub API calls.

Success prints a JSON array of commit IDs in first-parent order starting
at the tip and excluding the marker. Equal endpoints produce an empty array
without fetching. An omitted marker requests all first parents. A merge base
outside the first-parent chain, unreadable history or expired budget fails
without emitting a range. The caller retains its existing recovery policy.

## Compiler source for Report backfill

Run `trureturing-compiler-publication verify-report-parent SOURCE RUN ATTEMPT`
with the JSON response from `actions/runs/RUN/attempts/ATTEMPT` on stdin.
Use the recorded compiler owner from the verified Report layout. The command
checks the protected origin and both identifiers before reading artifacts.
It requires one unexpired `generation-pin-RUN` and checks the archive digest,
the single source entry and its exact commit. A later retry does not change
which attempt the layout identifies.

Use the same read access and runner environment as `pin-compiler`. Success
prints JSON `null` and exits zero. On failure stop before publishing recovered
members. This command writes no pin, report, release or Actions output.

## Report publication checks

Both commands take a source commit on the first-parent chain of protected
`dev`. Run them in the same GitHub Actions environment as `pin-compiler`.

- `trureturing-compiler-publication require-compiler-release SOURCE` waits
  60 seconds between reads while the compiler release is missing or staged.
  It appends `ready=true` to `GITHUB_OUTPUT` only for a published split compiler
  index. A combined index or a conflicting release fails the check.
- `trureturing-compiler-publication confirm-report SOURCE` checks the Report
  once. It requires the matching compiler version and validates any uploaded
  promotion receipt, even for a verified index. It writes no Actions outputs.

The same production Verus root checks the two decisions, including index
identity and which promotion receipts to read. Transport, decoding, hashing,
timing and Actions output writes are tested separately.

## Module publication requests

Run `trureturing-compiler-publication module-plan-action` from the selected
source with the controller's publisher, `LEAN_MODULE_ACTIONS_CACHE=1` and
an absolute `RUNNER_TEMP`. Set `INPUT_KIND=compiler` to read the saved
compiler plan first. Only an absent release, absent plan or empty starter
permits cold planning on a supported checkout. A failed lookup or invalid
plan stops the action. Replay preserves the saved bytes except for replacing
terminal CR and LF bytes with one LF. Set `INPUT_KIND=report` and
`LEAN_REPORT_PLAN_CHECKOUT=true` for Report checkout planning. Both routes
write `module-plan.json` and append the matrix and work signal to
`GITHUB_OUTPUT` when supplied. The compiler prints shard and lane counts.
Report planning leaves stdout empty.

The production Verus root checks the route, replay precedence and newline
boundary. The installed publisher tests cover checkout identity, release
reads, decoding, writes, rejection and recovery. Historical source actions
can continue to use the individual commands below.

The [module Action](https://github.com/the-omega-institute/trureturing/blob/136bdc9db7bfd05ec3a2038ae5a19054cc48646d/.github/actions/lean-cache-shards/run.mjs#L800) supplies its existing environment and working directory to `trureturing-compiler-publication module-request OPERATION`. Supported operations are `module-plan`, `module-stage`, `module-promote` and `restore-published`. A successful request returns a JSON object. Pass its `args` array unchanged to the module executor with `LEAN_MODULE_ACTIONS_CACHE=1`. A null array means the selected target file was empty and no executor is needed. A failed request stops the action.

Use `module-result OPERATION STATUS` with the same environment and the executor's exit code. Forward output directly except for compiler promotion, which sends stdout through this command on stdin. Only an unversioned restore can continue after exit 3. The compiler promotion summary uses the final JSON record and the exact requested version. The [host migration](https://github.com/the-omega-institute/trureturing/issues/43701) also needs the independent executor, archive transport and host pin.

Verus checks the production predicates in `src/module_publication.rs` for publisher eligibility, capacity in bytes, compiler worker bounds, PR seed selection, restore inputs, optional misses and promotion outcomes. Trusted inputs include Actions workflow identity, environment decoding, parsed numbers and JSON fields, filesystem reads, the executor's status and its output. Request admission alone cannot authenticate a published archive. Run `cargo test --locked --test publication` for CLI examples and rejection cases.

For a single requested module in a promoted compiler publication, the adapter checks the current Lean toolchain, dependency partitions, compiler flags, transitive compiler input, named target, shard membership, archive length and SHA-256 before installing its compiler products. The host supplies Lake module inputs. For ordinary root-package modules the standalone adapter checks the physical shard membership, assembly provenance, trace and sidecars. Chrono Cache authenticates and unpacks the archive, then installs the requested file group with conflict protection. The host handles backend variants and native plugin outputs.

Build with the toolchain selected in this directory and use Python 3.12 or newer. The Rust binaries and Verus share the production policies in `src/policy.rs`, `src/route_policy.rs`, `src/publication_policy.rs`, `src/report_policy.rs` and the Lean header predicate in `src/leaf.rs`. The compiler input covers the module graph, sources, package configuration and dependency pins. Chrono Cache v0.1.11-alpha.10 reads the staged files under the declared cache policy. Its release source is `d7493aea72ce06d67e7b0d22e4dc4a00ad31d07a`. The workflow pins the Linux x86-64, Linux arm64 and macOS arm64 assets by SHA-256.

```sh
cd compiler-cache
cargo build --release --locked
bin="${CARGO_TARGET_DIR:-$PWD/target}/release"
python3 restore.py --repository "$TRURETURING" --version "$PUBLISHED_TAG" \
  --module "$LEAN_MODULE" --destination "$PRIVATE_BUILD" \
  --chrono-cache "$CHRONO_CACHE" --admission "$bin/trureturing-compiler-cache"
```

Supply absolute paths to both executables. The adapter locates the publication reader beside the resolved `--admission` executable. The compatibility layout uses the host bundle installed with `make install-tools`. Use a destination exclusively owned by the caller. The native install stages files in a private directory inside the destination so Chrono can hard-link them even when the destination is a separate mount. The host retains its writer lock when invoking this adapter within an existing restore. A successful standalone restore prints the module and exits 0. Rejected metadata, unavailable assets, local conflicts and child process errors exit 2.

The production Rust function `allow_restore` justifies granting permission only when both module identities, serialized environments and transitive keys match, the requested member occurs exactly once in the shard, the positive byte counts match and the 64-byte digest readings agree. The Rust entry reads typed publication records, checks their shared identity and validates the planner's consumer and staged archive path. Trusted inputs include the host's release promotion and immutable asset transport, Lean/Lake facts, the host's transitive key and installation routines, Serde, SHA-256, Chrono file observations, the private staging filesystem and the compiled executables.

Run `mise run harness-check` from the repository root. The registered proofs use the four production Rust entry points as roots. The compiler admission binary covers both archive admission and the ordinary Lean header predicate. The packaging workflow builds and tests each platform with the released planner. The CLI fixtures cover mismatched toolchains, keys and publications, absent and repeated members, equal-length archive corruption, empty files and missing files. The host can revert its component pin independently and run the existing compiler restore.

The platform archive exposes `trureturing-lean-cache-fetch` through its `bin` directory. The packaging step uses that executable to write the Python adapters and Lake observation helper from the sources included at compile time. Run the host Make target from the consuming checkout with the candidate component pinned there. To exercise a historical publication, use a clean standalone clone at the producing commit. `LEAN_CACHE_REPOSITORY` points at that checkout and the command installs products under its `.lake/build`.

```sh
source_commit=$(git -C "$HISTORICAL_CHECKOUT" rev-parse HEAD)
make -C "$HOST_CHECKOUT" lean-cache-from-github-without-mathlib \
  LEAN_CACHE_REPOSITORY="$HISTORICAL_CHECKOUT" \
  LEAN_CACHE_TAG="lean-modules-$source_commit" LEAN_CACHE_TARGETS="$LEAN_MODULE"
```

For an addressed verified compiler publication at a clean producing checkout, the fetch command can restore an ordinary root-package module and its paired report without installing the tools bundle. Use the installed Inspector entry point `trureturing-lean-report`, `chrono-cache` v0.1.11-alpha.10, `gh` and the checkout's Lean toolchain on PATH. The launcher applies its verified route before opening the release. Native publication and report readers check the Git ref, source, archive owner, module membership and paired compiler identity. The native reader derives the compiler key from the current source, resolved package topology, compiler environment and Lake settings. The independent Inspector validates the report and provenance and Lake reads its trace and binary hash. The cache writer guard covers publication reads and the final group installation.

The addressed route accepts a single root-package target with no imports, backend overlays, native plugins or additional report inputs. The selected compiler and report shards must belong to their respective addressed releases. A successful fetch reports `compiler_restored=1` and `reports_restored=1`. A local conflict rejects the whole paired group.

For registered local workspaces without an aggregate pin, the indexed production reader resolves general imports with the compiler publisher. An omitted tag selects the latest published compiler on protected dev. An explicit compiler tag stays bound to its source. A missing publication returns a `LEAN_CACHE_FETCH` miss and exits 1.

On a fresh checkout with a pinned Reg interface, the reader runs `lake -d Reg env true` if the Lake package is absent. It registers Inspector before reading the report inputs. The report companion uses the host's `Meta/report-publisher-facts` runtime.

An unscoped fetch stages the matching products under `.lake`. It preserves a populated build unless `REFRESH_STALE=1` was requested. A scoped fetch restores compatible members of the requested import closure. Both use the local build guard and reject linked worktrees. Verus checks the native route in `src/route_policy.rs`. Git, filesystem operations, locking, the GitHub API and the report runtime remain external inputs.

The protected verification job can call `trureturing-compiler-publication select-sparse-verification [--previous-commit-only]` from the checked-out host with its pinned tools installed. Set `LEAN_CACHE_RELEASE_SPARSE_ONLY=1` and use the job's verification namespace and GitHub identity. The Rust selector examines candidates in publication order and decides whether to inspect, skip or accept each volume. Its Verus predicates check the physical schema, exact namespace and the strict-ancestor option before inspection, then require authenticated producer ancestry and matching Lake inputs to accept the candidate. The embedded observation driver uses the pinned host's shared install lock, protected publisher identity checks, Release manifest validation, Lake observation and existing result writer. It writes the selected tag, producer and digest to the existing GitHub outputs. The host can revert the single sparse verification step to its pinned `select-base` command.

The protected general lookup runs `trureturing-compiler-publication select-verification-base [--previous-commit-only]`. The verifier accepts the first supported candidate in publication order across the host's compatible partitions. Legacy v4 archives require a verified producer. Indexed v5 archives and v6 volumes also require current Lake inputs. The direct sparse lookup retains its named v6 namespace requirement.

The sparse installer is `trureturing-compiler-publication install-sparse-base
MODE TAG PRODUCER MANIFEST_SHA256`. It reads the selected checkout and uses the
package's pinned publication observations for Release metadata and ranges. The
selected v6 base installs compatible prerequisites and writes the existing
`lean-release-sparse-plan-v1` file. When sparse installation declines, the
installer restores the selected snapshot under the same cache writer guard.

`trureturing-compiler-publication prepare-sparse-base MODE` runs in the
checkout that owns this marker. The Rust admission checks the marker address,
schema and target commit. The pinned preparation driver compiles its named Lake
targets. A persisted full-restore retry reopens the authenticated selected
base, restores it and runs the checkout's full Release build launcher. The
checkout supplies its registered Lake workspace and build launcher.

For a prebuilt protected verification source, `trureturing-compiler-publication publish-verified-indexed REPOSITORY SOURCE_REF SOURCE_SHA` writes a v5 indexed snapshot or v6 physical volumes. The consuming checkout supplies its pinned Lake packer, authenticated GitHub transport, locks, scoped restore and full restore. The Rust writer admits the draft locator, checks the scoped byte count and file comparisons and requires successful full installation before promotion. It accepts predecessor retirement for a read-back physical publication, then the host verifies the predecessor's namespace and ownership. Build-and-publish and unindexed operations retain their existing entry.

The protected plan and writer retry use
`trureturing-compiler-publication check-staged-compiler --repository ROOT --plan PLAN`.
The plan is the caller's saved module plan. ROOT is the compiler checkout and the
component is installed from the release workflow's pin. The reader prefers the
uploaded candidate index and falls back to the uploaded final index. It writes
the selected index's authenticated `candidate_sha256` to `GITHUB_OUTPUT` before
checking whether the index and its groups match the saved inputs. A missing
index or absent shard writes `staged_complete=false`. A matching index with
all shards confirmed writes `staged_complete=true`. Conflicting metadata or
inputs exit 1. The command only issues Release reads.

Rust reads the plan and index with a 128 MiB limit and rejects duplicate
object keys at every depth. When `LEAN_MODULE_ACTIONS_CACHE=1`, the registered
Node action can supply the index. A miss, unsuccessful read or mismatched
length or SHA-256 falls back to the Release. The downloaded bytes must meet
the same length and digest checks. A malformed index with a matching digest
fails the command. Catalog and asset requests share one operation deadline.

The production Verus root is `src/bin/trureturing-compiler-publication.rs`.
The staged predicates characterize index precedence, plan header rejection order,
group checks, the coherent import flag, index length and digest admission,
and physical shard confirmation.
The trusted observations are the duplicate-rejecting JSON reader, projected
plan and index fields, canonical encoding and SHA-256, GitHub Release metadata
and authenticated index bytes. The packaged CLI fixture controls the curl
boundary and checks output bytes, exit codes and GETs.

`trureturing-compiler-publication open-release-catalog --repository PATH` opens
the regular compiler Release addressed by the source checkout's Git HEAD. It
uses the installed publication inputs for authenticated GitHub HTTP and its
shared request budget. The command prints the addressed Release after accepting
an existing Release, creating one, or confirming a concurrent creation.

The compiler action runs
`trureturing-compiler-publication layer-action NODE ARTIFACT_SDK` with two
absolute paths. An empty or unset `INPUT_OPERATION` selects `build`. A build
restores matching earlier attempts in numeric attempt and round order.
The project seed covers the checkout, stage and empty target list. The
dependency seed covers the Git tree entries for the toolchain and Lake
manifest. The progress reader checks the source and platform before deciding
whether to skip a checkpoint with different seeds.
Mark and save take a shared lock on the checkout directory while reading
Lake outputs. Restore takes an exclusive lock there after the identity and
seed checks. A conflicting writer fails immediately. The checkpoint command
does not create a lock file or keep a lock across compiler execution.

A supervisor timeout (124) saves only complete changed groups. With no new
groups, the next timeout doubles from 900 seconds up to 21,600. A confirmed
progress upload retains the manifest and outputs for seven days and resets
the timeout to 900 seconds. Other failures stop the build.

`INPUT_OPERATION=upload-current-products` considers the first 500 sorted
entries under `CURRENT_PRODUCT_DIR`. Each entry belongs to this attempt and
names a numeric wave and batch. Each upload retains the manifest and compiler
archive for one day. Only positive receipts enter the `batches` output.
An unconfirmed batch stays on the normal Omega build path. The SDK receives
one JSON request per line on stdin and returns one JSON response per line
on stdout. Each request has a positive sequence number starting at one.
The reply must echo that number before the publisher accepts an artifact ID
or a digest result. A transfer has 900 seconds to complete. A broken stream
ends the session and leaves any remaining products for the normal Omega
build. The SDK uses the job's artifact service and writes diagnostics to stderr.

Verus checks operation selection, numeric fields, stage admission, checkpoint
order, result classification, timeout selection, upload count and receipt
acceptance. Git output, the filesystem, JSON decoding, subprocesses and the
SDK are observed inputs. Installed tests exercise these boundaries with Rust
command substitutes.

The cold Release workflow calls
`trureturing-compiler-publication cold-compiler-support --sparse-consumer SHA`
from the selected source checkout. The caller passes the commit used by the
job that would consume the sparse plan. The compiler publication component
comes from the workflow revision's dedicated Mise profile. If the selected
source has the compiler-layer action, its existing installer authenticates and
prepares its aggregate before the command writes `supported=true`. A sparse
preparer at the same commit enables `sparse=true`. Across commits, the
consumer's aggregate SHA-256 must be valid and equal to the source's
authenticated pin. An unavailable consumer pin is an error and a valid
different pin leaves only `supported=true`. Output is appended to
`GITHUB_OUTPUT` in that order. This command serves the aggregate-backed
entry and leaves the standalone compiler capability unclassified.

Verus checks the sparse route and its admission condition against the
observations supplied by the native command. Git resolves the selected source,
GitHub supplies the consumer pin, and the selected source's installer
authenticates and prepares the archive.

The standalone runtime calls `trureturing-compiler-publication select-release-base
MODE [--previous-commit-only]` with the selected host as its working directory.
Production and verification use the same selection predicates. The package
supplies the Release observations and obtains the selected source through the
existing protected publisher contract. `LEAN_CACHE_RELEASE_SPARSE_ONLY=1` limits
the lookup to native physical volumes in the requested namespace.

## Published compiler seeds

The Omega batch restores selected targets with `restore-published-compiler`.
On a pull request, `--lake-seed` requests the Lake products for that selection.
The fetch command accepts indexed production inputs. A source override or an unsupported publication request returns a miss.
