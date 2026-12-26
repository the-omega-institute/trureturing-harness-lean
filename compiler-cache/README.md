# Lean compiler module restore

## Recovering physical shard receipts

Run `trureturing-compiler-publication recover-module-receipts PLAN` with a compiler or report plan scoped to the missing physical shards. The command reads release catalogs and emits a JSON object keyed by shard name for `assemble-module-index` or `stage-module-index`. It leaves unavailable shards out of the result. Callers still choose splits and coherent compiler dependencies before recovery.

The lookup scans unfinished publications up to the base version, includes current overflow parts and skips unit catalogs. A source-only plan searches only the current source. Each selected asset must match the planned fingerprint by label or gzip header. Conflicting compiler receipts fail. Report conflicts require a unique current-source digest and a tag pointing to the planned source commit.

## Assembling a new module index

Run `trureturing-compiler-publication assemble-module-index PLAN PARTIALS` after resolving the physical shards, splits and compiler assembly identities. PLAN supplies the targets, shards and inherited receipts. PARTIALS is a JSON object keyed by shard name with any replacement receipts. A matching inherited receipt takes precedence. Report receipts must carry the planned key. Both kinds require matching members, fingerprints and any planned assembly identity.

The command writes the compact ASCII JSON index to stdout without a trailing newline. It includes compiler environment data when present and records import verification for a coherent plan. An unavailable historical index, incomplete receipt set or invalid partition fails with exit 1 before output. The caller confirms remote availability and stages the returned bytes.

## Reusing a staged module index

On a staging retry, run `trureturing-compiler-publication reuse-module-index PLAN INDEX` with the original publication plan and the downloaded immutable index. The command emits the input index unchanged after validation. A mismatched plan or index exits 1 before any output. It accepts another physical partition of the same inputs when the declared members and fingerprints match. Historical compiler indexes use the original fingerprint domain without a publication kind.

Verus checks the source tag, supported layouts, plan comparisons, membership and fingerprint gate, and import evidence decisions. File reads, JSON decoding, field observations, grouping and SHA-256 remain trusted. The caller still needs to confirm the availability and content of each physical asset before publishing.

## Staging the candidate index

Run `trureturing-compiler-publication stage-module-index PLAN` from the protected source checkout for compiler or report plans. The publisher first looks for an immutable index. On a cold compiler stage it loads the addressed or historical split layouts, checks group ownership and member coverage, and regenerates child keys and fingerprints. Both kinds reuse matching inherited receipts and recover missing physical shards from Releases.

For a coherent compiler plan the publisher calls the checkout's `.github/actions/lean-cache-shards/run.mjs compiler-cache-list unit` with a temporary output path. Each contextual unit uses the cache identities and output digests selected for its dependencies. An incomplete inventory triggers recovery from current-source physical checkpoints. The publisher reads the first tar member, `shard-members.json`, with separate 128 MiB bounds on compressed input and manifest bytes. It checks the assembly address and requires full unit coverage for one output. Child addresses are recomputed after splitting. Missing prerequisites, inconsistent origins and cycles stop publication before upload.

The protected compiler or report publisher runs `trureturing-compiler-publication stage-module-index PLAN PARTIALS` from the source checkout. Supply a resolved plan and shard receipts in the same format as `assemble-module-index`. A matching staged or final index takes precedence over the receipts. Each shard must match its declared Release asset. The command checks the candidate after upload, returns its bytes on stdout and leaves verification and final publication to the subsequent jobs.

The report writer receives `report_sha256` through `GITHUB_OUTPUT`. A retry that reuses an uploaded index also receives `candidate_sha256`. With `LEAN_MODULE_ACTIONS_CACHE=1` the existing Actions transport stores the verified bytes under the source-specific index key. Cache transport failure is nonfatal.

Verus checks admission against the workflow, source identity and tag, the shard confirmation decisions, and the rules for upload, empty reservation recovery and readback. Git and GitHub responses, filesystem and JSON operations, hashing and cache transport are trusted inputs. The caller still resolves split layouts and compiler assembly receipts.

## Verified module index transfer

`trureturing-compiler-publication promote-module-index [--check-published] compiler|report VERSION` reads the matching `LEAN_COMPILER_VERIFIED_INDEX_SHA256` or `LEAN_REPORT_VERIFIED_INDEX_SHA256`. The protected publisher supplies that digest from verification or report readback. The addressed release and its source tag must match the digest-checked staged index. Reports must also name the corresponding compiler version and share history with the current report. Every physical shard must be available with the declared length and digest.

The read-only option checks the published bytes and acceptance label without changing release metadata. The writer requires the matching protected workflow for the project repository. It can recover a single empty upload reservation. It never replaces a conflicting index. It downloads the uploaded bytes before applying a missing acceptance label and verifies the returned asset.

Run the writer from the host checkout so it can use the matching mathlib release in `lake-manifest.json` when shard filenames lack a version. It maintains download links and reused sources, keeping an exact historical page on retry. It removes only confirmed temporary shard labels and local split labels whose layout and recomputed group fingerprint match the verified index. A changed asset or inconsistent update response stops acceptance. [Host adoption](https://github.com/the-omega-institute/trureturing/issues/43701) tracks the protected workflow and rollback.

The production predicates verify repository matching, digest agreement, history admission, all shard confirmations, transfer selection and final acceptance. They trust the protected runner environment, Git and GitHub CLI observations, Serde decoding, filesystem and SHA-256. The command uses the runner's GitHub authorization and Git installation. Run `cargo test --locked --test staged_compiler promote_verified_indexes_without_live_writes` for isolated transfer cases.

## Module publication requests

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

`LEAN_COMPILER_CACHE=bundle` selects the consuming checkout's pinned tools even when `LEAN_CACHE_REPOSITORY` points at a historical checkout. For a separate historical input, run `make -C "$HISTORICAL_CHECKOUT" install-tools` before invoking this compatibility reader. It reads the input revision’s installed Inspector package sources to reconstruct its module graph. The consuming checkout supplies the reader that interprets the release’s promotion marker.

The protected verification job can call `trureturing-compiler-publication select-sparse-verification [--previous-commit-only]` from the checked-out host with its pinned tools installed. Set `LEAN_CACHE_RELEASE_SPARSE_ONLY=1` and use the job's verification namespace and GitHub identity. The Rust selector examines candidates in publication order and decides whether to inspect, skip or accept each volume. Its Verus predicates check the physical schema, exact namespace and the strict-ancestor option before inspection, then require authenticated producer ancestry and matching Lake inputs to accept the candidate. The embedded observation driver uses the pinned host's shared install lock, protected publisher identity checks, Release manifest validation, Lake observation and existing result writer. It writes the selected tag, producer and digest to the existing GitHub outputs. The host can revert the single sparse verification step to its pinned `select-base` command.

The protected general lookup runs `trureturing-compiler-publication select-verification-base [--previous-commit-only]`. The verifier accepts the first supported candidate in publication order across the host's compatible partitions. Legacy v4 archives require a verified producer. Indexed v5 archives and v6 volumes also require current Lake inputs. The direct sparse lookup retains its named v6 namespace requirement.

For verification jobs, `trureturing-compiler-publication install-verification-base TAG PRODUCER MANIFEST_SHA256` installs the selected predecessor in the current protected checkout. It compares the producer and downloaded manifest digest before authenticating provenance and indexed Lake inputs. Native v6 volumes can use sparse installation when requested. A declined sparse plan uses the full restore under the same cache lock. The pinned host provides authenticated manifest and payload I/O, atomic installation and the existing GitHub outputs.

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

`trureturing-compiler-cache actions-shard-restore-plan ROOT STATE --index FILE`
reads the snapshot and selects the entries requested by the actual restore
action. Omitting targets restores the project entries. Passing an empty
`--targets-file` selects nothing. A nonempty file or repeated `--target`
options select matching groups from the observed Lean import closure and the
registered extras. The command returns the address map consumed by the cache
transport.

`trureturing-compiler-cache actions-shard-identity ROOT STATE` reads the
complete or resume binding and owner for the Actions shard restore. The
checkpoint wire observer reads Lake configuration, the Git checkout, the
runner environment and the independently registered Inspector workspace. Rust
selects the runtime and historical fields and hashes their canonical wire
encoding. The result contains the material prefix, snapshot prefix, legacy
prefix and producer owner consumed by the cache action.

`trureturing-compiler-cache legacy-seed-key INDEX` reads a complete historical Actions shard index and prints its snapshot key. It validates the owner, group hashes, module membership, and required artifact inventory. The action uses the key to match a cache entry before checking its publisher and fetching payloads. The original v1 and runtime-bound v2 addresses use Python’s canonical JSON encoding. A rejected index exits 1.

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

For protected cold verification runs the publication command also accepts
`checkpoint-pack --state resume --artifact-directory DIRECTORY --anchor SHA`
and `checkpoint-restore --state resume --artifact-directory DIRECTORY
--previous-run RUN --previous-attempt ATTEMPT`. Pack accepts the previous index
and its producing run/attempt when a checkpoint was resumed. The Rust entry
authorizes the protected integration event and scenario, compares the source,
run and attempt with the predecessor, selects the payload digests and requires
all selected material before authorizing a commit. It writes the number of
distinct digests to the existing GitHub output after successful installation
or packing. The production publication Verus root verifies the authorization,
predecessor and commit predicates.

Rust reads Lake configuration and the compiler source inventory, derives
the layout and fingerprints, and writes the historical gzip/tar and JSON
format. The index is published last. All selected payloads and native products
are checked before installation with rollback. The historical Python modules
remain available for package replay. The host's tools installation
guard remains in force for aggregate pins and Reg workspaces. When the
aggregate pin is absent, the independently installed public build workspace's
registered tool sources supplement Git source discovery; its live pin and
installed source bytes identify these inputs. The host must prepare those
workspace inputs before checkpoint recovery. The package reads the same
historical archive cache under its actual aggregate pin when it coexists.

`trureturing-compiler-publication report-index-digest INDEX` reads a staged
report index and prints one `sha256=<hex>` line. The embedded Python codec
supplies the historical compact, sorted JSON bytes, including Python's numeric
and Unicode escape behavior. Rust hashes those bytes and owns the command's
exit status and output. Verus checks that the digest input is exactly the
codec's stdout when the codec exits successfully with nonempty output. The
Python codec, process observations and SHA-256 implementation are trusted.

`trureturing-compiler-publication open-release-catalog --repository PATH` opens
the regular compiler Release addressed by the source checkout's Git HEAD. It
uses the installed publication inputs for authenticated GitHub HTTP and its
shared request budget. The command prints the addressed Release after accepting
an existing Release, creating one, or confirming a concurrent creation.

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

## Restore a scoped benchmark selection

```sh
trureturing-compiler-publication restore-lake-seed --repository "$checkout" \
  --targets-file "$targets" --issuer "$tools_source_sha" --utility-reader "$managed_reader"
```

Omit `--issuer` to use the current reader shipped in this release. This
also selects the packaged reader when the measurement worktree contains a
historical tools pin. It uses the release manifest for Inspector inputs outside
the Git inventory, including paths with an ignored copy from another installation. Supply `--issuer` to replay the selected tools commit.

The package includes readers for current tools source `3965a19507e1736dfd1a6239cd9b0d0b4c12df32`
and the reviewed historical candidate `2357651bf339ec2e691a62f4a8dc8445a09276d4`.
Other explicitly selected issuers use their own installed aggregate reader
after the launcher checks the pin and installation stamp. Use `--version`
to address a promoted Release. An omitted version uses the issuer's rolling
publication lookup.

Each issuer supplies its own scoped graph, compiler and report input keys,
exact restore, compatible Lake seeding and missing-publication exit status.
The installed launcher selects the reader and provides the verified
Inspector input manifest for checkouts without an aggregate. The pinned
reader retains its Git source query, which includes tracked files and
nonignored untracked files. The caller supplies the matching managed utility
reader. The historical benchmark builds it from the selected archive. A
registered independent runtime can supply its assembly through
`managed-lean-path` when it provides the selected issuer's utility parser.

## Bind a PR preparation to its producer

`trureturing-compiler-publication preparation-context ROOT prepare` checks the
producer workflow dispatch, Git checkout, synthetic merge parents, protected
target history, PR head and label, and the original PR workflow run and
attempt. It reads the dispatch identity from `PR_SOURCE` and the checkout and
workflow variables supplied by GitHub Actions. On success it prints a JSON
object containing the source identity and verified producer runtime. Rejected
inputs exit 2 with a `PR_CACHE_ERROR` diagnostic.

Use `pack` for the same check after the producer has run. That operation
accepts a matching merged PR and permits the preparation label to have been
removed.

The Rust command invokes `gh api` directly with closed stdin. Each request
has its own 60 seconds from spawn to successful exit and both output streams
closing. This limit is independent of the Release operation budget. A
nonzero exit preserves the trimmed stderr diagnostic. A timeout preserves
diagnostics read so far and reports the timeout, even if a helper holds a
pipe after `gh` exits. On timeout, SIGINT or SIGTERM, the supervisor kills
the request process group and waits for its direct child. It then propagates
a received signal. A failed check stops before the packer can replace an
existing preparation.

Verus covers the deadline comparison, the decision to decode a completed
reply, PR eligibility and source attempt selection. Process and pipe state,
the clock, Git, GitHub replies and JSON decoding are external observations.
The pack material observer and the separate adoption command still use
Python 3.

### Pack the native PR preparation

Run `trureturing-compiler-publication pack-preparation ROOT DIRECTORY` for a
native preparation. Add `--anchor SHA` to prepare registered project shards
and the native dependency archive. An optional `--previous-index FILE` reuses
the layout from the same protected target. The component calls the same Rust
source validator as `preparation-context ROOT pack`.

The Rust decisions check the build-work observation, native directories,
fixed anchor and prior target. The component's pinned Lake inventory and
archive codec read the checkout, gather registered files and produce the
historical index and payload formats. The command writes the artifact name and
path to the Action output and prints the packed receipt. A rejected source,
work observation or prior index leaves the previous preparation intact.

### Adopt a PR preparation

Use `trureturing-compiler-publication adopt-preparation ROOT` on the PR head
or its actual merge. The command reads the Actions event and validates the
checkout, PR, target branch, source run, producer attempt, artifact identity,
and registered native inputs. It clears the earlier adoption marker before
looking up a preparation. A missing or incompatible preparation produces an
`adopted=false` output. Accepted material restores the cache directories and
writes the adoption receipt. Invalid input exits 2.

Pass `--cache-action NODE ACTION` to include sharded preparations. Earlier
sharded artifacts can use this Action to fetch referenced material. The
`--require-pr-opt-in` option checks the live opt-in label on a PR checkout.
