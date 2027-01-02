# Compiled judge runtime for Lean #109

The runtime manages the compiled Lean judge for a checkout without `Meta/tools-release.json`. The [#1192](https://github.com/the-omega-institute/trureturing-harness-lean/issues/1192) interface requires the matching [typed-capacity driver](../compiled-judge/README.md). Published hosts keep their existing pair until [host integration](https://github.com/the-omega-institute/trureturing/issues/48351). The new runtime rejects `--standalone`.

The judge uses the public `lake-$PLATFORM.tar.gz` archive with a matching launcher and driver. Its 147-line manifest covers the license, the dependency readout entry point and the 145 Inspector sources and Lake project files. The judge activates only the last group. The imported readout library and its tests stay in that group. The runtime requires a regular manifest that exactly matches the selected distribution. Check the host pins for the Lake archive and driver executable separately.

Frozen refresh and Report restoration use the general runtime archive. The frozen entry also installs the compiler sources, project and lock files, build policy, and scripts listed in `frozen-inputs.txt`. The frozen report hashes these files through the host’s shared Lean producer registration. The shared files retain the original Tools snapshot even when the managed reader uses a different revision.

## Run

With the Lake archive extracted or installed by the host's versioned mise binding, put its executable and the pinned `trureturing-compiled-judge` on PATH. The runtime resolves its payload next to the physical executable.

```sh
trureturing-compiled-judge-runtime --host-root /absolute/host
```

Use a Git worktree with the normal root Makefile, Lake manifests and Elan toolchain. Relative `TRURETURING_REG_CONFIG_DIR` values resolve from the host root. The default is `.config/mise/conf.d`. The launcher selects `trureturing-reg-workspace` through mise and `reg-workspace.toml`. It preserves existing `TRURETURING_INTERFACE_INVENTORY` and `TRURETURING_REG_MANIFEST` values and resolves missing values through `reg-interface.toml`.

The launcher resolves the planner from `Meta/lean-build-workspace/mise.toml` and accepts only one Reg test group in the following order. From the resolved host root it runs the following commands with the installed Reg overrides. Paths below are relative for readability. The launcher passes absolute paths to Lake.

```sh
lake --log-level=error -d tools/lean-inspector-reg build regInspector/LeanInformationAuditRegTests regInspector/compiledJudgeTests leanInspector/reportInspector leanInspector/inputDiscovery
lake --log-level=error -d tools/lean-inspector-reg env /usr/bin/env "PATH=$STAGE/writer" .lake/build/lean-inspector/reg/bin/compiledJudgeTests
"$STAGE/writer/trureturing-compiled-judge" --typed-capacity-root "$HOST"
```

The two Lake calls use the current D5 and Reg worktree, including changed and untracked inputs. They inherit standard streams and explicit Lake cache settings. There is no nested Make call or implicit Make cache default. A supplied `STRATALINT_NATIVE_SOURCE_ROOT` must resolve to the host. The launcher clears that override, `LEAN_PATH` and `LEAN_SRC_PATH` for all three stages. The judge activates only the Inspector Lean and Lake inputs plus the Reg overrides. It clears both managed overrides. The launcher supplies a private scratch path for the matching Rust capacity driver. The pinned Inspector still names its material stream command python3. The runtime checks execute access and selects one driver for both roles. The private directory under `$STAGE` holds links to that executable under its driver name and the stream command name. The compiled judge receives this private search path after Lake sets up its environment. The capacity driver applies it after querying Lake. Only profiling also exposes `/bin/ps`. The Rust writer rejects other operands. No interpreter or Python source file is needed. This assumes a stable driver installation and a working `/usr/bin/env`.

The runtime rejects links in the three Inspector Lean libraries before and after the build. It checks the compiled judge and report Inspector for regular files with execute bits before running the compiled check. It checks the input discovery executable only after that check succeeds, then passes the inherited checkout descriptor to the capacity driver. Failure stops the batch. Verus checks the exact ordered group against the requested names, stage transitions, first failure and signal precedence. The planner, Lake's compilation and dependency tracking, filesystem, locks and process status remain external assumptions.

## Files in the host

The Reg workspace owner runs `prepare HOST STAGE/tools` against the live host locks and the three packaged Lake manifests. The runtime compares the staged sources and resulting `.lake/package-overrides.json` files with their destinations under `HOST/tools`. Existing regular files with matching bytes and execute bits are reused. Missing files are installed as complete files under the existing exclusive `build/tools-releases/install.lock`. Missing indexed paths must be restored through Git. Different bytes or modes, linked or non-directory owned parents, and unexpected overrides fail with the affected path. Unrelated files, links and build outputs stay in place.

The launcher holds the shared installation lock and one exclusive checkout lock from before the build through the capacity driver's exit. The three child leaders inherit both descriptors. Competing writers using the checkout lock fail while other installation readers can proceed. Direct edits and writers outside the locking protocol remain outside this guarantee. On interruption the launcher stops the current process group. The capacity driver keeps Lake, discovery and Inspector in the same group. This relies on those children staying in the inherited group.

The launcher's capacity stage owns the timer when STRATALINT_CI_COMPUTE_BUDGET names an allowance and STRATALINT_CI_COMPUTE_ACTIVE differs from 1. It takes a nonblocking exclusive lock, validates the remaining seconds in [0, 21600], reserves them by saving zero, and passes ACTIVE=1. Exhaustion returns 124. Interruption, timeout and status 137 leave zero. Other completed runs save the unspent time. An enclosing active timer continues to own nested work.

Matching generated files stay for the next invocation. After an interrupted installation, rerun to fill any gaps. If a changed Reg pin produces a conflicting override, preserve or move that reported generated file out of the way, then rerun. Use the same procedure for stale runtime source files after verifying their ownership. A killed process may leave a private `.compiled-judge-runtime-*` directory under `build/tools-releases`. Once its processes have exited, the abandoned directory can be removed with other cache material. Keep the installer lock file in place.

The launcher returns the driver's exit code, using 128 plus the signal number for a signaled driver. CLI errors return 2. Activation errors return 1 with a diagnostic. An absent or unexecutable driver returns 127 or 126, respectively.

## Build a platform archive

For the [#787 locked build](https://github.com/the-omega-institute/trureturing-harness-lean/issues/787), the Rust packager upgrades YamlDotNet from 16.3.0 to 18.1.2 only in the private copy of `Directory.Packages.props` and the Engine and Lean locks. It verifies the original files and the three resulting SHA-256 digests against the pinned inputs and Tools `3015b12a`. Frozen workspace sources and locks stay unchanged.

All builds use fresh NuGet package and HTTP caches. They keep NuGet audit and locked restore enabled and check the package archive, published DLL and dependency manifest before creating the archive.

The workflow uses Rust 1.95.0, Python 3.12.10 and .NET SDK 10.0.103. For a local build, set `RUNNER_TEMP` to an absolute path to a private temporary directory. Set `PLATFORM` to `linux-x86_64`, `linux-aarch64` or `macos-aarch64` for the build host. Place these two files in a fresh `$RUNNER_TEMP/issued-runtime` directory with their original names.

- [Lean #777](https://github.com/the-omega-institute/trureturing-harness-lean/releases/tag/compiled-judge-runtime-v0.1.0-alpha.63.pr.777) supplies `trureturing-compiled-judge-runtime-$PLATFORM.tar.gz` from `b17be3f00d40781736739d10bdb50577d9cbadce`.
- [Scribe FILEMAP alpha.1](https://github.com/the-omega-institute/trureturing-harness-scribe/releases/tag/scribe-filemap-v0.1.0-alpha.1) supplies `trureturing-scribe.tar.gz` from `13537bd6ab4953111cfe6e60b38a14d3b277bbbb`.

The Rust packager must verify both archive SHA-256 digests. The 174 files in `managed-inputs.sha256` comprise 157 unchanged runtime sources, 16 build and project files supplied only by Scribe, and a private copy of `tools/StrataLint.Lean/Lean/LeanArchiveFetch.cs`. The packager applies `lean-archive-fetch.patch` only to that copy to restore the reader from Tools `cce70baf8f653afdac1bd832a5c7ccbb2ea0999d`. It must verify the inputs before disabling SDK roll-forward in the staging directory. A locked publish of `StrataLint.Lean.csproj` must produce all 39 managed files without reusing the previous archive's binaries.

For [#836](https://github.com/the-omega-institute/trureturing-harness-lean/issues/836), place the matching [#633 archive](https://github.com/the-omega-institute/trureturing-harness-lean/releases/tag/compiled-judge-runtime-v0.1.0-alpha.50.pr.633) and the same Scribe archive in a separate `$RUNNER_TEMP/restore-runtime` directory. Copy its executable into that directory with the original name and executable mode. The restore package needs the original `restore-compilers` command and all three private readers. Its managed build uses the frozen `46ede580` fetcher. Only the generic build applies the reader patch.

Run from the repository root. The package tests also need the restore inputs described above. For a local test without release archives, omit `-- --include-ignored` and leave the fixture variables unset. The test report will mark the release archive checks as ignored.

```sh
export CARGO_TARGET_DIR="$RUNNER_TEMP/compiled-judge-runtime-target"
manifest=tools/compiled-judge-runtime/Cargo.toml
TRURETURING_633_FIXTURE="$RUNNER_TEMP/restore-runtime" \
TRURETURING_ISSUED_FIXTURE="$RUNNER_TEMP/issued-runtime" TRURETURING_FIXTURE_PLATFORM="$PLATFORM" \
  cargo +1.95.0 test --manifest-path "$manifest" --release --locked --bin package-runtime -- --include-ignored
cargo +1.95.0 build --manifest-path "$manifest" --release --locked
binary="$CARGO_TARGET_DIR/release/trureturing-compiled-judge-runtime"
asset="$RUNNER_TEMP/trureturing-compiled-judge-runtime-$PLATFORM.tar.gz"
TRURETURING_RUNTIME_ISSUER="$PLATFORM" "$CARGO_TARGET_DIR/release/package-runtime" "$RUNNER_TEMP/issued-runtime" "$binary" "$asset"
```

Build the restore distribution separately. The packager checks both archives and the platform launcher against their pinned digests before staging. It preserves the original source provenance and rebuilds all 39 managed files. The new release identifies the dependency upgrade. To roll back, select the original #633 archive and digest together.

```sh
restore="$RUNNER_TEMP/restore-runtime"
TRURETURING_RUNTIME_ISSUER="restore633/$PLATFORM" "$CARGO_TARGET_DIR/release/package-runtime" \
  "$restore" "$restore/trureturing-compiled-judge-runtime" "$RUNNER_TEMP/restore-$PLATFORM.tar.gz"
```

Set `TRURETURING_RUNTIME_ISSUER` for each invocation. The packager accepts a supported platform alone or with the `restore633/` or `profiles/` prefix. A missing or invalid selector fails before staging. Use a new output path for each invocation. The build reads the pinned archives directly. The Tools URL and revision identifiers in `provenance.json` describe their source history.

The generic archive still contains 179 pinned source and license entries plus the launcher, manifest, provenance and managed distribution. The two Python capacity fixtures are absent. The Report restoration and frozen paths retain their separate inputs. Provision .NET 10 and Python for the entries that need them. The compiled judge itself uses the matching driver, Git, the Reg tools, Elan and the normal Lake dependencies.

The Rust packager scans the entire staging tree before opening the archive. A missing directory, an unreadable directory or a failed entry lookup stops packaging. Empty directories contribute no members. Later read and write errors abort publication before the final hard link.

Before publication the Rust packager reads each completed archive and checks that it contains exactly one regular launcher with mode `0755` and the expected bytes. The workflow treats the original restore and profile launchers as data. It packages twice on each platform and compares the archives byte for byte before running the runtime and activation tests. To run the activation controls locally against the two extracted archives, use the following command.

```sh
LAKE_TEST_PAYLOAD=/absolute/extracted/lake \
COMPILED_JUDGE_TEST_PAYLOAD=/absolute/extracted/general \
  cargo +1.95.0 test --release --locked --manifest-path tools/compiled-judge-runtime/Cargo.toml --test activation
```

### Rebuild the remaining pinned profiles

Use the same authenticated generic inputs and SDK as above. Each row of
`profile-inputs.tsv` gives the complete original version, reader selection,
managed file count and original archive SHA-256 for Linux x86-64, Linux ARM64
and macOS ARM64 in order. Place the matching platform's original release
archives in `$originals` as `<version>.tar.gz`. The output directory must be new.

```sh
TRURETURING_RUNTIME_ISSUER="profiles/$PLATFORM" "$CARGO_TARGET_DIR/release/package-runtime" \
  "$RUNNER_TEMP/issued-runtime" "$originals" "$profiles"
```

The issuer rebuilds the private projects once per reader variant using three
separate locked restores. The base uses the frozen fetcher. #448, #451 and
#526 compile the archive reader. #299 supplies its own checked snapshot
reader. #180, #279 and #459 keep three symbols from the matching build.
The issuer copies each original launcher's bytes, permissions, provenance,
source and scripts unchanged. It replaces only existing managed entries.
A digest, layout or build error returns failure without publishing a partial
directory. A successful directory contains a separate archive per original
version. The published host pins must select distinct versions so that mise
can cache them independently. Keep the previous pins for per-profile rollback.

## Frozen refresh

Run `trureturing-compiled-judge-runtime --host-root HOST frozen-refresh` from an installation with the aggregate pin absent. The runtime prepares the same source files and Reg workspace projections under the install lock. It installs and resolves the frozen driver from `HOST/Meta/frozen-refresh/mise.toml`, runs that driver with no arguments from the host root, and holds the shared lock until the child exits. The frozen driver selects its ledger and managed producer.


## Public Make builds

Run `trureturing-compiled-judge-runtime --host-root HOST build [TARGET ...]` without an aggregate pin. The runtime resolves the planner in `Meta/lean-build-workspace/mise.toml`. Supply named Lake targets or explicitly set `FULL_BUILD=1` for all default groups. Empty names and option arguments are refused. The entire plan must specify known workspaces in order, end at a group boundary and account for every target, including duplicates. With downstream targets, the planner appends Inspector targets to that group.

The Reg owner validates host pins and prepares three package overrides in a private directory directly under the checkout. Only Inspector and downstream builds need the packaged Lean sources. The private directory has the same depth as `tools`, so the package-relative root, Reg, dependency and output paths stay intact. The root and Reg groups run in their original workspaces. Each group runs Lake directly. The runtime starts Reg preparation and each Lake invocation in separate process groups. It stops remaining children before releasing the output or discarding private inputs. Executable scripts require an interpreter line. The first failing group stops the build. Normal exit and handled interruption remove the private inputs. Lake owns the resulting artifacts.

This path skips the shared installation, Git common lock and managed cache reader. Reg preparation completes before the output guard is acquired. Only one writer may modify the same physical Lake output at a time, including when a Report worker uses that directory. Both new programs hold the checkout directory descriptor while writing, even with different home directories and before the first build creates .lake. The build, Report shard, dependency and archive writers inherit the descriptors so a killed launcher cannot expose live writes. The guard creates no files in the checkout or home directory. Run older programs that rely on a per-home lock in a separate checkout. Before reverting to those programs, stop writers and restore a release that honors both guards. Public builds do not install the judge workspace for later commands. The nested judge and Report entries prepare their own inputs.

### Standalone Lake distribution

For the compiled judge and public Make profiles, use the original archive directory described above. Only the pinned #451 file is needed. The packager checks its platform digest, selects the license and 146 Lean and Lake inputs, then adds the source manifest and the current executable. The archive contains no managed files or cache scripts. Report recovery and reissued profiles retain their own manifests.

```sh
TRURETURING_RUNTIME_ISSUER="lake/$PLATFORM" "$CARGO_TARGET_DIR/release/package-runtime" "$originals" "$binary" "$RUNNER_TEMP/lake-$PLATFORM.tar.gz"
```

The finite dependency query first asks Make to build `leanInspector/dependencyReadout` with the requested modules. The same profile receives `read-dependencies compiled-dependencies-NAME`. The directory must be an immediate child of the checkout's .lake directory. The launcher runs the compiled reader on request.json through the private Reg Lake environment, then publishes raw.json without replacing any destination. A missing or invalid request fails. Reader failures propagate to the query command, which owns completeness and counts.

## Report worker distribution

The runtime matrix builds the worker and six-command companion from one
checkout with separate Cargo locks. The `report/$PLATFORM` issuer takes the
directory containing `858.tar.gz`, the Cargo release directory and a new
output path. Run it at the checkout root. CI supplies the checked Git tree
in `PACKAGE_TREE` and the SHA-256 of each fresh executable in its adjacent
`.sha256` file. The packager checks the target paths and actual Cargo
dependency lists against `report-sources.txt`. The source receipt associates
the tree and archive digest with the run's exact commit. Check
`LOCKS.sha256` at the source root and `REPORT.sha256` alongside the
archive after extracting it into `report/`.

The issuer authenticates the platform archive before selecting the worker
inputs and private files in `report-readers.txt`. It generates a new manifest
and provenance, checks every archived member and publishes by exclusive link.
CI extracts the result and exercises both installed names. Host selection,
the final publisher and the dependency-only installation remain independent.

## Report shard inputs

Run `trureturing-compiled-judge-runtime --host-root HOST report-worker prepare`
with the full Report package before checking for reusable reports. The
worker stages the Inspector projects first and runs the selected Reg tool.
Then it adds the interface sources, reader helpers and remaining producer
inputs. The Report package's `runtime-files.txt` must list exactly the
selected workspace files in registration order, one path per line with a
final LF. The worker derives this list from the shared runtime registration.
Package-only readers and the license stay outside the workspace list.
`recovery-sources.txt` and the frozen fingerprint inputs remain separate
so the target reader sees the original Inspector module set. Both Report lanes
hash these originals, including C# sources and scripts. Preparation copies
them as data and checks the entire plan for conflicts before installation.
The eight-file Actions package alone cannot supply these inputs.

The paired worker and companion require a checkout without a tools pin,
`FULL_BUILD=1` and an absolute executable `TRURETURING_REPORT_TARGETS`.
The owner checks the installed worker before choosing the publication entry.
A native worker receives `report-worker publish` for ordinary work and
`report-worker run PUBLISHER` for lane finalization. Historical workers
receive `report-worker run SCRIPT` with the owner's `report_progress.py`
adapter. Keep the `work` or `cache-final-lane` arguments and inherited
installation guard in both cases. Start exactly one worker after selection.

For ordinary publication, a driver started by this worker can send
`{"reports":["A"],"inputs":["B"]}` on stdin to the same executable with
`--host-root HOST report-worker extract`. Run it from HOST with the
inherited publishing environment. The worker checks the stage, calls its
paired `report-facet-members` encoder and passes the resulting document
to the same guarded Lake writer. The caller still streams and classifies
the merged diagnostics. Select a compatible package before dispatch.
Never retry a failed extraction through another implementation.

The writer owns a private temporary directory until Lake settles, including
on INT and TERM. A hard kill can leave a request that Lake still needs.
Keep the directory separate from the launcher's PATH and leave other
requests alone. Historical pinned workspaces keep their existing reader.

For native final publication, the protected caller sets
`INPUT_OPERATION=finalize-lane` and supplies the absolute path to the
pinned publisher in `TRURETURING_REPORT_PUBLICATION`. Pass that executable
as the script operand to the full worker selected by
`TRURETURING_REPORT_WORKER_RUNTIME`.

```sh
"$TRURETURING_REPORT_WORKER_RUNTIME" --host-root "$GITHUB_WORKSPACE" report-worker run \
  "$TRURETURING_REPORT_PUBLICATION" cache-final-lane \
  --plan "$RUNNER_TEMP/module-plan.json" --lane "$MODULE_LANE"
```

The worker checks that the executable resolves to the selected publisher,
opens the plan and passes it on stdin to `report-final-lane` with the lane
and installation guard. A failed native invocation stops the worker.
Only the publisher prepares the lane, repairs prerequisites and resumes
from confirmed groups. Keep the [read protocol](../report-publisher-facts/README.md)
separate from publication.

Unbound calls fail before the driver starts. The private `dotnet` shim
rejects all calls with exit 1 and never forwards to a system .NET host.
Package checks still require the managed reader files.

The private Bash and Python proxies handle the shard launcher and the
Inspector prepare, batch and materials stream calls in Rust. If a direct
call to one of those three scripts loses its binding or has the wrong
form, the proxy exits 1 before starting an interpreter. The companion
still diagnoses the operands of prepare and batch. The original scripts
remain fingerprint inputs. Other interpreter calls keep their arguments.
This check applies to script operands received by the proxies. It does
not interpret shell command strings or control separately launched programs.

Both Report lanes use the selected checkout. The worker drops the donor
environment setting. Missing inputs use the pinned Mathlib producer.
A mismatched or unreadable producer stamp stops the shard and leaves the
directory intact. Neither lane runs the local Release seed script. A cold
checkout or a stale project reports the same skip or invalid timeout as
Actions dependency preparation. Linked checkouts keep their own skip
reason. Cold compilation still requires consent. The report fingerprint
still covers the script, and compiler publication owns its separate use.

## Actions dependency distribution

Use the same authenticated #451 input as for the public Lake archive. Select the worker built from the current source.

```sh
worker="$CARGO_TARGET_DIR/release/trureturing-report-worker"
TRURETURING_RUNTIME_ISSUER="dependencies/$PLATFORM" "$CARGO_TARGET_DIR/release/package-runtime" "$originals" "$worker" "$RUNNER_TEMP/dependencies-$PLATFORM.tar.gz"
```

The archive contains the worker, LICENSE and three Inspector pairs of Lake manifests and configurations. The worker selects the pairs from its compiled manifest. Keep all eight files together. The host supplies mise, the pinned Reg tools, Lake and Git. This distribution serves the complete Actions step below. Report publishing and public builds use their own archives.

## Ensure the compiler cache

The four Actions callers still use the issued managed preparation and guarded Mathlib fallback until the independent package and host switch are verified. Keep their pins available for rollback.

Run `trureturing-report-worker --host-root HOST prepare-dependencies FULL_BUILD=1` with `GITHUB_ACTIONS=true` and `RUNNER_TEMP` set to the job's temporary directory. The first stage reads the live root, Reg and the three private Inspector manifest and Lake file pairs. A checkout directory descriptor serializes producers. No installation, home lock, donor, Report shard or full project build is involved.

A matching stamp retains the existing outputs. Missing or corrupt stamps allow in-place repair. A different Mathlib partition or platform requires checking Omega before replacing the stale directory. The command counts missing Mathlib outputs and emits one `LEAN_CACHE` line on stdout for successful or degraded preparation. The worker skips the guarded fetch only when the receipt confirms warm Mathlib and zero missing outputs. Errors go to stderr with exit 2. INT and TERM take precedence with exits 130 and 143. The optional `lean-cache-ensure.jsonl` maintenance log is independent of the verdict.

The explicit argument authorizes preparation only. The command writes preparation stdout verbatim to `lean-compile-dependencies.log` there. A failure stops the step. A valid stream with one receipt reporting both warm Mathlib and numeric zero missing files skips the fallback. Empty, partial, unknown or malformed results require the guarded command.

The fallback retains the checkout descriptor. Its own receipt and Lake output stay out of the preparation log. It uses scoped inputs unless the job itself exports `FULL_BUILD=1`. In that case it rechecks the partition and requires `STRATALINT_ACCEPT_COLD_BUILD=1` for a cold project. Both routes refuse failed probes and check the selected Omega and Reg interface revisions. Lake runs `exe cache get` with private Git diff indexes. Fetch and prune reach the selected Git directly. The step propagates a nonzero child status after settling its process group. The existing Lake timeout applies.

The inventory counts a module as present when its .olean resolves to a nonempty regular file. Lean validates the contents on import. A matching trace can cause Lake to skip a missing product. After a successful fallback, the worker checks the inventory again under the same lock. Remaining gaps, a failed final scan or loss of any previously observed source cause exit 2. An absent or empty source tree throughout leaves the inventory unknown and preserves the Lake status. A complete hit requires no second scan.

Verus checks the production decisions for receipt completeness, fallback count, exit precedence, Git routing, admission, repair, failure, cleanup, archive selection, observation and exit. Native tests cover path and file identity, process groups, signal delivery, JSON and filesystem effects. The directory lock coordinates participating writers. It cannot serialize arbitrary external filesystem changes.

New generic runtime builds reject `ensure-cache` and `fetch-mathlib` before installation.
For local work, use the host's targeted build. Lake compiles missing dependencies in the current checkout.

## Build the high-memory roots

Run `trureturing-compiled-judge-runtime --host-root /absolute/lane oom-guard`
before building a lane that contains the two high-memory modules described in
[host issue 6360](https://github.com/the-omega-institute/trureturing/issues/6360).
The command runs `make lean` with one explicit `LEAN_TARGETS` path at a time,
first ExponentialImplicitParityPeriodThree and then VersionBOddCountUnderdetermines.
It skips absent roots and waits for each build to finish before continuing.
An invalid lane exits 2. A failed build stops the sequence and exits 1.
The lane's Makefile determines which compiler and cache to use.

## Probe a theorem against pinned Mathlib

Research operators can ask whether a single `exact?` invocation closes a candidate
before assigning a proof task. Put the bare `theorem` statement in a file and run

```sh
trureturing-compiled-judge-runtime --host-root "$lane" bindonly-probe "$statement" "$flight" 600
```

The flight ID and timeout are optional. The command runs `make lean LEAN_TARGETS=Mathlib`
in the selected lane. Once that build exits, the probe holds the checkout directory
while running `lake env` and the timed Lean search. It does not install tools,
borrow a donor or run a second cache preparation. Use this reader only after
other writers in that lane coordinate on the checkout directory (see #1110).
The timeout applies to Lean after preparation. The `.lean`, `.ensure.log` and `.out`
files are under `.lake/bindonly-probe/`. Both directories must be real directories
in this checkout. An interrupted runner reports an error. The `BINDONLY_PROBE` line reports
`closed` (exit 3), `open` (exit 0), or `error` (exit 2). An open search, including
a timeout, leaves the research question undecided. Check the saved output for details.

## Read a protected PR report selection

`trureturing-compiled-judge-runtime --host-root HOST restore-pr-reports SELECTION` runs the current PR report-cache reader for the supplied selection. It reads the roots and members once, validates the Lean module names, and passes that snapshot to the host's existing read-only report transport. The authenticated aggregate route uses the host's installed readers. A retired checkout activates the packaged archive readers and the host's pinned Reg workspace and provides the packaged managed utility reader to the same transport. The independently pinned PR Report facets reader lives in the release under `pr-report-readers/`.

The PR transport receives the installed runtime path in `TRURETURING_REPORT_FRONTIER`. Its `report-frontiers` command accepts one JSON line containing the triple of roots, members and direct dependencies. It requests each next set of modules by name. The transport replies with verified cache hits mapped to the modules they cover. A hit must be requested and cover its own module. The final line gives the visited and covered sets. Verus checks the hit and dependency eligibility decisions. Graph construction, traversal, archive authentication and transport remain outside the proof.

The same runtime supplies `TRURETURING_REPORT_FACT_INPUTS` for the preceding cache lookup. Its `report-fact-inputs` command consumes the producer pin, imports, explicit report references and per-module keys. It collapses compiler-only dependencies and computes the publisher's ordered SHA-256 inputs. A missing or invalid key blocks dependent reports. Cyclic utility references leave independent components available. Verus checks the lowercase digest predicate. Traversal, JSON ordering and hashing remain outside that proof.

`policy::entry` checks the operand count. `policy::accepts_report_selection` accepts the selection exactly when the names are valid and every root is a member. JSON decoding, filesystem reads, the installed Reg workspace and the remaining report-cache transport are trusted inputs to these decisions. The activation controls exercise both host layouts, repeated and empty selections, invalid entries and the child exit code.
