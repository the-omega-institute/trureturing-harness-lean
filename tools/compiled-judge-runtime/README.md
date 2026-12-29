# Compiled judge runtime for Lean #109

The runtime supplies the compiler cache launcher, Inspector workspaces, compiled judge and typed-capacity test for trureturing. The existing PR #112 driver still runs the three stages and provides the four-target listing. The host pins both components and selects the runtime only when the aggregate `Meta/tools-release.json` entry is absent.

The frozen entry also installs the compiler sources, project and lock files, build policy, and scripts listed in `frozen-inputs.txt`. The frozen report hashes these files through the host’s shared Lean producer registration. The shared files retain the original Tools snapshot even when the managed reader uses a different revision.

## Run

With the archive extracted or installed by the host's versioned mise binding, put its executable and the pinned `trureturing-compiled-judge` on PATH. The runtime resolves its payload next to the physical executable.

```sh
trureturing-compiled-judge-runtime --host-root /absolute/host
```

Use a Git worktree with the normal root Makefile, Lake manifests and Elan toolchain. Relative `TRURETURING_REG_CONFIG_DIR` values resolve from the host root. The default is `.config/mise/conf.d`. The launcher selects `trureturing-reg-workspace` through mise and `reg-workspace.toml`. It preserves existing `TRURETURING_INTERFACE_INVENTORY` and `TRURETURING_REG_MANIFEST` values and resolves missing values through `reg-interface.toml`.

The launcher passes the absolute path of `managed/StrataLint.Lean.dll` as both `STRATALINT_LEAN_PRODUCER_DLL` and `STRATALINT_NATIVE_DOTNET_CLI`. A temporary `make` adapter sets `TRURETURING_COMPILED_JUDGE_RUNTIME=1` on the driver's `make -C HOST lean LEAN_TARGETS=…` call. It then executes the real `make` with the original PATH. The host Makefile uses that marker, the absent aggregate entry and both component pins to bypass aggregate installation for this scoped build. The original launcher still guards the build and compiled judge, and the driver runs typed capacity from its original working directory. Build and test processes see the current D5 and Reg worktree, including changed and untracked files.

## Files in the host

The Reg workspace owner runs `prepare HOST STAGE/tools` against the live host locks and the three packaged Lake manifests. The runtime compares the staged sources and resulting `.lake/package-overrides.json` files with their destinations under `HOST/tools`. Existing regular files with matching bytes and execute bits are reused. Missing files are installed as complete files under the existing exclusive `build/tools-releases/install.lock`. Missing indexed paths must be restored through Git. Different bytes or modes, linked or non-directory owned parents, and unexpected overrides fail with the affected path. Unrelated files, links and build outputs stay in place.

A shared lock and a fresh comparison protect the activated snapshot through the driver's exit. The driver inherits that lock so a killed launcher cannot release the snapshot while the driver is still using it. Existing shared readers can acquire their own locks. Direct edits to live inputs outside this lock remain visible to the processes reading them.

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

Set `TRURETURING_RUNTIME_ISSUER` for each invocation. The packager accepts a supported platform alone or with the `restore633/`, `profiles/` or `preparation/` prefix. A missing or invalid selector fails before staging. Use a new output path for each invocation. The build reads the pinned archives directly. The Tools URL and revision identifiers in `provenance.json` describe their source history.

The archive has a flat root with `trureturing-compiled-judge-runtime`, `runtime-files.txt`, `provenance.json`, the public Make launcher, and the 181 pinned source files under `tools/` and `LICENSE`. The 39 framework-dependent .NET publish files are under `managed/`. Keep the root layout and install .NET 10 on the host. The host supplies Bash, Git, Make, Python, its pinned Reg and Elan tools, and normal Lake compiler dependencies or caches. The original capacity fixture also requires the packaged `tools/StrataLint.Lean/Lean/LeanUtilityInputCommand.cs`.

Before publication the Rust packager reads each completed archive and checks that it contains exactly one regular launcher with mode `0755` and the expected bytes. The workflow treats the original restore and profile launchers as data. It packages twice on each platform and compares the archives byte for byte before running the runtime and activation tests. To run the activation controls locally against an extracted archive, use the following command.

```sh
COMPILED_JUDGE_TEST_PAYLOAD=/absolute/extracted/asset \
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

Run `trureturing-compiled-judge-runtime --host-root HOST build [TARGET ...]` in the host without the aggregate pin. The runtime prepares the shared workspace, resolves the host's planner from `Meta/lake-build-plan/mise.toml`, and runs the tools #165 launcher with the target arguments and the host as its working directory. The public launcher is installed at `tools/scripts/worktree/lean-cache-public-build.sh`. Earlier judge and frozen releases can reuse the same checkout and their original launcher.

Named targets and empty target lists follow the original Make admission rules. A full build requires `FULL_BUILD=1`. The launcher uses the bundled managed cache reader by default and honors a nonempty `STRATALINT_LEAN_PRODUCER_DLL` override.

## Prepare the project cache

Use `make lean-cache-prepare FULL_BUILD=1` to prepare compiler artifacts and module reports. With the workspace release installed, the corresponding command is `FULL_BUILD=1 trureturing-compiled-judge-runtime --host-root HOST prepare-cache`. Pass `--regenerate` to rebuild module reports. The runtime activates the shared workspace and the 162 registered report inputs, then runs the selected preparation command from the host root under the installation lock. It honors a supplied managed reader and otherwise selects the bundled reader.

The generic distribution retains the two original tools #174 drivers from `50ebb299a24d9f9b46ba2c280def6783ae619cb4`. The dedicated [cache preparation distributions](https://github.com/the-omega-institute/trureturing-harness-lean/issues/684) serve the two current Make selections. Their launcher uses this same public command. Both use a Rust reader and callback for the final Report build. The reader holds the installation lock, reads the pins and acquires the physical cache writer before checking the workspace. It checks Omega, then each remaining Git HEAD in manifest order, then the selected interface using the existing prebuilt inventory. A missing or mismatched dependency stops preparation. This path never fetches a donor, provisions a dependency or selects a remote cache, even with `FULL_BUILD=1`. The reader applies the existing CI allowance only to the Report command when no outer timer is active.

The callback runs under both locks. It accepts the selected Lake executable with either `:moduleReports` or the ordered `+name:report` targets. Only the full target supports `--regenerate`. The private callback checks the selected launcher and inputs, host, full report arguments, temporary workspace and both live locks before cleanup. Lock contention alone cannot identify the holder. A missing command, denied access or a symlink at the report state root stops cleanup. Other lookup errors keep the Python 3.12 absence rules. Keep only `producer`, `interface`, `reg`, `reg-interface` and `judge-inputs`. Preserve links with those names. Unlink other links and remove generated directories and files. Forward the original build command with `STRATALINT_INSPECTOR_REGENERATE_REPORTS=1` from the checkout. A failed build leaves cleanup in effect, emits the failure phase and returns 1.

The reader owns a private sibling of `tools/lean-inspector-reg` until the command finishes. The callback populates it inside the compute allowance. When the budget runner wraps the callback, a private file relays INT and TERM without interrupting budget accounting. The reader removes its own directory even if the runner kills the callback. Only Lake's `-d` changes. Keep the real build outputs visible. Use the manifest and overrides to cover the root and each package slot, including source and resolved configuration names. Link existing configuration oleans and traces. Put directories at missing trace paths and every lock path so Lake cannot refresh stale configurations. Wait for Lake before removing the view. Retain the first interrupt status and the `native-prebuilt-workspace` phase record.

Use the compiled runtime workflow to build `cache-prepare/Cargo.toml` in its own target directory. The issuer with `TRURETURING_RUNTIME_ISSUER=preparation/$PLATFORM` takes the directory of #839 `from.273.tar.gz` and `from.157.tar.gz` inputs, the new launcher and an absent output directory. It verifies both digests before publishing the pair and removes the previous cleanup and preparation drivers. The launcher reads its profile from the presence of exactly one of `tools/lean-inspector/cache_work_profile.json` (273) and `tools/lean-inspector/cache_prepare_profile.json` (157). Each marker carries the profile and the digest of the original caller. The issuer records the digest of the marker in the package provenance. Separate paths allow both profiles to use the same checkout. A missing or mixed profile fails before staging. Preserve the original pin and digest of each profile for independent rollback.

Both profiles require `FULL_BUILD=1` and a private log directory before clearing the prior work file. Rust validates the registered inputs with the Report inventory. For an ordinary build it reads `STRATALINT_LEAN_BUILD_TARGETS` or the defaults, adds the three Inspector programs, and sorts the distinct targets. The dedicated launcher reads utility inputs once under the installation lock. The launcher owns its process group and charges any inactive allowance before it reads the JSON. A relative temporary directory is resolved in the caller before changing to the host. The full writer checks the selected Lake file and runs its absolute path. A missing or non-executable selection stops the build before any program group starts. Only claims for registered module paths join the registered names and `LeanInformationAudit.TemplateEnrollment` in the compilation manifest. The guarded launcher builds programs and then modules. The first failure stops the sequence and replays standard output followed by standard error. Both paths use the guarded prebuilt Report build and call the Rust work recorder directly.

A nonempty `LEAN_CACHE_SPARSE_PLAN` selects sparse preparation. Rust reads the union of rebuilt and removed modules, checks the producer, and selects changed executable roots in sorted order. Before selecting Lake, it compares the producer with the workspace Release DLL by device and inode. For the same file, including links, Rust runs `dotnet msbuild` on the staged StrataLint.Lean project in Release question mode (`-question`) with `FULL_BUILD=0`. An unavailable tool or unsuccessful query stops preparation with exit 1. A separate producer skips the query. The three fixed Inspector roots come from the two pinned #839 distributions. The other executable roots and default libraries come from the three Lake package files. After the selected programs, the dedicated launcher writes the full Inspector input table even when the program list is empty. It retains configuration paths in declaration order with the first occurrence of each path, sorts module names and validates utility claims against source bytes. It updates `report-format` before `module-inputs.json` and replaces only files whose bytes have changed. In the original order of `module-inputs.json`, rebuild a changed module or one missing its ZIP or prior input. Compare remaining inputs byte for byte and decode claims only when the bytes match. Rebuild if any claim changed. For a nonempty result, prepare the scope and pass the corresponding `+name:report` targets to Lake.

Each selected program group, input discovery and scope compilation enters the Rust writer with `FULL_BUILD=0`. The launcher holds the installation lock throughout. Program groups and scope compilation also acquire the common Git build lock unless `LEAN_SKIP_LOCK=1`. The writer checks the pins and Reg under the same lock ordering as the final reader. It probes Mathlib and project oleans, retires obsolete root outputs and checks the project again after removal. A failed probe stops the build. A cold project can proceed without full-build consent. The `lake-local` receipt records both states and a skipped archive. These steps neither fetch a donor nor write a donor stamp.

The writer checks each requested program group or scope against the current plan while holding the lock. It can materialize Omega and the interface before the timed command. An absolute `LAKE_BIN` also supplies the `lake` name to helpers that search PATH. Only this executable enters a temporary directory on the reader's PATH. The local artifact environment and any inactive CI allowance apply to the selected command only. The timed input producer receives the physical writer descriptor number over a private socket from the reader. It verifies the file identity, the exclusive lock and the live channel before processing inputs. Scope compilation still calls `build_inputs.py compile-scope-with-writer`. The Rust writer starts the command or its `timeout` process as group leader. With an inactive allowance it locks the shared file, reserves the balance, sets `STRATALINT_CI_COMPUTE_ACTIVE=1` for the command and charges elapsed time on return. An active allowance is never charged twice. It keeps the cache lock through group cleanup and output draining. Ordinary program and module builds use the Rust full writer.

The full writer requires an installed preparation profile, the installation lock, `FULL_BUILD=1` and no sparse plan. Each program group must match its exact directory and selected targets in order. The parent binds the private module list to its absolute path and original bytes. Only after every program group succeeds does the child construct the fixed `leanInspector/compileReportModules` call. It checks the file under the cache writer before provisioning and again before launching Lake. It rejects changes, links and nonregular files. The shared writer resolves the donor and archive policy, retires old owners, probes the project again if needed and requires `STRATALINT_ACCEPT_COLD_BUILD=1` for a cold project. Provisioning and dependency materialization precede the command allowance. A full build retains its artifact settings. The separate Report shard worker keeps its own command and timeout handling.

Explicit regeneration, changed shared Inspector inputs, an unknown program obligation and a space-separated scope over 65,536 bytes each require a full build. In that order, write the first applicable reason with the original target commit and base manifest digest to `LEAN_CACHE_SPARSE_FALLBACK_FILE` and exit 2. Leave the full build to the caller. Empty selection succeeds without publishing work. Invalid plan syntax, duplicate keys in the plan or outer module table, and I/O failures return 2. Missing required fields return 1. Child failures propagate their status.

After a successful report build, the selected launcher records the program and report counts in `STRATALINT_LEAN_BUILD_WORK_FILE` (default `build/lean-cache/build-work.json`). A positive count is a lower bound. Zero requires complete classification. Unknown work is `null`. Invalid activity prevents publication. The recorder emits the timing summary before the work record. Unmatched start and finish counts or a negative interval give a null duration. Missing or invalid timing data produces a diagnostic and leaves work admission unchanged.

Verus checks exact byte equality, the five retained names, rejection order, exit mapping, profile selection, caller layout, activity admission, timing boundaries, counter updates, duration and the diagnostic prefix. For the prebuilt view Verus checks the target shape, full versus sparse admission, local path selection and the three configuration entry decisions. For ordinary preparation Verus checks target syntax, the exact set of programs including the three fixed tools, and the union of registered modules, the template and all selected claims. The module step requires a successful program result. For sparse preparation Verus checks full versus scoped dispatch, the lock policy, the cold and failed probe decisions, the union, root selection, ordered scan and first failed row, byte equality before claim lookup, fallback priority, and the bound on the supplied size. The file adapter supplies absence or both byte strings for each unchanged module. Standard library ordering and iteration, filesystem I/O, JSON and TOML conversion, package lookup, argument formatting and measurement, external commands, hashing and arbitrary-precision arithmetic remain trusted. The Rust launcher keeps the previous record on early rejection or failed deletion. Input failures after deletion, failed builds and an empty sparse selection leave no work record.

## Ensure the compiler cache

Use `FULL_BUILD=1 trureturing-compiled-judge-runtime --host-root HOST ensure-cache` for the public cache ensure command. The runtime activates the original launcher and maintenance observer, selects the managed cache reader and forwards the native receipt. A caller may supply a donor or a reader and set `LEAN_CACHE_RESTORE_DEPENDENCIES=1` for a linked checkout. The compile layer uses `fetch-mathlib` to run the original guarded `lake exe cache get` when the receipt identifies missing dependency oleans.

For explicit Mathlib module roots, run
`trureturing-compiled-judge-runtime --host-root HOST fetch-mathlib-roots ROOT ...`.
At least one `Mathlib` or dotted `Mathlib.*` module name is required. The runtime passes each root unchanged to guarded `lake exe cache get`. Options, file paths and glob expressions are outside this named-root command. The compile-layer `fetch-mathlib` entry accepts no suffix arguments.

This named-root entry also accepts hosts with `Meta/tools-release.json`. If the aggregate archive is installed, the runtime checks its pin and installation stamp under the shared install lock, uses the host's prepared Reg workspace and launches the packaged managed reader and Git adapter. It honors a supplied managed reader override. If the archive is absent, the runtime adds the files its workspace needs through the regular snapshot admission. Occupied paths with different contents cause a refusal. Other entries require the aggregate pin to be absent.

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
in the selected lane and checks the generated file through the managed cache reader.
The timeout applies to Lean after preparation. The `.lean`, `.ensure.log` and `.out`
files are under `.lake/bindonly-probe/`. The `BINDONLY_PROBE` line reports
`closed` (exit 3), `open` (exit 0), or `error` (exit 2). An open search, including
a timeout, leaves the research question undecided. Check the saved output for details.

## Read a protected PR report selection

`trureturing-compiled-judge-runtime --host-root HOST restore-pr-reports SELECTION` runs the current PR report-cache reader for the supplied selection. It reads the roots and members once, validates the Lean module names, and passes that snapshot to the host's existing read-only report transport. The authenticated aggregate route uses the host's installed readers. A retired checkout activates the packaged archive readers and the host's pinned Reg workspace and provides the packaged managed utility reader to the same transport. The independently pinned PR Report facets reader lives in the release under `pr-report-readers/`.

The PR transport receives the installed runtime path in `TRURETURING_REPORT_FRONTIER`. Its `report-frontiers` command accepts one JSON line containing the triple of roots, members and direct dependencies. It requests each next set of modules by name. The transport replies with verified cache hits mapped to the modules they cover. A hit must be requested and cover its own module. The final line gives the visited and covered sets. Verus checks the hit and dependency eligibility decisions. Graph construction, traversal, archive authentication and transport remain outside the proof.

The same runtime supplies `TRURETURING_REPORT_FACT_INPUTS` for the preceding cache lookup. Its `report-fact-inputs` command consumes the producer pin, imports, explicit report references and per-module keys. It collapses compiler-only dependencies and computes the publisher's ordered SHA-256 inputs. A missing or invalid key blocks dependent reports. Cyclic utility references leave independent components available. Verus checks the lowercase digest predicate. Traversal, JSON ordering and hashing remain outside that proof.

`policy::entry` checks the operand count. `policy::accepts_report_selection` accepts the selection exactly when the names are valid and every root is a member. JSON decoding, filesystem reads, the installed Reg workspace and the remaining report-cache transport are trusted inputs to these decisions. The activation controls exercise both host layouts, repeated and empty selections, invalid entries and the child exit code.
