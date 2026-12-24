# Compiled judge runtime for Lean #109

The runtime supplies the compiler cache launcher, Inspector workspaces, compiled judge and typed-capacity test for trureturing. The existing PR #112 driver still runs the three stages and provides the four-target listing. The host pins both components and selects the runtime only when the aggregate `Meta/tools-release.json` entry is absent.

The frozen entry also installs the compiler sources, project and lock files, build policy, and scripts listed in `frozen-inputs.txt`. The frozen report hashes these files through the host’s shared Lean producer registration. The archive takes them from the same pinned Git tree as the cache reader.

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

The packager reads the trureturing-tools Git tree at `46ede580147cee8cf0cf0f717e274ee7b7e017a7`, the source of adopted tools #131. The same local Git repository must contain public Make launcher revision `beac0d256a8e748a1ec0ea8e37c4840190463162`. It reads Git blobs directly, then publishes the original `StrataLint.Lean.csproj` with locked NuGet dependencies and the exact .NET SDK from that tree, 10.0.103. Build with Rust 1.95.0 and Python 3.12 or newer.

The frozen managed source restores YamlDotNet 16.3.0, which the enabled NuGet audit rejects as GHSA-r5w3-c3gf-w53h. Before the locked publish, the packager changes only `Directory.Packages.props`, `tools/StrataLint.Engine/packages.lock.json` and `tools/StrataLint.Lean/packages.lock.json` to YamlDotNet 18.1.2 and its verified NuGet lock `contentHash`. This lock value is the feed's lock metadata. It is distinct from the downloaded `.nupkg` SHA-512, which is checked separately and recorded as `archive_sha512` in `provenance.json`. Missing or already-patched input is an error. The locked publish uses fresh package and HTTP caches so a runner's stale bytes cannot satisfy a different lock hash. The Tools archive, source revision, audit settings and all other managed inputs remain unchanged. `provenance.json` records this bounded substitution.

```sh
cargo +1.95.0 build --release --locked --manifest-path tools/compiled-judge-runtime/Cargo.toml --target-dir /absolute/build
python3 -I -B tools/compiled-judge-runtime/package.py /absolute/tools-git \
  /absolute/build/release/trureturing-compiled-judge-runtime \
  /absolute/stage/trureturing-compiled-judge-runtime-PLATFORM.tar.gz
```

The archive has a flat root with `trureturing-compiled-judge-runtime`, `runtime-files.txt`, `provenance.json`, the public Make launcher, and the 181 pinned source files under `tools/` and `LICENSE`. The 39 framework-dependent .NET publish files are under `managed/`. Keep the root layout and install .NET 10 on the host. The host supplies Bash, Git, Make, Python, its pinned Reg and Elan tools, and normal Lake compiler dependencies or caches. The original capacity fixture also requires the packaged `tools/StrataLint.Lean/Lean/LeanUtilityInputCommand.cs`.

CI builds Linux x86-64, Linux ARM64 and macOS ARM64 assets and uses the extracted executable in the activation controls. To run the same controls locally against an extracted archive, use the following command.

```sh
COMPILED_JUDGE_TEST_PAYLOAD=/absolute/extracted/asset \
  cargo +1.95.0 test --release --locked --manifest-path tools/compiled-judge-runtime/Cargo.toml --test activation
```

### Assemble a Report worker candidate

To build both components from their pinned Git objects, run the following
from the runtime project. The last argument must be a new directory.

```sh
cargo +1.95.0 run --release --offline --locked --bin build-report-worker -- \
  /path/to/harness-lean /path/to/tools /path/to/new-build
```

The Harness-Lean repository must contain the worker and publication commits
listed in `src/worker_build.rs`. The Tools repository needs the revisions
listed in `src/worker_package.rs` and `src/worker_package_source.rs`.
Install Rust 1.95.0 and the pinned .NET SDK
and populate the Cargo cache for both lock files in advance. The two source
trees and their build outputs stay in separate directories. Keep the absolute
build location fixed when comparing rebuilds because the historical Lake seed
command embeds its compiler project directory.

The command checks both Cargo locks, builds the pinned assembler and programs,
then compares both executable members and their declared digests with the
fresh builds. It checks both Inspector Lean files and both Python adapters
individually against their Git blobs and verifies the recorded revisions
and file list. Before creating the candidate directory it verifies that the
archive contains one regular 0644 shard reader matching the pinned digest,
original source and installed file record.
It contains `worker.tar.gz` and a separate `build.json` with the source
revisions, platform, lock digests, program provenance and archive digest.
The record describes a local build and supplies no publication credentials.

Build both binaries in this crate with `cargo build --release --locked`.
Run the local packaging binary with four paths.

```sh
package-report-worker TOOLS_GIT RUNTIME_BINARY PUBLICATION_BINARY OUTPUT.tar.gz
```

Use the platform's compiled judge runtime and compiler publication executables.
The input repository must contain the four original Tools commits.
The assembler reads the shard module from the base revision and checks its
SHA-256 before adding the worker adapter at two fixed byte boundaries.
The adapter comes from Tools c3c1b87c (Apache-2.0) with a change to preserve
the BadZipFile cause from the paired publisher. The original module still
handles other callers. No code is rewritten at runtime. The assembler
checks the full result before staging it. The shard_reader record gives
the base revision, original_sha256 and installed_sha256.
The shared `tools/lean-inspector` workspace uses `lakefile.lean`, `Inspector.lean`,
`materials.py` and `native.py` from the base revision
`46ede580147cee8cf0cf0f717e274ee7b7e017a7`. All four must match the installed
workspace byte for byte. The compiler key includes the entire Lake file.
Use a publication binary providing `pack-report-shard`.
The candidate keeps the 181 runtime entries and the separate recovery list.
The managed reader and its 39 files still serve older consumers.
`provenance.json` records the base revision and both executable digests.
`inspector.revision` and `inspector.files` identify all four shared files.
The packager uses Git, the pinned .NET SDK and system zlib, and installs the
completed archive by hard link into an existing directory without replacement.
The current release workflow continues to use `package.py`.

## Frozen refresh

Run `trureturing-compiled-judge-runtime --host-root HOST frozen-refresh` from an installation with the aggregate pin absent. The runtime prepares the same source files and Reg workspace projections under the install lock. It installs and resolves the frozen driver from `HOST/Meta/frozen-refresh/mise.toml`, runs that driver with no arguments from the host root, and holds the shared lock until the child exits. The frozen driver selects its ledger and managed producer.


## Public Make builds

Run `trureturing-compiled-judge-runtime --host-root HOST build [TARGET ...]` in the host without the aggregate pin. The runtime prepares the shared workspace, resolves the host's planner from `Meta/lake-build-plan/mise.toml`, and runs the tools #165 launcher with the target arguments and the host as its working directory. The public launcher is installed at `tools/scripts/worktree/lean-cache-public-build.sh`. Earlier judge and frozen releases can reuse the same checkout and their original launcher.

Named targets and empty target lists follow the original Make admission rules. A full build requires `FULL_BUILD=1`. The launcher uses the bundled managed cache reader by default and honors a nonempty `STRATALINT_LEAN_PRODUCER_DLL` override.

## Prepare the project cache

The Actions cache producer calls `make lean-cache-prepare FULL_BUILD=1`. With the workspace release installed, the corresponding command is `FULL_BUILD=1 trureturing-compiled-judge-runtime --host-root HOST prepare-cache`. Pass `--regenerate` to rebuild module reports. The runtime activates the shared workspace and the 162 registered report inputs, then runs its original `build_inputs.py prepare-cache` from the host root under the installation lock. It honors a supplied managed reader and otherwise selects the bundled reader. The host's input selection, sparse plan, report workspace and invocation-local build-work record govern the result.

Explicit report regeneration uses the two original tools #174 drivers from `50ebb299a24d9f9b46ba2c280def6783ae619cb4`. Prepare this Git revision in the local tools repository before packaging. The runtime installs the cache-specific preparation script alongside the historical scripts and resolves the new native regenerator from the verified release. Regeneration retains the compiled Reg interface required by the read-only Lake report workspace.

## Ensure the compiler cache

Use `FULL_BUILD=1 trureturing-compiled-judge-runtime --host-root HOST ensure-cache` for the public cache ensure command. The runtime activates the original launcher and maintenance observer, selects the managed cache reader and forwards the native receipt. A caller may supply a donor or a reader and set `LEAN_CACHE_RESTORE_DEPENDENCIES=1` for a linked checkout. The compile layer uses `fetch-mathlib` to run the original guarded `lake exe cache get` when the receipt identifies missing dependency oleans.

For explicit Mathlib module roots, run
`trureturing-compiled-judge-runtime --host-root HOST fetch-mathlib-roots ROOT ...`.
At least one `Mathlib` or dotted `Mathlib.*` module name is required. The runtime passes each root unchanged to guarded `lake exe cache get`. Options, file paths and glob expressions are outside this named-root command. The compile-layer `fetch-mathlib` entry accepts no suffix arguments.

This named-root entry also accepts hosts with `Meta/tools-release.json`. If the aggregate archive is installed, the runtime checks its pin and installation stamp under the shared install lock, uses the host's prepared Reg workspace and launches the packaged managed reader and Git adapter. It honors a supplied managed reader override. If the archive is absent, the runtime adds the files its workspace needs through the regular snapshot admission. Occupied paths with different contents cause a refusal. Compiler-layer recovery also supports the installed aggregate route.

## Recover a downloaded compiler layer

```sh
trureturing-compiled-judge-runtime --host-root HOST recover-compile-layer \
  --stage common --artifacts DIR [--target MODULE ...]
```

Stages are `common`, `0`, `1`, `2` and `3`. The command reads the producer's
`DIR/STAGE.tar.gz` and emits the existing `LEAN_COMPILE_LAYER` receipt.
The caller owns archive cleanup after a successful command. Invalid arguments
return 2. Inventory, admission and installation failures return 1.

On an aggregate checkout the archive pin, installation stamp and original
inventory bind the installed Lean sources. The shared
`build/tools-releases/install.lock` is held through recovery. On a checkout
with the Reg components, the runtime first stages its inventoried Inspector
sources and the Reg owner's current Lake projections. The interface inventory
authenticates the independently pinned package and its sources. The command
takes the existing exclusive, nonblocking cache writer lock keyed by the
canonical `.lake` directory before opening the archive.

The bundled Python observer uses Git and Lean headers to determine the
checked-out source, module ownership, import closure and stage partition. It
also computes the existing Lake configuration fingerprint and describes the
allowed and required paths for each Lake compiler variant. Porting that
observation to Rust requires preserving the installed aggregate inventory, Reg
interface binding, JSON fingerprint encodings and the four-worker partition's
ordering and tie breaks.

Rust validates gzip and tar, SHA-256, terminal manifest, identity, permitted
members, and required compiler outputs and hash companions. It stages the
files privately under `.lake`, checks for destination conflicts across the
whole stage, and creates non-replacing links. On an installation error it
rolls back its links and empty directories. Same-source Verus checks the
member and publication decisions. Filesystem and decoder behavior are
exercised by the packaged replay fixture. During publication,
`.lake/.compile-layer-recovery-pending-v1` holds the validated outputs and
their relative paths. If publication is interrupted, the next recovery
acquires the writer lock, removes links that still match those staged
inodes, and retries from the archive. Replaced files retain their ownership
and the normal destination-conflict checks apply.

## Verify published module shards

The selected source and the protected workflow checkout are separate inputs.

```sh
trureturing-compiled-judge-runtime --host-root HOST module-shard-recovery prepare WORKFLOW EXACT
trureturing-compiled-judge-runtime --host-root HOST module-shard-recovery utility-inputs MODULE
trureturing-compiled-judge-runtime --host-root HOST module-shard-recovery restore KIND STAGED VERSION MODE TARGETS
```

Use `true` or `false` for EXACT and STAGED. WORKFLOW is the protected checkout,
resolved relative to HOST when supplied as a relative path. With a source
issuer, ordinary preparation runs the source installer and exact preparation
runs the workflow installer. The original action reads that installed
archive. With the issuer absent, preparation activates the pinned Reg
workspace and the packaged Inspector sources. The runtime runs the pinned
published-shard reader directly. Within that process tree, its workspace
inventory keeps the original Git selection, including untracked, non-ignored
sources, and adds installed Inspector sources from the package manifests. The utility parser uses the packaged .NET build and its
existing command-line contract. The caller runs the source action tests with
the tools directory provided by preparation. The source's
Chrono selection, cache keys, Elan, and Lake verification are caller steps.

KIND is `compiler`, `report`, or an empty string for ordinary combined
recovery. VERSION is the addressed Release tag or an empty string for rolling
recovery. MODE is `targets` for whitespace-delimited modules or
`targets-file` for a file. An empty target file exits successfully. A
missing rolling publication permits the caller's local build. Staged reads
append the original candidate digest to `GITHUB_OUTPUT`. An addressed
publication failure returns a nonzero exit status.

### Protected report worker

`report-worker prepare` materializes the independent Inspector workspace and
prints the directory containing the Report reuse readers. As in #226, the
installer compares the staged Reg workspace with the host under its install
lock. It then opens the shared guard again to select the reader directory
for `GITHUB_OUTPUT` before printing the package reader path. Recovery sources
stay separate from the compiler inventory. Prepare rejects historical sources
without invoking an installer. The protected publisher supplies their pinned
workspace. `report-worker run SCRIPT [ARGS...]` supplies the packaged
reader and its managed DLL to the verified owner's report worker. The
`STRATALINT_LEAN_PRODUCER_DLL` reader is packaged from Tools #214. The report
inventory still checks the compiler plan against the selected checkout.

On an independent checkout, `report-worker run` binds `python3` in its private
command directory when the package includes the companion publisher. In the
checkout root with both DLL variables pointing to the packaged reader, it
routes `python3 <absolute-root>/tools/lean-inspector/native.py` for `prepare`,
`module` and `batch` to the corresponding `inspector-*` commands. It also routes
`python3 -I tools/lean-inspector/materials.py stream SPOOL` and its canonical
absolute path to `inspector-materials-stream`. Other calls use the original
interpreter. Standalone restore and historical workspaces retain their own
Python commands.
