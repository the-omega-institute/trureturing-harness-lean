# Compiled judge runtime for Lean #109

The runtime supplies the compiler cache launcher, Inspector workspaces, compiled judge and typed-capacity test for trureturing. The existing PR #112 driver still runs the three stages and provides the four-target listing. The host pins both components. Only `ensure-cache` and `fetch-mathlib-roots` also accept an installed Tools archive.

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

The packager reads the trureturing-tools Git tree at `46ede580147cee8cf0cf0f717e274ee7b7e017a7`, the source of adopted tools #131. It reads Git blobs directly, then publishes the original `StrataLint.Lean.csproj` with locked NuGet dependencies and the exact .NET SDK from that tree, 10.0.103. Build with Rust 1.95.0 and Python 3.12 or newer. The archive report reader uses the managed fetch adapter and two Python modules from tools revision `cce70baf8f653afdac1bd832a5c7ccbb2ea0999d`. The shared host paths keep the original snapshot so other pinned runtimes can reuse the same worktree.

```sh
cargo +1.95.0 build --release --locked --manifest-path tools/compiled-judge-runtime/Cargo.toml --target-dir /absolute/build
python3 -I -B tools/compiled-judge-runtime/package.py /absolute/tools-git \
  /absolute/build/release/trureturing-compiled-judge-runtime \
  /absolute/stage/trureturing-compiled-judge-runtime-PLATFORM.tar.gz
```

The archive has a flat root with `trureturing-compiled-judge-runtime`, `runtime-files.txt`, `provenance.json`, and the 181 pinned source files under `tools/` and `LICENSE`. The 39 framework-dependent .NET publish files are under `managed/`. Keep the root layout and install .NET 10 on the host. The host supplies Bash, Git, Make, Python, its pinned Reg and Elan tools, and normal Lake compiler dependencies or caches. The original capacity fixture also requires the packaged `tools/StrataLint.Lean/Lean/LeanUtilityInputCommand.cs`.

CI builds Linux x86-64, Linux ARM64 and macOS ARM64 assets and uses the extracted executable in the activation controls. To run the same controls locally against an extracted archive, use the following command.

```sh
COMPILED_JUDGE_TEST_PAYLOAD=/absolute/extracted/asset \
  cargo +1.95.0 test --release --locked --manifest-path tools/compiled-judge-runtime/Cargo.toml --test activation
```

## Frozen refresh

Run `trureturing-compiled-judge-runtime --host-root HOST frozen-refresh` from an installation with the aggregate pin absent. The runtime prepares the same source files and Reg workspace projections under the install lock. It installs and resolves the frozen driver from `HOST/Meta/frozen-refresh/mise.toml`, runs that driver with no arguments from the host root, and holds the shared lock until the child exits. The frozen driver selects its ledger and managed producer.


## Public Make builds

Run `trureturing-compiled-judge-runtime --host-root HOST build [TARGET ...]`. Hosts with an aggregate pin must install the matching archive first. The runtime checks the installation stamp under the shared install guard. A host without the pin uses the component snapshot with the regular collision checks.

The runtime resolves the pinned Lake planner from `Meta/lake-build-plan/mise.toml` or, when that file is absent, `Meta/lean-build-workspace/mise.toml`. Rust checks the complete NUL-delimited argument groups before running the managed cache reader for each workspace. The build lock in the common Git directory spans all groups unless `LEAN_SKIP_LOCK=1`. A failed planner or reader stops the build with its exit code.

Named targets and empty target lists follow the original Make admission rules. A full build requires `FULL_BUILD=1`. The launcher uses the bundled managed cache reader by default and honors a nonempty `STRATALINT_LEAN_PRODUCER_DLL` override.

## Read compiled dependencies

After building `leanInspector/dependencyReadout`, create a private directory
under `.lake` with the prefix `compiled-dependencies-` and put the module
request in `request.json`. Pass only the directory name to
`trureturing-compiled-judge-runtime --host-root HOST read-dependencies REQUEST_DIR`.
The runtime holds the install guard, validates the installed archive or
activates the published workspace, then uses the cache reader to run
`dependencyReadout` in the Inspector Reg environment. The executable writes
`raw.json` in the same directory. A missing input, linked directory, or existing
output fails the request. The caller owns the directory and checks completeness.

## Measure frozen declarations

After preparing the scoped report, run
`trureturing-compiled-judge-runtime --host-root HOST read-frozen-dependencies REQUEST OUTPUT`.
Resolve both paths relative to the host or pass absolute paths. The request
contains the module names. The output must be absent. The caller validates
the resulting Lake measurements against the declarations in the report.

The reader takes the shared installation lock and uses the existing
prebuilt cache checks. It runs `leanInspector/frozenDependencies` in a
private sibling of the prepared Reg workspace, with the existing configuration
oleans and traces. It never activates a different snapshot or fetches an
archive. A failed Lake command leaves the requested output absent.

## Prepare the project cache

The Actions cache producer calls `make lean-cache-prepare FULL_BUILD=1`. With the workspace release installed, the corresponding command is `FULL_BUILD=1 trureturing-compiled-judge-runtime --host-root HOST prepare-cache`. Pass `--regenerate` to rebuild module reports. The runtime activates the shared workspace and the 162 registered report inputs, then runs its original `build_inputs.py prepare-cache` from the host root under the installation lock. It honors a supplied managed reader and otherwise selects the bundled reader. The host's input selection, sparse plan, report workspace and invocation-local build-work record govern the result.

Explicit report regeneration uses the two original tools #174 drivers from `50ebb299a24d9f9b46ba2c280def6783ae619cb4`. Prepare this Git revision in the local tools repository before packaging. The runtime installs the cache-specific preparation script alongside the historical scripts and resolves the new native regenerator from the verified release. Regeneration retains the compiled Reg interface required by the read-only Lake report workspace.

## Ensure the compiler cache

Use `FULL_BUILD=1 trureturing-compiled-judge-runtime --host-root HOST ensure-cache` for the public cache ensure command. The Rust launcher starts the packaged managed reader directly, preserves the maintenance observer and forwards the native receipt. On a pinned host the archive stamp must match the lock under the shared install guard. Without a pin the runtime stages its own workspace and binds its own Inspector inventory. A caller may supply a donor or a reader and set `LEAN_CACHE_RESTORE_DEPENDENCIES=1` for a linked checkout. The compile layer uses `fetch-mathlib` to run the original guarded `lake exe cache get` when the receipt identifies missing dependency oleans.

For explicit Mathlib module roots, run
`trureturing-compiled-judge-runtime --host-root HOST fetch-mathlib-roots ROOT ...`.
At least one `Mathlib` or dotted `Mathlib.*` module name is required. The runtime passes each root unchanged to guarded `lake exe cache get`. Options, file paths and glob expressions are outside this named-root command. The compile-layer `fetch-mathlib` entry accepts no suffix arguments.

This named-root entry also accepts hosts with `Meta/tools-release.json`. If the aggregate archive is installed, the runtime checks its pin and installation stamp under the shared install lock, uses the host's prepared Reg workspace and launches the packaged managed reader and Git adapter. It honors a supplied managed reader override. If the archive is absent, the runtime adds the files its workspace needs through the regular snapshot admission. Occupied paths with different contents cause a refusal. The cache ensure command requires the archive to be installed whenever that pin is present.
