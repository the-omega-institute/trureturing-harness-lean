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

## Read a protected PR report selection

`trureturing-compiled-judge-runtime --host-root HOST restore-pr-reports SELECTION` runs the current PR report-cache reader for the supplied selection. It reads the roots and members once, validates the Lean module names, and passes that snapshot to the host's existing read-only report transport. The authenticated aggregate route uses the host's installed readers. A retired checkout activates the packaged archive readers and the host's pinned Reg workspace and provides the packaged managed utility reader to the same transport. The independently pinned PR Report facets reader lives in the release under `pr-report-readers/`.

`policy::entry` checks the operand count. `policy::accepts_report_selection` accepts the selection exactly when the names are valid and every root is a member. JSON decoding, filesystem reads, the installed Reg workspace and the remaining report-cache transport are trusted inputs to these decisions. The activation controls exercise both host layouts, repeated and empty selections, invalid entries and the child exit code.

## Supervise the three no-slot compiler commands

Lean #209 adds `trureturing-report-supervisor --host-root HOST --role ROLE -- COMMAND [ARG ...]`. Install the platform archive with its flat layout and keep the executable name. Pass the live checkout root as `HOST` and invoke from the caller's working directory. Keep this public CLI across both standalone package revisions so the host can switch versions by changing one profile pin.

The native entry serves these no-slot callers in the host repository. Each caller owns the program and arguments it puts after `--`.

- The compile checkpoint action uses `lean-layer-${stage}`. Its current payload puts all module names after a single `--target` when the target list is nonempty. [Checkpoint caller](https://github.com/the-omega-institute/trureturing/blob/abc33814599708ba8ca2a4a88f74311d708240ce/.github/actions/lean-compile-checkpoint/run.mjs#L12-L31)
- The Release seed and cache producer actions use `lean-release-build` and `lean-cache-slice`, respectively. [Release seed caller](https://github.com/the-omega-institute/trureturing/blob/abc33814599708ba8ca2a4a88f74311d708240ce/.github/actions/lean-cache-release-seed/action.yml#L165-L180) · [Cache producer caller](https://github.com/the-omega-institute/trureturing/blob/abc33814599708ba8ca2a4a88f74311d708240ce/.github/actions/lean-cache-produce/action.yml#L239-L248)

Verus checks `policy::accepts_supervisor_command` against the historical role grammar `^[a-z0-9][a-z0-9-]*$` and a nonempty worker vector. The native entry passes the original Unix argument bytes, including empty arguments, to the packaged Bash backend. The host controls the checkout, working directory, PATH, environment and worker payload. CLI parsing, host resolution, archive installation, Bash process control and its observations are trusted inputs to the verified decisions. Slot-taking and report-consumer roles use their existing entries. [Historical supervisor](https://github.com/the-omega-institute/trureturing-tools/blob/46ede580147cee8cf0cf0f717e274ee7b7e017a7/tools/scripts/report/report-supervisor.sh)

Before the native entry replaces itself with Bash, it passes the two dispositions from the verified `policy::supervisor_status_override` as private arguments. TERM sent to the launcher PID reaches Bash, which owns the worker group and inherits the caller's streams and cwd. The backend keeps the historical deadline checks, clock reads, scratch, relays, process group and descendant cleanup, and exit observers. It selects the disposition from its observed timeout flag. A timeout returns 124. Otherwise Bash uses the actual wait status, including child signals and launch failures. The original exit trap receives that status even if the native executable becomes unavailable after worker startup. An outer deadline already expired at admission returns 2. CLI argument errors return 2, and missing package support or an invalid host root returns 1.

The archive uses the supervisor, resource library, maintenance helper and Python emitter from tools revision `46ede580147cee8cf0cf0f717e274ee7b7e017a7`. Packaging wires the standalone backend to native admission and final status selection and loads support code from the private archive. Disk observation and maintenance still receive the live host root. With `TRURETURING_MAINTENANCE_SCRIPT=lean-report` the original helper logs the run and propagates its run ID under either host layout.

```sh
python3 -I -B tools/compiled-judge-runtime/package.py --compiler-supervisor /absolute/tools-git \
  /absolute/build/release/trureturing-compiled-judge-runtime \
  /absolute/stage/trureturing-report-supervisor-PLATFORM.tar.gz
```

This mode packages the existing native build, four shell/Python files, the tools license and provenance. It needs the pinned Git objects and performs no managed build. The existing full runtime archive continues to carry the original historical supervisor and observation library at their original paths.

Removing the standalone binding selects `bash tools/scripts/report/report-supervisor.sh --role ROLE -- COMMAND [ARG ...]` with the same worker vector and cwd. In a clean checkout, stage the historical `tools/scripts/report/report-supervisor.sh` and `tools/scripts/lib/resource-observation-lib.sh` from a verified prior tools source or compatible compiled-judge-runtime archive. For active maintenance, stage `tools/scripts/lib/maintenance-log-lib.sh` and `tools/scripts/maintenance_log.py` from the matching tools revision as well. Put the files at those paths under `HOST` so the historical script derives the live observed root from its location. An installed aggregate can supply the historical paths. The host owns the prior pin, projection and replay.
