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

For local planning that requires an absent `tools/` between invocations, set
`TRURETURING_TEMPORARY_REPORT_WORKSPACE=1` on `build-programs MODULE ...`,
`test-programs MODULE ...`, `prepare ROOTS`, `report ROOTS` and
`verify-scoped REPORT ROOTS`. Use the same runtime for the entire sequence.
Program builds stage the three additional Inspector sources listed in
`program-inputs.txt`. Subsequent tests and reports check the cached sources
and see the same Lake outputs. Hosts with an aggregate pin keep the #445
program runner.

With an empty tools index and no existing host tools directory, the runtime
activates a real directory for the driver and parks it under
`build/tools-releases/scoped-report/tools` after all readers leave, including
on a nonzero driver exit. The next invocation reuses the three Lake caches
and validates the registered inputs again. Existing host overlays retain
their normal activation behavior and remain visible to the next planner.

If another writer adds unexpected sources, changes a registered input or
replaces the directory, the runtime refuses to hide the change. An interrupted
launcher can leave the active directory in place. Inspect the reported paths
before moving any files. Keep the installation lock in place.

The Reg workspace owner runs `prepare HOST STAGE/tools` against the live host locks and the three packaged Lake manifests. The runtime compares the staged sources and resulting `.lake/package-overrides.json` files with their destinations under `HOST/tools`. Existing regular files with matching bytes and execute bits are reused. Missing files are installed as complete files under the existing exclusive `build/tools-releases/install.lock`. Missing indexed paths must be restored through Git. Different bytes or modes, linked or non-directory owned parents, and unexpected overrides fail with the affected path. Unrelated files, links and build outputs stay in place.

A shared lock and a fresh comparison protect the activated snapshot through the driver's exit. The driver inherits that lock so a killed launcher cannot release the snapshot while the driver is still using it. Existing shared readers can acquire their own locks. Direct edits to live inputs outside this lock remain visible to the processes reading them.

Matching generated files stay for the next invocation. After an interrupted installation, rerun to fill any gaps. If a changed Reg pin produces a conflicting override, preserve or move that reported generated file out of the way, then rerun. Use the same procedure for stale runtime source files after verifying their ownership. A killed process may leave a private `.compiled-judge-runtime-*` directory under `build/tools-releases`. Once its processes have exited, the abandoned directory can be removed with other cache material. Keep the installer lock file in place.

The launcher returns the driver's exit code, using 128 plus the signal number for a signaled driver. CLI errors return 2. Activation errors return 1 with a diagnostic. An absent or unexecutable driver returns 127 or 126, respectively.

## Build a platform archive

The packager reads the trureturing-tools Git tree at `46ede580147cee8cf0cf0f717e274ee7b7e017a7`, the source of adopted tools #131. It reads Git blobs directly, then publishes the original `StrataLint.Lean.csproj` with locked NuGet dependencies and the exact .NET SDK from that tree, 10.0.103. Build with Rust 1.95.0 and Python 3.12 or newer.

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

With explicit roots, `--host-root HOST prepare "D5.First Reg.Second"` stages the registered sources under the same workspace lock and passes the original roots argument to the host-pinned `Meta/report-prepare` command. The caller selects its scope reader. A nonempty `STRATALINT_LEAN_PRODUCER_DLL` is passed through for validation by the preparer. Otherwise the workspace supplies its published Lean DLL.

Use `--host-root HOST verify-scoped /absolute/report.json "D5.First Reg.Second"` with a prepared workspace. The launcher requires a host pin at `Meta/scoped-report-verifier/mise.toml` and runs its `trureturing-lean-report verify` under the shared lock. The Inspector reads the bundle and checks the requested membership with its native verifier. A missing pin fails before activation. The registered producer inputs remain available for provenance checks.

The `report ROOTS` entry runs the public Inspector selected in the caller’s environment, through the workspace report supervisor and the host’s Lean slot when pinned. It uses the host working directory, the original root string, `LEAN_REPORT` and `STRATALINT_LEAN_REPORT_LOG_DIR`. It selects the managed producer as the explicit preparation entry does.

## Validate a FILEMAP report declaration

Run `trureturing-compiled-judge-runtime --host-root HOST validate-inputs` on a Git checkout with the aggregate lock absent. This command runs the issued Lean selection reader on the live `lean-report-inputs.json` and the inputs it selects. It checks the path and content digest of the registered release members before executing the reader. Git and filesystem observations feed the verified Rust eligibility decision. Physical host inputs, index entries and staged deletions take precedence over release members.

Add `--modules-json` to print a JSON object mapping module names to repository-relative Lean source paths, sorted by module name. The command writes the complete map only after validation succeeds. Every module source must be a regular file in the host checkout. Missing indexed sources matching the declaration fail even under optional globs. The status-only invocation is silent on success.

The reader expands each authored include and its exclusions on the host and on a temporary directory containing the eligible published files. Validation leaves the host untouched. Success returns 0 with empty output. A declaration rejection returns the reader's diagnostic and status 2. Unreadable or changed component inputs return 1. The runtime trusts the local Git executable, isolated system Python, filesystem observations and the pinned reader's declaration semantics.
