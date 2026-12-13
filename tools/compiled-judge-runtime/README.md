# Compiled judge runtime for Lean #109

The runtime supplies the compiler cache launcher, Inspector workspaces, compiled judge and typed-capacity test for trureturing. The existing PR #112 driver still runs the three stages and provides the four-target listing. The host pins both components and selects the runtime only when the aggregate `Meta/tools-release.json` entry is absent.

## Build the high-memory roots

Run `trureturing-compiled-judge-runtime --host-root /absolute/lane oom-guard`
before building a lane that contains the two high-memory modules described in
[host issue 6360](https://github.com/the-omega-institute/trureturing/issues/6360).
The command runs `make lean` with one explicit `LEAN_TARGETS` path at a time,
first ExponentialImplicitParityPeriodThree and then VersionBOddCountUnderdetermines.
It skips absent roots and waits for each build to finish before continuing.
An invalid lane exits 2. A failed build stops the sequence and exits 1.
The lane's Makefile determines which compiler and cache to use.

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
