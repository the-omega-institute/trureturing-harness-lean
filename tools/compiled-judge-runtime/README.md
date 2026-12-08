# Compiled judge runtime for Lean #109

The runtime supplies the compiler cache launcher, Inspector workspaces, compiled judge and typed-capacity test for trureturing. The published #112 driver runs the three stages and provides the four-target listing. Hosts can pin both components and select the scoped runtime while keeping `Meta/tools-release.json` for other targets.

The archive also carries the original Lean modules under the Inspector and Inspector interface directories. The change planner reads their paths from `inspector-planning-files.txt`. The runtime uses `runtime-files.txt` to select files for host activation.

The current engineering project inventory is available in `engineering-project-files.txt`. Release archives also carry the preceding inventory in `historical-engineering-project-files.txt` for hosts comparing snapshots across the retirement of the PR script. Each row records the Git mode, SHA-256 of the original project file and its repository path in ordinal path order.

## Run

With the archive extracted or installed by the host's versioned mise binding, put its executable and the pinned `trureturing-compiled-judge` on PATH. The runtime resolves its payload next to the physical executable.

```sh
trureturing-compiled-judge-runtime --host-root /absolute/host --standalone
```

The standalone invocation accepts a regular aggregate lock or an absent lock. The historical invocation omits `--standalone` and requires the aggregate lock to be absent. It projects the full runtime manifest, as in release `0.1.0-alpha.12.pr.257`. Hosts can select standalone through a dedicated runtime pin so withdrawing that pin restores the historical Make route.

Use a Git worktree with the normal root Makefile, Lake manifests and Elan toolchain. Relative `TRURETURING_REG_CONFIG_DIR` values resolve from the host root. The default is `.config/mise/conf.d`. The launcher selects `trureturing-reg-workspace` through mise and `reg-workspace.toml`. It preserves existing `TRURETURING_INTERFACE_INVENTORY` and `TRURETURING_REG_MANIFEST` values and resolves missing values through `reg-interface.toml`.

The launcher passes the absolute path of `managed/StrataLint.Lean.dll` as both `STRATALINT_LEAN_PRODUCER_DLL` and `STRATALINT_NATIVE_DOTNET_CLI`. A temporary `make` adapter sets `TRURETURING_COMPILED_JUDGE_RUNTIME=1` on the driver's `make -C HOST lean LEAN_TARGETS=…` call. It then executes the real `make` with the original PATH. The host Makefile must select the scoped launcher for that nested invocation and omit its aggregate installation prerequisite. The launcher guards the build and compiled judge, and the driver runs typed capacity from its original working directory. Build and test processes see the current D5 and Reg worktree, including changed and untracked files.

## Files in the host

The Reg workspace owner runs `prepare HOST STAGE/tools` against the live host locks and the three packaged Lake manifests. The runtime compares the staged sources and resulting `.lake/package-overrides.json` files with their destinations under `HOST/tools`. Existing regular files with matching bytes and execute bits are reused. Missing files are installed as complete files under the existing exclusive `build/tools-releases/install.lock`. Missing indexed paths must be restored through Git. Different bytes or modes, linked or non-directory owned parents, and unexpected overrides fail with the affected path. Unrelated files, links and build outputs stay in place.

The typed-capacity fixture copies `tools/lean-inspector/build_inputs.py` and `tools/scripts/report/lean-report-input.sh`. Tools #155 ships different bytes at those paths. Standalone also accepts the exact #155 versions carried under `aggregate-tools/`, including their execute bits. New projections use the primary package files. With an aggregate installation stamp, standalone refuses missing judge source paths so the archive owner can restore them. Reg overrides follow the live workspace preparation rules.

A shared lock and a fresh comparison protect the activated snapshot through the driver's exit. The driver inherits that lock so a killed launcher cannot release the snapshot while the driver is still using it. Existing shared readers can acquire their own locks. Direct edits to live inputs outside this lock remain visible to the processes reading them.

Matching generated files stay for the next invocation. After an interrupted installation, rerun to fill any gaps. If a changed Reg pin produces a conflicting override, preserve or move that reported generated file out of the way, then rerun. Use the same procedure for stale runtime source files after verifying their ownership. A killed process may leave a private `.compiled-judge-runtime-*` directory under `build/tools-releases`. Once its processes have exited, the abandoned directory can be removed with other cache material. Keep the installer lock file in place.

The launcher returns the driver's exit code, using 128 plus the signal number for a signaled driver. CLI errors return 2. Activation errors return 1 with a diagnostic. An absent or unexecutable driver returns 127 or 126, respectively.

## Build a platform archive

The packager reads the trureturing-tools Git tree at `46ede580147cee8cf0cf0f717e274ee7b7e017a7`, the source of adopted tools #131. It reads Git blobs directly, then publishes the original `StrataLint.Lean.csproj` with locked NuGet dependencies and the exact .NET SDK from that tree, 10.0.103. Build with Rust 1.95.0 and Python 3.12 or newer.

Release builds record the current engineering projects from Tools commit `62c4f467972186c7d5b60180ba14fcbda95fd32d` and the historical projects from the managed producer's commit `46ede580147cee8cf0cf0f717e274ee7b7e017a7`. Omitting `--project-tools-git` reproduces the original single-inventory layout.

The host authenticates the managed assemblies, compiler symbols and build inputs separately for each platform. The catalog release obtains these exact files and their provenance from the SHA-256-pinned platform archive of `.10.pr.168`. Set `PLATFORM` to `linux-aarch64`, `linux-x86_64` or `macos-aarch64` and supply its downloaded archive when reproducing the release.

```sh
cargo +1.95.0 build --release --locked --manifest-path tools/compiled-judge-runtime/Cargo.toml --target-dir /absolute/build
python3 -I -B tools/compiled-judge-runtime/package.py --project-tools-git /absolute/project-source /absolute/tools-git \
  --published-producer /absolute/published-producer.tar.gz --platform "$PLATFORM" \
  --aggregate-tools /absolute/tools-155.tar.gz \
  /absolute/build/release/trureturing-compiled-judge-runtime \
  /absolute/stage/trureturing-compiled-judge-runtime-PLATFORM.tar.gz
```

The packager checks the Tools #155 archive's SHA-256 before copying the two files listed in `aggregate-files.txt`. Omit `--aggregate-tools` to reproduce the historical package layout for the default invocation.

The archive has a flat root with `trureturing-compiled-judge-runtime`, `runtime-files.txt`, `provenance.json`, and the 181 pinned source files under `tools/` and `LICENSE`. The 42 framework-dependent .NET publish files are under `managed/`. The Scribe planner can read the Lean, Engine and Truth compiler document checksums from `managed/StrataLint.Lean.pdb`, `managed/StrataLint.Engine.pdb` and `managed/Trureturing.Truth.pdb`. Each PDB matches the identity in its corresponding managed assembly. The locked publish also archives its Engine and Truth project files and NuGet locks under `build-inputs/tools/StrataLint.Engine/` and `build-inputs/tools/Trureturing.Truth/` for the report planner. Keep the root layout and install .NET 10 on the host. The Lean project’s own NuGet lock is available at `build-inputs/tools/StrataLint.Lean/packages.lock.json`. The rules supplied to the managed compiler as AdditionalFiles are retained under `build-inputs/tools/Architecture/`. The host supplies Bash, Git, Make, Python, its pinned Reg and Elan tools, and normal Lake compiler dependencies or caches. The original capacity fixture also requires the packaged `tools/StrataLint.Lean/Lean/LeanUtilityInputCommand.cs`.

CI builds Linux x86-64, Linux ARM64 and macOS ARM64 assets and uses the extracted executable in the activation controls. Set `COMPILED_JUDGE_TEST_AGGREGATE` to an extracted Tools #155 archive to exercise the actual overlapping source files.

```sh
COMPILED_JUDGE_TEST_PAYLOAD=/absolute/extracted/asset \
  cargo +1.95.0 test --release --locked --manifest-path tools/compiled-judge-runtime/Cargo.toml --test activation
```
