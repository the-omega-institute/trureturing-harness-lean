# Compiled Lean judge

```sh
trureturing-compiled-judge --host-root ROOT
trureturing-compiled-judge --print-lean-targets
trureturing-compiled-judge --host-root ROOT --print-lean-targets
trureturing-compiled-judge --help
trureturing-compiled-judge --version
```

Supply the host checkout, which contains the host `Makefile` and installed `tools/`, as `ROOT`. A relative root is resolved from the caller's working directory. Print mode accepts either order of its two options and writes four Lake targets, one per line, in the build order. `--print-lean-targets` works with an optional root argument and does no filesystem or subprocess work. Help and version are standalone options. Invalid arguments exit 2.

| Stage | Working directory | Command |
| --- | --- | --- |
| Build | Caller's directory | `make -C ROOT lean 'LEAN_TARGETS=regInspector/LeanInformationAuditRegTests regInspector/compiledJudgeTests leanInspector/reportInspector leanInspector/inputDiscovery'` |
| Judge | `ROOT` | `bash tools/scripts/worktree/lean-cache-run.sh lake -d tools/lean-inspector-reg env .lake/build/lean-inspector/reg/bin/compiledJudgeTests` |
| Typed capacity | `ROOT/tools/lean-inspector/tests` | `python3 -B -m unittest test_typed_capacity -v` |

When `STRATALINT_CI_COMPUTE_BUDGET` is nonempty and `STRATALINT_CI_COMPUTE_ACTIVE` differs from `1`, the driver runs the capacity suite through `python3 ROOT/tools/scripts/workflow/ci_compute.py run --`. The absolute wrapper path allows the suite to run from its own directory. An exhausted allowance exits 124. An empty or unset budget, or an already active allowance, runs the unittest directly.

The driver inherits stdin, stdout, stderr, `PATH`, and other environment variables, including host Make, Lean, cache and compute settings. The last two stages receive `PWD` and `OLDPWD` for the directory changes. Each stage waits for its child and returns the first failure unchanged. A child killed by a signal maps to `128 + signal`. Host directory errors exit 1. A missing child executable exits 127 and other launch errors exit 126. Verus checks the production `advance` function. A nonzero status terminates with that status, and zero advances only to the next stage or, after typed capacity, to completion.

The host `lean` target still calls `lean-cache-run.sh`. The guard uses the installed Git adapter, .NET Lean cache reader or its configured DLL, and Lake with the existing Reg and Inspector workspaces. The typed-capacity unittest still comes from the host's Inspector test tree and uses its Python helpers, fixture sources, compiled `reportInspector` and `inputDiscovery`, and native Lake and .NET dependencies. The compute wrapper still uses the host's Python script and its `timeout` dependency from the host’s workflow directory. The host adoption work owns comparisons against the old driver, a one-pin rollback, and testing the nested inputs without the aggregate install. [Host retirement issue](https://github.com/the-omega-institute/trureturing/issues/36448)

## Prerelease

The pull request workflow tests and uploads one binary for each of Linux x86-64, Linux ARM64, and macOS ARM64. Linux x86-64 and macOS ARM64 also run Verify the production stage transition. The component preview contains the checked binaries from that pull request run.
