# Compiled Lean judge

```sh
trureturing-compiled-judge --host-root ROOT
trureturing-compiled-judge --help
trureturing-compiled-judge --version
```

Pass the host checkout containing the Makefile and installed `tools/` as `ROOT`. A relative root resolves from the caller's working directory. Help and version are standalone options. Invalid arguments exit 2 before any child starts. The [hosted cache planner](https://github.com/the-omega-institute/trureturing-harness-lean/issues/1195) reads its own packaged target list.

| Stage | Working directory | Command |
| --- | --- | --- |
| Build | Caller's directory | `make -C ROOT lean 'LEAN_TARGETS=regInspector/LeanInformationAuditRegTests regInspector/compiledJudgeTests leanInspector/reportInspector leanInspector/inputDiscovery'` |
| Judge | `ROOT` | `bash tools/scripts/worktree/lean-cache-run.sh lake -d tools/lean-inspector-reg env .lake/build/lean-inspector/reg/bin/compiledJudgeTests` |
| Typed capacity | `ROOT/tools/lean-inspector/tests` | `python3 -B -m unittest test_typed_capacity -v` |

When `STRATALINT_CI_COMPUTE_BUDGET` is nonempty and `STRATALINT_CI_COMPUTE_ACTIVE` differs from `1`, the driver runs the capacity suite through `python3 ROOT/tools/scripts/workflow/ci_compute.py run --`. The absolute wrapper path allows the suite to run from its own directory. An exhausted allowance exits 124. An empty or unset budget, or an already active allowance, runs the unittest directly.

The driver inherits stdin, stdout, stderr, `PATH`, and other environment variables, including host Make, Lean, cache and compute settings. The last two stages receive `PWD` and `OLDPWD` for the directory changes. Each stage waits for its child and returns the first failure unchanged. A child killed by a signal maps to `128 + signal`. Host directory errors exit 1. A missing child executable exits 127 and other launch errors exit 126. Verus checks the actual argument bytes, allowance selection, exit mapping and stage transitions. The driver reads the environment, resolves paths, starts children and observes their status outside the proof.

The host selects its Lake build. The [compiled check](https://github.com/the-omega-institute/trureturing-harness-lean/issues/1192) still requires the cache reader. The [capacity suite](https://github.com/the-omega-institute/trureturing-harness-lean/issues/1193) uses the host's Python helpers, managed inputs and compiled `inputDiscovery` and `reportInspector`. The compute wrapper requires the host's timeout command.

## Prerelease

On Linux x86-64, Linux ARM64 and macOS ARM64, Cargo runs the built driver with Rust doubles for Make, Bash and Python. The checks cover arguments, working directories, inherited streams, budget selection, signals, early failures and recovery. The workflow uploads the driver for each platform. Linux x86-64 and macOS ARM64 also run Verus.
