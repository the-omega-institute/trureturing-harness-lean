# Typed capacity for the compiled Lean judge

Run the [matching runtime](../compiled-judge-runtime/README.md#run) to build and check the four targets. It calls this driver only after the compiled judge succeeds and keeps the checkout locked through the driver's exit. The runtime supplies the open checkout descriptor in `TRURETURING_JUDGE_CHECKOUT_FD`. Before it starts a child, the driver checks the directory device and inode, verifies that another reader is excluded, and confirms ownership on a duplicate of the inherited descriptor. Missing, unlocked and mismatched descriptors exit 1. These checks assume a cooperating launcher and filesystem flock semantics.

```sh
trureturing-compiled-judge --typed-capacity-root ROOT
trureturing-compiled-judge --help
trureturing-compiled-judge --version
```

A relative root resolves from the caller's directory. Invalid arguments, including the previous `--host-root` interface, exit 2 before any child starts. Pin a compatible runtime and driver together. The [hosted cache planner](https://github.com/the-omega-institute/trureturing-harness-lean/issues/1195) reads its own packaged target list.

The driver runs `python3 -B -m unittest test_typed_capacity -v` under `ROOT/tools/lean-inspector/tests` with inherited standard streams. It sets `PWD` to that directory and `OLDPWD` to the resolved host root. When `STRATALINT_CI_COMPUTE_BUDGET` is nonempty and `STRATALINT_CI_COMPUTE_ACTIVE` differs from `1`, it first prefixes the command with `python3 ROOT/tools/scripts/workflow/ci_compute.py run --`. This wrapper requires the host's timeout command. Exhaustion exits 124.

Host directory errors exit 1. A missing executable exits 127 and other launch errors exit 126. The driver propagates the child's exit code and maps signals to `128 + signal`. Verus checks the production argument bytes, checkout admission, allowance selection and exit mapping. File resolution, environment, child execution and reported status are external inputs.

The [capacity fixture](https://github.com/the-omega-institute/trureturing-harness-lean/issues/1193) still uses Python, managed inputs, copied scripts and the compiled `inputDiscovery` and `reportInspector`. It can start a new session. Killing the runtime's process group alone cannot establish that all its descendants have exited.

## Prerelease

On Linux x86-64, Linux ARM64 and macOS ARM64, Cargo exercises the built driver with a Rust double for Python. The checks cover arguments, working directory, inherited streams, budget selection, signals, failures and recovery. The workflow uploads the driver for each platform. Linux x86-64 and macOS ARM64 also run Verus.
