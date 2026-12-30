# Typed capacity for the compiled Lean judge

Run the [matching runtime](../compiled-judge-runtime/README.md#run) to build and check the four targets. It calls this driver only after the compiled judge succeeds and keeps the checkout locked through the driver's exit. The runtime supplies the open checkout descriptor in `TRURETURING_JUDGE_CHECKOUT_FD`. Before it starts a child, the driver checks the directory device and inode, verifies that another reader is excluded, and confirms ownership on a duplicate of the inherited descriptor. Missing, unlocked and mismatched descriptors exit 1. These checks assume a cooperating launcher and filesystem flock semantics.

```sh
trureturing-compiled-judge --typed-capacity-root ROOT
trureturing-compiled-judge --help
trureturing-compiled-judge --version
```

A relative root resolves from the caller's directory. Invalid arguments, including the previous `--host-root` interface, exit 2 before any child starts. Pin a compatible runtime and driver together. The [hosted cache planner](https://github.com/the-omega-institute/trureturing-harness-lean/issues/1195) reads its own packaged target list.

The matching launcher supplies a fresh path under its private stage in `TRURETURING_JUDGE_SCRATCH`. It owns cleanup, the compute allowance and the process group. Both components must be updated together.

The compiled and capacity checks use the pinned Inspector's existing stream protocol. Under the private python3 alias the driver accepts only the exact material writer command and passes its frames to the Report companion's Rust writer. Other commands fail with status 2.

The driver queries Lake separately for the Reg search path and toolchain root, restricts the Inspector search path to the private writer directory, copies Inspector and the five NativeCapacity sources, and calls the compiled inputDiscovery on four Reg objects. Each projection must have typed inputs. The driver links the same Rust scheduler and publication code as the Report companion. Its private producer fingerprint covers the copied Lean files. Report commands still require their registered producer manifest and loader.

Left, Right and ConflictRight must pass separately. For each distinct and shared-owner pair, capacity 1 must publish the same raw report and materials bytes as capacity 100. The checks cover nested archive reads, source hashes, nonempty declarations and materials, and the generated index passed between processes. Each of these four fixtures has one validated occurrence. Its full key must match both the inventory and registration list, with the expected owner and source path. Both collision cases require the specific Inspector diagnostic and unchanged ZIPs. The split failure must also leave the index unchanged. A final split retries the distinct pair in the same directory.

Each Lake query and discovery has a 120-second deadline. A missing command exits 127, another launch error exits 126, and a signaled child returns 128 plus the signal number. Invalid evidence or an unexpected Inspector result exits 1. The launcher also enforces the outer allowance. Verus checks the case plan, request selection, acceptance predicates and status decisions. The file contents, clocks, process results and Lean semantics are external observations.

## Prerelease

On Linux x86-64, Linux ARM64 and macOS ARM64, Cargo exercises the built driver with Rust doubles for Lake, discovery and Inspector. Linux x86-64 and macOS ARM64 also run Verus. Real compiled results, fixed delivery and host adoption remain separate checks under [#1193](https://github.com/the-omega-institute/trureturing-harness-lean/issues/1193) and [#109](https://github.com/the-omega-institute/trureturing-harness-lean/issues/109).
