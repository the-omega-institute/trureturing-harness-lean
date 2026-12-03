# Lean report slot admission

The scoped Lean report caller can wrap its existing supervisor invocation.

```sh
exec trureturing-lean-slot run "$ROOT/tools/scripts/report/report-supervisor.sh" \
  --role lean-producer --lean-slot -- \
  python3 -B "$ROOT/tools/lean-inspector/scoped.py" "${ARGS[@]}"
```

Pass the original supervisor arguments, including its `--lean-slot` switch. The
binary takes admission for this argument order and passes all arguments through
except that switch. The shell still runs the command with its normal working
directory, inherited streams, per-run scratch, resource observations, build
budget, worker cleanup, and exit status. The original shell invocation is the
rollback and shares the same slot pool.

## Slot protocol

The pool is `STRATALINT_SUPERVISOR_ROOT/slots`, or the same per-UID location
under `/private/tmp` or `/tmp` as the shell. The default capacity is five. Each
candidate uses the shell's `slot-N.lock.reclaim-guard` and `slot-N.lock` names,
and the same newline-terminated `PID|ps lstart` identity with the C locale.

On a vacancy the binary publishes a fully initialized directory with the
operating system's exclusive rename while it holds the matching guard. It can
advance past a slot whose legacy owner record and process observation agree.
It confirms the published guard and slot using their device, inode, and exact
owner record. On exit it moves its own confirmed slot back into private staging
before removing it. The holder has its own process group and remains live while
the shell performs shutdown, even if the launcher is killed. HUP, INT, and TERM
are relayed once to the owned direct child and completion comes from the kernel.

If the pool is full, a guard is occupied, ownership is uncertain, or exclusive
publication is unavailable before a slot is acquired, the original shell runs
with the original arguments, including `--lean-slot`. That path owns the
wait budget and holder diagnostics, dead or reused PID recovery, PID-only
records, initialization grace, and stale guard recovery. Noncanonical or invalid
arguments, exceptional numeric inputs, custom clocks, and an explicit preflight
deadline also go to the shell to preserve its parsing, clock reads, and diagnostic
order. No native retry loop consumes the shell's clock or wait budget.

The Verus checks cover the admission decision and matching a staged directory's
identity and record to observations. The filesystem, process observations, and
legacy state transitions are operating system and shell boundaries. The
compatibility guarantee assumes cooperating clients, a filesystem supporting
the legacy protocol, and successful holder identity observations. Legacy recovery
still has its original limits if process observation fails or concurrent shell
reclaimers act on a stale guard observation. Forcibly killing the holder or
supervisor itself can bypass its shutdown work. A crash may leave a legacy
stale record and private staging.

## Verification and release

The harness registers `lean-slot-policy` with the real Verus compiler and the
Rust admission tests. The component workflow verifies the policy on Linux x86-64
and builds and tests native artifacts on Linux x86-64, Linux ARM64, and macOS
ARM64. Tags use `lean-slot-v<version>` and publish those executables and
`SHA256SUMS`. Tags without a prerelease suffix must point into `dev` history.
