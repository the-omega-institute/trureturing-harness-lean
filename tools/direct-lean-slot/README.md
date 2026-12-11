# Direct Lean command admission

The mirror-check operator runs `trureturing-lean-direct lake env lean Probe.lean` from the host checkout. Linked worktrees acquire the same persistent `stratalint-lean-direct-N.lock` files under the Git common directory as the original operator.

`LEAN_EXCLUSIVE_SLOTS` defaults to four. Use the same positive capacity across worktrees sharing a Git common directory. The launcher checks every slot and reports contention once. On systems with both vnode counters, the free count must reach `LEAN_EXCLUSIVE_MIN_FREE_VNODES` (default 40000) before and after acquisition. `LEAN_EXCLUSIVE_SYSCTL` selects the counter reader.

Git supplies the common directory. The operating system supplies flock identity, vnode counts, signal delivery and child-exit notifications. Bash supplies command lookup and exec semantics. The direct child shares a locked file description with its supervisor. On direct child exit the supervisor explicitly unlocks the description, including copies held by background descendants. Forcible loss of the supervisor leaves the surviving processes responsible for their inherited descriptors.

The native and Verus builds compile the same vnode predicate and slot-iteration bound. The PR workflow compares statuses, streams, contention and descriptor inheritance on three platforms. Real Git and Lean runs belong to the consumer checkout. [Research caller](https://github.com/the-omega-institute/trureturing/pull/19348) · [Original contract](https://github.com/the-omega-institute/trureturing/pull/18938) · [SDK observation](https://github.com/the-omega-institute/trureturing/issues/29443)
