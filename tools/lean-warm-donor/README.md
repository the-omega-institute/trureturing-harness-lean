# Lean warm donor

Operators use `make warm-donor FULL_BUILD=1` in the main `dev` checkout of
the host repository. The host's `warm-donor: require-full-build` recipe runs
the separately installed binary with Git and Make on PATH and passes the
checkout root explicitly.

```make
warm-donor: require-full-build
	@mise exec http:trureturing-lean-warm-donor -- trureturing-lean-warm-donor --repository "$(CURDIR)"
```

Pin the release version and each platform's SHA-256 in the host's mise
configuration. Install the pin before running the recipe. The release
workflow packages Linux x86-64, Linux ARM64, and macOS ARM64 executables
with `SHA256SUMS`. The independent tag is `lean-warm-donor-v0.1.0`. It
follows the producer's release branch check for stable and preview tags.

The CLI requires the exact environment value `FULL_BUILD=1` and a
`--repository` argument that identifies the Git checkout root. An invalid
repository argument exits 2. The CLI checks
the branch, main-checkout identity, and Git's normal porcelain status in
that order. A branch, checkout, or cleanliness skip exits 0. A failed
status check, `git pull --ff-only origin dev`, or `make lean` returns
the child's exit status. A signal that terminates only the child maps to
128 plus the signal number. During pull or make, the CLI waits for an
interrupted child and follows its exit status. When both receive SIGINT
and the child dies from the signal, the CLI also terminates by SIGINT.
The `LEAN_DONOR_WARM` line contains the original `status`, `phase`, and
`reason` fields. If the build succeeds and the final receipt write fails,
the CLI exits 1. Earlier failures keep their exit codes. A pipe with no
reader terminates the CLI when SIGPIPE has the default disposition.
When SIGPIPE is ignored, the CLI reports the write error and finishes
the maintenance log with the applicable exit code.

The donor sets `STRATALINT_WARM_DONOR=1` and calls
`make -C ROOT lean FULL_BUILD=1 LEAN_TARGETS=`. The host's guarded
`make lean` owns Lake, its build lock, cache publication, and the
dependency and reader paths. Those dependencies continue to be resolved
by that Make entry. No Chrono worktree lifecycle command is needed.

The donor writes one JSON line for the start and one for the completed result
to `warm-donor.jsonl` in the common Git directory's `maintenance-logs`
subdirectory. Set `TRURETURING_MAINTENANCE_LOG_DIR` to select another
directory. Concurrent donors append under an exclusive file lock. Git and
Make inherit the donor's run ID and native streams. The donor also passes
its run ID to children when it cannot write the log.

To roll back this component, restore the previous donor pin and the host
recipe's aggregate installation prerequisite, which supplies the observer
used by that version.
