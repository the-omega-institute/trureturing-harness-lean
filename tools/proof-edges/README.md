# Deposit proof edges

Run `trureturing-proof-edges WORKTREE MODULE OUT_JSON` with Lake on `PATH` and the module already built in the selected worktree. The binary loads the compiled module and inspects its actual Lean environment. It writes the ordered JSON read by the deposit evidence table and prints `EDGES_OK` with the number of nonauxiliary constants and the number of declaration names without the private marker.

The query and its combined Lean log stay under a unique directory in `WORK` (default `$TMPDIR/deposit-evidence`). A missing worktree or cold build exits 3. A failed Lean process, malformed evidence or a report with zero rows exits 4 and names the retained log. Output replacement happens after the full report has been encoded. Proof-shape judgments remain with the deposit reviewers. [Mathematical callers](https://github.com/the-omega-institute/trureturing/issues/36447#issuecomment-7610071501)

`fixtures/polettini.txt` and `fixtures/knutson.txt` contain the author-revision compiler logs from the actual worktrees. Cargo tests replay them at the Lake command boundary and compare both output files with the recorded SHA-256 digests. [Original host runs](https://github.com/the-omega-institute/trureturing/issues/36447#issuecomment-7610071501)
