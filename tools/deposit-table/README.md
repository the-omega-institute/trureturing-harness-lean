# Evidence for a research deposit

`trureturing-deposit-table WORKTREE MODULE` takes the original research worktree and dotted Lean module. Put the independently released `trureturing-proof-edges` on `PATH`. The table sends kernel diagnostics to stderr and writes the deposit Markdown to stdout. The source facts caller pipes a Lean file into `trureturing-deposit-table authored-names` to use the same source-name parser.

The compiler supplies the proof, kind, numeric and axiom facts. The caller supplies the checked worktree, its `origin/dev` reference and the frozen record. The table checks that the record occurs in the committed delta. It leaves proof-shape and escape-witness judgments blank for the authors and reviewers. If kernel extraction fails, the historical unavailable-evidence message is printed. The `WORK` directory holds temporary kernel material.

The Knutson and Polettini fixtures retain the two real source, frozen state, kernel JSON and rendered table inputs used by the comparisons. The shared parser cases cover the original attribute-prefix defect. The native command and Verus use the same evidence-row and theorem-witness decision. [Original mathematical deposits](https://github.com/the-omega-institute/trureturing/issues/36447#issuecomment-7610071501) · [Parser repair](https://github.com/the-omega-institute/trureturing/pull/6402)
