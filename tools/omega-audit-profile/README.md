# Omega audit profile

Pass the frozen compiler plan as the single path argument and an array of batches of unit keys on standard input. Each output row supplies the additional audit weight (`load`) and `audit_stage` for the corresponding batch. An unknown unit fails the entire invocation with exit 2.

The planner counts distinct owners for each backend and ordered basis. A basis-only unit uses its module as its basis. Load is the sum of import-group sizes plus the largest group size. The stage uses the largest hosted import group and the largest intersection of hosted and strict owners at a common basis. Their peaks may come from separate replays in the same batch. The CLI consumes the planned comparisons. The worker and its receipts establish which audits finish.
