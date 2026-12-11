# Lean source generality preflight

Run `trureturing-generality REPOSITORY LEAN_FILE` before submitting a general D5 module. Pass its source path relative to the repository root. The command reads the working tree, including uncommitted sources.

For a G root it follows local D5 imports breadth first. Each import of an I or E module contributes one finding. A source file is expanded once, so shared dependencies and cycles terminate. The first five findings are printed, followed by `SL010_VIOLATION count=N`. A clean G module returns `SL010_OK`. Other roots return `SL010_OK (not a G artifact)`. The author reads the sentinel on stdout. Each of these outcomes exits successfully. Missing arguments and an inaccessible repository exit with status 1.

The author preflight uses the header and import spelling accepted by the original script. The admission rule separately uses headers and imports from its scoped Lean report. [Original author workflow](https://github.com/the-omega-institute/trureturing/pull/5235) · [Clean-module correction](https://github.com/the-omega-institute/trureturing/pull/7399)
