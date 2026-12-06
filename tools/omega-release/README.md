# OmegaMath release verification

Run `trureturing-omega-release` in a trureturing checkout with its pinned Lean toolchain and `chrono-distribution` on PATH. The verifier compares the root and Reg Lake locks, the OmegaMath checkout, the consumer receipt and the published receipt. It installs the SHA-256-pinned Linux ARM64 archive and checks the four public libraries. Other hosts reuse portable Lean products and rebuild the backend planner locally.

Workers can use `--install-only` to install the pinned archive and prepare the native planner. Full acceptance also retrieves the published receipt and runs the public library build checks. Both modes reject mismatched sources, toolchains and archives.

The CI fixture uses a real Git repository, tar archive and Chrono Distribution executable. It supplies deterministic Lean, Lake and curl process outputs to exercise native and cross-host calls. Verus checks the byte comparison, package and receipt identities, and hexadecimal digest predicate in the production Rust source.
