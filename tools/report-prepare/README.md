# Prepare explicit Lean report roots

From the host checkout, `trureturing-report-prepare --targets ROOTS` prepares the producer DLL and passes the original nonempty roots argument to the existing cache owner. Both `make lean-report-prepare LEAN_TARGETS=...` and a frozen refresh batch use this scoped stage. The host retains its separate full-build policy.

The host may supply an absolute existing file in `STRATALINT_LEAN_PRODUCER_DLL`. An empty or absent setting selects the standard .NET project and builds its Release DLL. The process inherits the selected scope reader, donor and lock settings. The cache owner holds its writer lock while discovering and compiling the scope. Successful preparation suppresses the cache child's two streams. On failure their text is replayed to stderr in stdout/stderr order, and the process preserves the child status. A terminating signal yields 128 plus the signal number.

`src/policy.rs` verifies the producer-build decision and the mapping from POSIX process results to exit codes. The process runner supplies exit observations. The filesystem supplies the resolved checkout, file type, paths and temporary streams. .NET, the host's cache guard, workspace, scope discovery and Lake supply their respective build results.
