# Lean compiler module restore

For a single requested module in a promoted compiler publication, the adapter checks the current Lean toolchain, dependency partitions, compiler flags, transitive compiler input, named target, shard membership, archive length and SHA-256 before installing its compiler products. The host supplies Lake module inputs. For ordinary root-package modules the standalone adapter checks the physical shard membership, assembly provenance, trace and sidecars. Chrono Cache authenticates and unpacks the archive, then installs the requested file group with conflict protection. The host handles backend variants and native plugin outputs.

Build with the toolchain selected in this directory. The Rust binaries and Verus share the production policies in `src/policy.rs`, `src/route_policy.rs`, `src/publication_policy.rs` and `src/report_policy.rs`. The compiler input is a digest computed by the host from its module graph, sources, package configuration and dependency pins. Chrono Cache v0.1.11-alpha.9 reads the staged files under the declared cache policy. Its release source is `88abba31b8b195b6a8a2231f83f5408dedf1e7f0`. The workflow pins the Linux x86-64, Linux arm64 and macOS arm64 assets by SHA-256.

```sh
cd compiler-cache
cargo build --release --locked
python3 restore.py --repository "$TRURETURING" --version "$PUBLISHED_TAG" \
  --module "$LEAN_MODULE" --destination "$PRIVATE_BUILD" \
  --chrono-cache "$CHRONO_CACHE" --admission "$PWD/target/release/trureturing-compiler-cache"
```

Install the host's pinned tools with `make install-tools` first. Supply absolute paths to both executables. Use a destination exclusively owned by the caller. The host retains its writer lock when invoking this adapter within an existing restore. A successful standalone restore prints the module and exits 0. Rejected metadata, unavailable assets, local conflicts and child process errors exit 2.

The production Rust function `allow_restore` justifies granting permission only when both module identities, serialized environments and transitive keys match, the requested member occurs exactly once in the shard, the positive byte counts match and the 64-byte digest readings agree. The Rust entry reads typed publication records, checks their shared identity and validates the planner's consumer and staged archive path. Trusted inputs include the host's release promotion and immutable asset transport, Lean/Lake facts, the host's transitive key and installation routines, Serde, SHA-256, Chrono file observations, the private staging filesystem and the compiled executables.

`sh compiler-cache/check.sh` from the repository root exercises the pinned programs using `CHRONO_CACHE` and `VERUS`. Linux arm64 exercises the native adapter and planner. The pinned Verus binary runs on Linux x86-64 and macOS arm64. The CLI fixtures cover mismatched toolchains, keys and publications, absent and repeated members, equal-length archive corruption, empty files and missing files. The host can revert its component pin independently and run the existing compiler restore.

The platform archive exposes `trureturing-lean-cache-fetch` through its `bin` directory. Run it in the consuming checkout with the normal cache release fetch arguments. The paired release reader passes the staged archive to the installed adapter. The independent `chrono-cache` executable on PATH identifies the planner. Setting `LEAN_COMPILER_CACHE=bundle` uses the release reader alone.

For an addressed verified compiler publication at a clean producing checkout, the fetch command can restore an ordinary root-package module and its paired report without installing the tools bundle. Use the installed Inspector entry point `trureturing-lean-report`, `chrono-cache` v0.1.11-alpha.9, `gh` and the checkout's Lean toolchain on PATH. The launcher applies its verified route before opening the release. Native publication and report readers check the Git ref, source, archive owner, module membership and paired compiler identity. The native reader derives the compiler key from the current source, resolved package topology, compiler environment and Lake settings. The independent Inspector validates the report and provenance and Lake reads its trace and binary hash. The cache writer guard covers publication reads and the final group installation.

The addressed route accepts a single root-package target with no imports, backend overlays, native plugins or additional report inputs. The selected compiler and report shards must belong to their respective addressed releases. Other cache requests use the paired compatibility reader. `LEAN_COMPILER_CACHE=bundle` selects that reader directly.
