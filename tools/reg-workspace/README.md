# Reg workspace package overrides

`trureturing-reg-workspace` projects the host Lake locks into the three workspaces installed by the tools archive. The producer and Reg inspector receive the registered Git interface when the checkout contains `.config/mise/conf.d/reg-interface.toml`. The bundled verification workspace keeps its archive interface. All three receive the host's `omegamath` lock when present.

```sh
trureturing-reg-workspace prepare HOST_ROOT [STAGED_TOOLS_DIR]
trureturing-reg-workspace check HOST_ROOT
```

Both commands print one JSON object on success. Its keys are the selected package names, `omegamath` and `leanInspectorInterface`, and its values are their resolved lowercase Git revisions. Absent packages have no key. The commands exit 1 with a diagnostic on stderr for invalid inputs or I/O errors, and exit 2 for invalid usage.

## Host installation and cache use

- A workspace installation resolves the executable from the checkout’s independent `reg-workspace.toml` pin, or the explicitly supplied controller pin. Install or resolve it before the archive transaction. A missing required pin is an error. Archive-only bootstrap and transport callers explicitly request archive-only installation. Sparse callers retaining the root Lake manifest can supply the owner pin through their controller and still prepare Omega overrides. A historical checkout that predates the owner runs its original installer.
- Call `prepare HOST_ROOT STAGED_TOOLS_DIR` on the freshly unpacked `tools` directory before activating it. Pass a physical path. The command checks for symlinks in every directory component, including the final component with or without a trailing separator. A relative path is interpreted from the command's working directory. Keep the private stage, its ancestors and the host inputs stable for the duration of preparation under the install lock. On verified reuse, call `prepare HOST_ROOT` against the installed `tools` directory. After activation, call `prepare HOST_ROOT` while still holding the install lock. Successful active preparation with an Omega lock retires the obsolete host Omega imports and their companion artifacts. Staged preparation and checks leave these artifacts untouched. Active preparation is idempotent, including retries after partial retirement. The host only needs the command exit status. Sparse archive-only installation without a root manifest returns an empty object and leaves workspace files alone.
- The cache consumer calls `check HOST_ROOT` before Lake consumes the inspector workspaces. A missing, stale, corrupt or misplaced override fails the call. The returned `leanInspectorInterface` revision can go directly into the consumer's existing prebuilt Git checkout guard. Keep the existing archive manifest admission and dependency checkout checks where applicable. Release the consumer's locks before running the existing install remediation.
- Install this executable alongside alpha.4. Keep the existing `trureturing-reg-manifest` stdin call and both `trureturing-interface-inventory` calls, including `--omega-layout HOST_ROOT`, with their existing outputs. Lake still needs to materialize the Reg Git checkout before the inventory reads it, including in seed selection and sharded verification. The installer can project the locks first without Git, Lake, or the dependency checkouts.

### Coordination on a shared checkout

- The host installer already takes exclusive `flock` on `HOST_ROOT/build/tools-releases/install.lock`. Establish `build` and `build/tools-releases` as real directories under the physical checkout root before opening the lock or unpacking the stage. Keep the lock across active `prepare`, activation, and related changes to the active tree. Keep the lock file at a stable path and inode for the lifetime of the checkout.
- In `StrataLint.Lean`, take a shared `flock` on the same file before checking the installed workspace. Hold it across `RegWorkspaceCommand.Check`, cache admission and the guarded command until Lake and its children exit. Keep the existing `.lake` cache writer guard for cache coordination. Use one acquisition order when both locks are needed, with the install lock first. A busy or unavailable install lock must prevent starting the guarded command. Any entry point that reads this mutable installation outside that guard needs the same lock across its dependent reads and Lake use or a private checkout with an installation that stays fixed throughout use.
- The CLI validates or prepares files during its own invocation. The caller keeps the host locks and installed archive stable from validation through Lake use. Prepare replaces or removes each override individually. If active prepare fails partway, clear the reported error and retry with the same host locks under the exclusive install lock. The next check rejects a missing or mismatched override. Only activate a staged tree after prepare succeeds.

The component pin file's presence selects Git-based Reg admission. Its package revision comes from the matching `Reg/lakefile.toml` requirement and `Reg/lake-manifest.json`. The source checkout and binary distribution have independent pins. The same binary can project historical Git revisions with the established source URL and package layout, and a checkout without the component pin takes the bundled path. Hosts may retain their legacy installer and cache paths on branches that predate this executable.

## Verification and package selection

The Rust adapter reads JSON objects for the host root, Reg locks and package overrides. With the Lake source shipped in Lean 4.35.0, omitted, `null` and `false` path `copy` values all select in-place use. The direct host dependency must be in-place. For inherited paths, `PackageEntry.inDirectory` prefixes relative in-place directories with `../` and preserves the directory string for copied paths and absolute in-place paths. Verus checks the exact Git OID predicate, the ordered package-row comparison and the selection for all three workspaces. The proof assumes that the paths supplied by the adapter identify the installed workspaces and that Lake interprets the serialized entries as typed. The host guards the workspace and supplies the authenticated archive. Git checkout and active Lake source and output identities come from the existing checkout checks and inventory.

Run the repository's `mise run harness-check` for the registered proof and binary tests. The Reg workspace workflow stages the tested `trureturing-reg-workspace-PLATFORM` executable for Linux x86-64, Linux ARM64 and macOS ARM64. Select the artifacts from the workflow run for the release commit and pin the platform digest in the downstream installer. The component release series uses `reg-workspace-v0.1.0-alpha.N`; the alpha.4 interface archive and its source revision have their own pins.

An already materialized set of Inspector workspaces can be checked against a host-pinned,
installed Lean runtime. Use `check-materialized HOST_ROOT RUNTIME_ROOT` to compare its
six manifests and lakefiles. Use `restore-materialized HOST_ROOT RUNTIME_ROOT` to repair
a missing or modified member. The command first copies the entire previous tools tree into
`build/retained-inspectors/previous-*/tools`, then replaces each changed regular member.
Unrelated contributor files remain at their active paths. The writing operation holds the local
materialization lock and coordinates with the historical install lock when that installer is present.
Run `admit-materialized HOST_ROOT RUNTIME_ROOT` to examine a repairable layout without writing. The host supplies the runtime
installation and verifies its selected version.

Before selecting a materialized repair, run `check-materialized-pins HOST_ROOT RUNTIME_ROOT`.
It requires each runtime workspace to inherit the ordinary root Git pin multiset and use the
shared Lake package directory. The separately configured Omega dependency is supplied by
the registered workspace overrides.
