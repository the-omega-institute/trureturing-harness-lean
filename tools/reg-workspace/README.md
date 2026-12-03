# Reg workspace package overrides

`trureturing-reg-workspace` projects the host Lake locks into the three workspaces installed by the tools archive. The producer and Reg inspector receive the registered Git interface when the checkout contains `.config/mise/conf.d/reg-interface.toml`. The bundled verification workspace keeps its archive interface. All three receive the host's `omegamath` lock when present.

```sh
trureturing-reg-workspace prepare HOST_ROOT [STAGED_TOOLS_DIR]
trureturing-reg-workspace check HOST_ROOT
```

Both commands print one JSON object on success. Its keys are the selected package names, `omegamath` and `leanInspectorInterface`, and its values are their resolved lowercase Git revisions. Absent packages have no key. The commands exit 1 with a diagnostic on stderr for invalid inputs or I/O errors, and exit 2 for invalid usage.

## Host installation and cache use

- Install the pinned `trureturing-reg-workspace` executable before invoking the tools installer. In Make, express this as a dependency of the installer itself so parallel targets have the same order. In CI, install the executable before direct calls to the host installer.
- Call `prepare HOST_ROOT STAGED_TOOLS_DIR` on the freshly unpacked `tools` directory before activating it. Pass a physical path with directory components free of symlinks. An absolute path from a physical checkout root works on macOS as well. A relative path is interpreted from the command's working directory. Keep the private stage, its ancestors and the host inputs stable for the duration of preparation. On verified reuse, call `prepare HOST_ROOT` against the installed `tools` directory. The host may use the presence of `omegamath` in the result for its existing Omega artifact retirement. Sparse archive-only installation without a root manifest returns an empty object and leaves workspace files alone.
- The cache consumer calls `check HOST_ROOT` before Lake consumes the inspector workspaces. A missing, stale, corrupt or misplaced override fails the call. The returned `leanInspectorInterface` revision can go directly into the consumer's existing prebuilt Git checkout guard. Keep the existing archive manifest admission and dependency checkout checks where applicable. Release the consumer's locks before running the existing install remediation.
- Install this executable alongside alpha.4. Keep the existing `trureturing-reg-manifest` stdin call and both `trureturing-interface-inventory` calls, including `--omega-layout HOST_ROOT`, with their existing outputs. Lake still needs to materialize the Reg Git checkout before the inventory reads it, including in seed selection and sharded verification. The installer can project the locks first without Git, Lake, or the dependency checkouts.

### Coordination on a shared checkout

- The host installer already takes exclusive `flock` on `HOST_ROOT/build/tools-releases/install.lock`. Establish `build` and `build/tools-releases` as real directories under the physical checkout root before opening the lock or unpacking the stage. Keep the lock across active `prepare`, activation, and related changes to the active tree. Keep the lock file at a stable path and inode for the lifetime of the checkout.
- In `StrataLint.Lean`, take a shared `flock` on the same file before checking the installed workspace. Hold it across `RegWorkspaceCommand.Check`, cache admission and the guarded command until Lake and its children exit. Keep the existing `.lake` cache writer guard for cache coordination. Use one acquisition order when both locks are needed, with the install lock first. A busy or unavailable install lock must prevent starting the guarded command. Any entry point that reads this mutable installation outside that guard needs the same lock across its dependent reads and Lake use or a private checkout with an installation that stays fixed throughout use.
- The CLI validates or prepares files during its own invocation. The caller keeps the host locks and installed archive stable from validation through Lake use. Prepare replaces or removes each override individually. If active prepare fails partway, clear the reported error and retry with the same host locks under the exclusive install lock. The next check rejects a missing or mismatched override. Only activate a staged tree after prepare succeeds.

The component pin file's presence selects Git-based Reg admission. Its package revision comes from the matching `Reg/lakefile.toml` requirement and `Reg/lake-manifest.json`. The source checkout and binary distribution have independent pins. The same binary can project historical Git revisions with the established source URL and package layout, and a checkout without the component pin takes the bundled path. Hosts may retain their legacy installer and cache paths on branches that predate this executable.

## Verification and package selection

The Rust adapter reads JSON objects for the host root, Reg locks and package overrides. Its typed manifest comparison treats omitted and `false` path `copy` values as in-place, requires the direct host dependency to be in-place and preserves the copy mode of inherited paths. Verus checks the exact Git OID predicate, the ordered package-row comparison and the selection for all three workspaces. The proof assumes that the paths supplied by the adapter identify the installed workspaces and that Lake interprets the serialized entries as typed. The host guards the workspace and supplies the authenticated archive. Git checkout and active Lake source and output identities come from the existing checkout checks and inventory.

Run the repository's `mise run harness-check` for the registered proof and binary tests. The Reg workspace workflow stages the tested `trureturing-reg-workspace-PLATFORM` executable for Linux x86-64, Linux ARM64 and macOS ARM64. Select the artifacts from the workflow run for the release commit and pin the platform digest in the downstream installer. The component release series uses `reg-workspace-v0.1.0-alpha.N`; the alpha.4 interface archive and its source revision have their own pins.
