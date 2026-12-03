# Reg workspace package overrides

`trureturing-reg-workspace` projects the host Lake locks into the three workspaces installed by the tools archive. The producer and Reg inspector receive the registered Git interface when the checkout contains `.config/mise/conf.d/reg-interface.toml`. The bundled verification workspace keeps its archive interface. All three receive the host's `omegamath` lock when present.

```sh
trureturing-reg-workspace prepare HOST_ROOT [STAGED_TOOLS_DIR]
trureturing-reg-workspace check HOST_ROOT
```

Both commands print one JSON object on success. Its keys are the selected package names, `omegamath` and `leanInspectorInterface`, and its values are their resolved lowercase Git revisions. Absent packages have no key. The commands exit 1 with a diagnostic on stderr for invalid inputs or I/O errors, and exit 2 for invalid usage.

## Host installation and cache use

- Install the pinned `trureturing-reg-workspace` executable before invoking the tools installer. In Make, express this as a dependency of the installer itself so parallel targets have the same order. In CI, install the executable before direct calls to the host installer.
- Under the existing install lock, call `prepare HOST_ROOT STAGED_TOOLS_DIR` on the freshly unpacked `tools` directory before activating it. On a verified reuse, call `prepare HOST_ROOT` against the installed `tools` directory. Both calls precede Lake's loading of the compiler workspaces. It writes the Lake overrides atomically per file and removes overrides that have become unnecessary on historical sources. The host may use the presence of `omegamath` in the result to retain its existing Omega artifact retirement. Sparse archive-only installation without a root manifest returns an empty object and leaves workspace files alone.
- The cache consumer calls `check HOST_ROOT` under its existing writer guard before Lake consumes the inspector workspaces. A missing, stale, corrupt or misplaced override fails the call. The returned `leanInspectorInterface` revision can go directly into the consumer's existing prebuilt Git checkout guard. Continue to run existing archive manifest admission and the dependency checkout checks where applicable, and route a failed check to the existing install remediation.
- Install this executable alongside alpha.4. Keep the existing `trureturing-reg-manifest` stdin call and both `trureturing-interface-inventory` calls, including `--omega-layout HOST_ROOT`, with their existing outputs. Lake still needs to materialize the Reg Git checkout before the inventory reads it, including in seed selection and sharded verification. The installer can project the locks first without Git, Lake, or the dependency checkouts.

The component pin file's presence selects Git-based Reg admission. Its package revision comes from the matching `Reg/lakefile.toml` requirement and `Reg/lake-manifest.json`. The source checkout and binary distribution have independent pins. The same binary can project historical Git revisions with the established source URL and package layout, and a checkout without the component pin takes the bundled path. Hosts may retain their legacy installer and cache paths on branches that predate this executable.

## Verification and package selection

The Rust adapter reads the host root and Reg locks and applies alpha.4's typed Reg manifest comparison. Verus checks the exact Git OID predicate, the ordered package-row comparison and the selection for all three workspaces. The proof assumes that the paths supplied by the adapter identify the installed workspaces and that Lake interprets the serialized entries as typed. The host guards the workspace and supplies the authenticated archive. Git checkout and active Lake source and output identities come from the existing checkout checks and inventory.

Run the repository's `mise run harness-check` for the registered proof and binary tests. The Reg workspace workflow stages the tested `trureturing-reg-workspace-PLATFORM` executable for Linux x86-64, Linux ARM64 and macOS ARM64. Select the artifacts from the workflow run for the release commit and pin the platform digest in the downstream installer. The component release series uses `reg-workspace-v0.1.0-alpha.N`; the alpha.4 interface archive and its source revision have their own pins.
