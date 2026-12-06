# trureturing Lean Inspector

The scoped report producer consumes Lean module artifacts from trureturing. The host supplies its Lake workspace, registered module list, source files and toolchain. The Inspector, interface and Reg package sources here come from the trureturing-tools version linked below. Their paths under `tools/` are part of the Lake package contract. [Original sources and license](https://github.com/the-omega-institute/trureturing-tools/tree/5a17078b4607192c1d45da7fd22163f6f5ab818f/tools/lean-inspector)

Build the scoped assembler using the repository Rust toolchain.

```sh
cargo build --manifest-path scoped-report/Cargo.toml --locked --release
install -d tools/lean-inspector/bin
install -m 755 scoped-report/target/release/trureturing-scoped-report tools/lean-inspector/bin/
```

The platform archive contains the tested assembler and its scoped report command. After stripping one directory, use `tools/lean-inspector` as the mise bin path. The entry accepts `trureturing-lean-report produce --repository PATH --report OUTPUT --targets MODULES`.

In the consuming workspace, `make lean-report-scoped LEAN_TARGETS='<module>'` runs Lake scope discovery and extraction. The Inspector streams each canonical module row to the Rust assembler. The independently captured request fixes its module name, source path, SHA-256 and ordered imports. The assembler requires exactly one matching row per requested module before replacing the output. It preserves declaration bytes. The Inspector validates provenance, material archives, templates and the input attestation before publication.

`scoped-report/src/policy.rs` implements the scope decision for the CLI and Verus. The proof covers ordered byte identities and nonempty completeness. Input capture, JSON encoding and parsing, Lean extraction, SHA-256 and filesystem operations supply the external facts. The native tests check partial, changed, reordered and extra rows and preservation of the existing report after rejection.

When the host passes a protected report selection, the Inspector reads the source-derived module and utility graph. It uses a gzip fact bundle only when its schema, module and input address match. A usable root covers its published dependencies. A missing or stale bundle continues to its imports. Other modules use the prebuilt Lake report provider. The assembler checks the same module identities before publishing either report format. Trusted row digests and named material contents are validated again when the report is read. The Verus scope covers the address decision and ordered membership. The file readers, JSON parser, digest computation and Lake execution supply their inputs.
