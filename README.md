# trureturing Lean Inspector

The scoped report producer consumes Lean module artifacts from trureturing. The host supplies its Lake workspace, registered module list, source files and toolchain. The Inspector, interface and Reg package sources here come from the trureturing-tools version linked below. Their paths under `tools/` are part of the Lake package contract. [Original sources and license](https://github.com/the-omega-institute/trureturing-tools/tree/5a17078b4607192c1d45da7fd22163f6f5ab818f/tools/lean-inspector)

Build the scoped assembler using the repository Rust toolchain.

```sh
cargo build --manifest-path scoped-report/Cargo.toml --locked --release
install -d tools/lean-inspector/bin
install -m 755 scoped-report/target/release/trureturing-scoped-report tools/lean-inspector/bin/
```

The platform archive contains the tested assembler and its scoped report command. After stripping one directory, use `tools/lean-inspector` as the mise bin path. The entry accepts `trureturing-lean-report produce --repository PATH --report OUTPUT --targets MODULES`.

The Inspector calls `trureturing-scoped-report --verify-provenance -- REPORT` for both publication and verification. The separator keeps older assemblers from treating a report as a destination. The native reader hashes the file, checks its named checksum, compares the recorded inputs with the independently captured inputs and any expected snapshot, then checks the input attestation. Only an exit of zero with the line `accepted` authorizes further row checks. Verus covers the exact byte comparisons, including the optional snapshot. The adapter supplies canonical JSON, validates duplicate keys and selects the fields. File reads, JSON encoding and SHA-256 remain outside the proof.

For each scoped row, the same native process checks the module, origin, input projection, producer hashes and canonical report digest. The adapter sends utility obligations before the identity request to `--verify-bundle` or `--verify-protected-bundle`. Each source path selects at most one obligation. Its claim GID, source path, source digest and result GID must match the evidence. The protected command keeps the independent root and material requirements. The original identity and origin commands remain available.

Verus checks the lowercase hexadecimal format, module, digest, owner and name comparisons, and presence and byte equality of the encoded utility bindings. Deserialization, path lookup, string tuple encoding, the contract type list, set insertion and row hashing supply external inputs. The standalone publication paths still use their existing readers.

In the consuming workspace, `make lean-report-scoped LEAN_TARGETS='<module>'` runs Lake scope discovery and extraction. The Inspector streams each canonical module row to the Rust assembler. The independently captured request fixes its module name, source path, SHA-256 and ordered imports. The assembler requires exactly one matching row per requested module before replacing the output. It preserves declaration bytes. The Inspector validates provenance, material archives, templates and the input attestation before publication.

`scoped-report/src/policy.rs` implements the scope decision for the CLI and Verus. The proof covers ordered byte identities and nonempty completeness. Input capture, JSON encoding and parsing, Lean extraction, SHA-256 and filesystem operations supply the external facts. The native tests check partial, changed, reordered and extra rows and preservation of the existing report after rejection.

For scoped Lake preparation, the released `trureturing-lean-report targets` command passes its checked scope to the native selector. Lake compiles the explicitly requested modules and any dependency modules outside the imported set, including independent utility roots. A scope containing the typed Catalog or Registration interface also prepares TemplateEnrollment. Targets are sorted, unique and prefixed with `+` to select individual modules. Verus checks every position in the production selection mask against its request, dependency, import and runtime observations. The scope reader, JSON decoding and name-to-position map provide those observations.

When verifying a supplied report for emission, the Inspector sends only the independent scope and the four identity fields of each row to the same native policy. It checks each accepted row’s origin, templates and utility evidence while the declarations and certificates are still in scope. Verification succeeds only after the native command accepts the complete ordered sequence.
