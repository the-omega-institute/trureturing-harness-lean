# trureturing Lean Inspector

The scoped report producer consumes Lean module artifacts from trureturing. The host supplies its Lake workspace, registered module list, source files and toolchain. The Inspector, interface and Reg package sources here come from the trureturing-tools version linked below. Their paths under `tools/` are part of the Lake package contract. [Original sources and license](https://github.com/the-omega-institute/trureturing-tools/tree/5a17078b4607192c1d45da7fd22163f6f5ab818f/tools/lean-inspector)

Build the scoped assembler using the repository Rust toolchain.

```sh
cargo build --manifest-path scoped-report/Cargo.toml --locked --release
install -d tools/lean-inspector/bin
install -m 755 scoped-report/target/release/trureturing-scoped-report tools/lean-inspector/bin/
```

The platform archive contains the tested assembler and its scoped report command. After stripping one directory, use `tools/lean-inspector` as the mise bin path. The entry accepts `trureturing-lean-report produce --repository PATH --report OUTPUT --targets MODULES`.

The Inspector calls `trureturing-scoped-report --verify-captured-inputs -- REPORT` for publication and verification. The adapter transports the selected fields as JSON. Rust sorts object keys, rejects duplicate keys, preserves array order and encodes the captured strings, integers, flags and nulls with the original spacing and uppercase UTF-16 escapes. The older `--verify-provenance` command still consumes exact pre-encoded bytes. The separator keeps older assemblers from treating a report as a destination.

The native reader hashes the file, checks its named checksum, compares the recorded inputs with the independently captured inputs and any expected snapshot, then checks the input attestation. Only an exit of zero with the line `accepted` authorizes further row checks. Verus covers the exact byte comparisons and the range and reconstruction of supplementary scalar pairs. File reads, JSON parsing, key sorting, string formatting and SHA-256 remain outside the proof.

During private aggregation, `--write-scoped-sidecars -- REPORT` reads the captured inputs and module origins, hashes the report and emits its named checksum, input attestation and provenance file. The input hash includes the final LF. Publication still validates the complete bundle before replacing public files.

The Inspector streams each module row, its origin and the archive lookup result to `--verify-captured-rows` or `--verify-protected-captured-rows`. Rust extracts identity and utility evidence from the supplied row, encodes it in canonical form and hashes the raw v4 report envelope. It rejects separately supplied digests or identities. The earlier `--verify-report-rows` and `--verify-protected-report-rows` commands continue to bind the exact bytes of pre-encoded rows.

Each source path selects at most one utility obligation. Its claim GID, source path, source digest and result GID must match the evidence. Protected rows also have independent root and material requirements.

Verus checks the lowercase hexadecimal format, module, digest, owner and name comparisons, and presence and byte equality of the encoded utility bindings. Deserialization, path lookup, string tuple encoding, the contract type list, set insertion and row hashing supply external inputs.

The adapter checks scope membership against the registered manifest and supplies the platform observations. `--capture-inputs -- ROOT` hashes the selected dependencies and configuration files, selects utilities and captures the registered Lean environment. `--protected-rows` reads the independent fact selection and validates the selected module names and digests.

The publication reader `--read-canonical-report -- REPORT SCHEMA` checks the exact envelope and each canonical module before streaming that module to the archive validator. Callers must consume every row and require a successful exit because the schema and final LF follow the last row. The private statement spool uses its existing JSON reader.

In the consuming workspace, `make lean-report-scoped LEAN_TARGETS='<module>'` runs Lake scope discovery and extraction. The Inspector streams each canonical module row to the Rust assembler. The independently captured request fixes its module name, source path, SHA-256 and ordered imports. The assembler requires exactly one matching row per requested module before replacing the output. It preserves declaration bytes. The Inspector validates provenance, material archives, templates and the input attestation before publication.

`scoped-report/src/policy.rs` implements the scope decision for the CLI and Verus. The proof covers ordered byte identities and nonempty completeness. Input capture, JSON encoding and parsing, Lean extraction, SHA-256 and filesystem operations supply the external facts. The native tests check partial, changed, reordered and extra rows and preservation of the existing report after rejection.

For scoped Lake preparation, the released `trureturing-lean-report targets` command passes its checked scope to the native selector. Lake compiles the explicitly requested modules and any dependency modules outside the imported set, including independent utility roots. A scope containing the typed Catalog or Registration interface also prepares TemplateEnrollment. Targets are sorted, unique and prefixed with `+` to select individual modules. Verus checks every position in the production selection mask against its request, dependency, import and runtime observations. The scope reader, JSON decoding and name-to-position map provide those observations.

For scoped emission the native command checks each module against the independent scope, its origin and the utility obligations. The Inspector checks template sources and material archives. Verification requires the complete ordered sequence.
