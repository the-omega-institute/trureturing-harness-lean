# Compiled declaration dependencies

`trureturing-compiled-dependencies CHECKOUT [--no-build]` reads one finite Lean dependency request from stdin and writes a `compiled-dependencies-v1` JSON result. Supply the full checkout revision, a domain with its explicit module list and completeness claim, and the requested declaration names. The host supplies the registered `make lean` target, cache reader, Lake environment, and compiled dependency reader. The check compares HEAD before and after reading and detects changed Lean and Lake inputs. Skipping the build yields a partial observation.

The report keeps module imports, compiled types and raw expression values separate. A value path may pass through private or compiler-generated declarations. Only public theorems, definitions and opaques in other domain modules enter the external-user count. Out-of-domain names terminate traversal. A complete result exits 0. Input failures and partial observations exit 2. Gaps suppress the exact count, including an exact zero.

The Rust CLI uses the Verus-checked `exact_count` in `src/admission.rs` to publish a count only for a complete requested domain, complete acquisition and an empty gap list. Git, the compiler, the cache lock, the filesystem and JSON decoding supply the observations. The proof covers count admission. Native tests cover reachability, witness selection, input rejection and diagnostic propagation.

From this directory run `cargo test --locked`. The selected upstream Verus release checks `src/main.rs` with `--crate-type=lib --no-cheating --no-external-by-default`. The release asset is the executable for the consuming platform.

After a successful guarded build, acquisition runs the available reader against the requested compiled modules. On a host with a published Lean build workspace, the command resolves its selected mise installation and gives the original cache lock the packaged `managed/StrataLint.Lean.dll`. An explicitly supplied `STRATALINT_LEAN_PRODUCER_DLL` retains precedence. A prebuilt-only query requires both the reader and the restore stamp and records unverified freshness when it can read the artifacts.

Verus checks the production request revision format, reader admission, source freshness priority, graph discovery and external-user filters, exact-count admission and process exit status. A regression proof composes reader admission with a partial-domain count. The CLI tests exercise Git, subprocess acquisition and the structured report. The compiler reader, JSON decoder, observed repository state and filesystem remain runtime inputs.

The release also provides `trureturing-compiled-dependencies-test`. The standalone Tools Make target uses it to check the eleven protocol cases against the installed command. The two xUnit entry tests select individual `DependencyEntryTests` cases and set `STRATALINT_NATIVE_SOURCE_ROOT` to the checkout containing their native Lake fixture.
