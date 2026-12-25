# Omega compiler contexts and official audit report collection

The Lean harness component owns these files for the main repository’s compiler planner and final official axiom report step. The workflow runs the component’s Cargo checks on Linux x86-64, Linux ARM64 and macOS ARM64. Its Linux x86-64 job runs the existing Verus root.

| File | Owner | Inputs and dependencies | Consumer and operation | Cost |
| --- | --- | --- | --- | --- |
| `tools/omega-audit-profile/src/main.rs` | Lean harness | CLI arguments, context builder and report collector | Main repository's Omega workflow dispatches `compiler-context HOST` and `collect-reports PLAN PARTS OUTPUT` | One dispatch |
| `tools/omega-audit-profile/src/compiler_context.rs` | Lean harness | Planner JSON, host files, worker registration, ordered JSON, SHA-256 and backend parents | The planner receives five compiler identities | One declaration or 26 worker files |
| `tools/omega-audit-profile/src/worker-inputs.txt` | Lean harness | Registered worker paths and SHA-256 digests | The context builder verifies the independent worker files | Embedded at build time |
| `tools/omega-audit-profile/src/compiler_context/tests.rs` | Lean harness | Registered worker map and generated local files | Profile workflow runs `--bins` to check worker identities, backend dependencies and recovery | Measured per workflow run |
| `tools/omega-audit-profile/tests/compiler_context.rs` | Lean harness | Built CLI, planner JSON and temporary host files | Profile workflow runs `--test compiler_context` to check output bytes, refusals and recovery | Measured per workflow run |
| `tools/omega-audit-profile/src/reports.rs` | Lean harness | Frozen compiler plan, worker result groups and audit files, ordered JSON, SHA-256, admission policy | Final workflow step collects and publishes the official report | Reads the supplied plan and result groups and one report per audit receipt |
| `tools/omega-audit-profile/src/python_json.rs` | Lean harness | JSON bytes and fields, Serde JSON | Collector decodes and emits compact ordered JSON and checkpoint preimages. Usage receipts and upload manifests share its ASCII encoding | Depends on input bytes and object sizes |
| `tools/omega-audit-profile/src/policy.rs` | Lean harness | Receipt fields, observed digests and membership, shared byte comparison | Collector admits identities, reports, outcomes and cache IDs. The Verus job proves the executable decisions | Depends on the observed field lengths |
| `tools/omega-audit-profile/src/charge.rs` | Lean harness | Usage inputs, Chrono CI, shared ASCII encoding | Omega accounting and worker receipt sealing publish receipts | One invocation per usage record or sealed batch |
| `tools/omega-audit-profile/src/upload.rs` | Lean harness | Audit cache records, producer identity, Chrono Cache, shared ASCII encoding | Omega worker stages protected audit cache uploads | Depends on the selected cache records |
| `tools/omega-audit-profile/tests/collect_reports.rs` | Lean harness | Generated plan, receipts and reports, built Cargo binary | Profile workflow checks native exit statuses, rejection and report bytes with `cargo +1.95.0 test --release --locked --manifest-path tools/omega-audit-profile/Cargo.toml --test collect_reports` | Measured per workflow run |
| `.github/workflows/omega-audit-profile.yml` | Lean harness | Pinned Rust and Verus tools, Rust sources and tests | Component CI runs the registered native tests and proof, and publishes the platform binary | Three builds and native test runs, one proof |
| `tools/omega-audit-profile/README.md` | Lean harness | Component CLI, collector and proof | Main workflow maintainers read the input, output and exit contract | Documentation only |
