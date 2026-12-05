# Compiled declaration dependencies

`trureturing-compiled-dependencies CHECKOUT [--no-build]` reads one finite Lean dependency request from stdin and writes a `compiled-dependencies-v1` JSON result. Supply the full checkout revision, a domain with its explicit module list and completeness claim, and the requested declaration names. The host supplies the registered `make lean` target, cache reader, Lake environment, and compiled dependency reader. The check compares HEAD before and after reading and detects changed Lean and Lake inputs. Skipping the build yields a partial observation.

The report keeps module imports, compiled types and raw expression values separate. A value path may pass through private or compiler-generated declarations. Only public theorems, definitions and opaques in other domain modules enter the external-user count. Out-of-domain names terminate traversal. A complete result exits 0. Input failures and partial observations exit 2. Gaps suppress the exact count, including an exact zero.

The Rust CLI uses the Verus-checked `exact_count` in `src/admission.rs` to publish a count only for a complete requested domain, complete acquisition and an empty gap list. Git, the compiler, the cache lock, the filesystem and JSON decoding supply the observations. The proof covers count admission. Native tests cover reachability, witness selection, input rejection and diagnostic propagation.

From this directory run `cargo test --locked`. The selected upstream Verus release checks `src/main.rs` with `--crate-type=lib --no-cheating --no-external-by-default`. The release asset is the executable for the consuming platform.

After a successful guarded build, acquisition runs the available reader against the requested compiled modules. On a host with a published Lean build workspace, the command resolves its selected mise installation and gives the original cache lock the packaged `managed/StrataLint.Lean.dll`. An explicitly supplied `STRATALINT_LEAN_PRODUCER_DLL` retains precedence. A prebuilt-only query requires both the reader and the restore stamp and records unverified freshness when it can read the artifacts.

Verus checks the production request revision format, reader admission, source freshness priority, graph discovery and external-user filters, exact-count admission and process exit status. A regression proof composes reader admission with a partial-domain count. The CLI tests exercise Git, subprocess acquisition and the structured report. The compiler reader, JSON decoder, observed repository state and filesystem remain runtime inputs.

## Finite domain and reported paths

For sharpness/boundary source screening, `trureturing-compiled-dependencies` reads an explicitly finite module domain at a fixed commit. Provide this JSON on stdin:

```json
{
  "revision": "<full HEAD commit SHA>",
  "domain": {
    "modules": ["D5.S3.ConceptDynamics.DefinitionEscapeAdjudication.ParetoWeakPreorder", "D5.S3.ConceptDynamics.DefinitionEscapeAdjudication.QuotientParetoWeakOrder"],
    "complete": true
  },
  "targets": ["D5.S3.ConceptDynamics.DefinitionEscape.Adjudication.pareto_weak_reflexive_transitive"]
}
```

Run `mise exec http:trureturing-compiled-dependencies -- trureturing-compiled-dependencies . < request.json` at the host root. From another directory, pass the checkout path in place of `.`. The reader compiles the named modules and their dependencies through the host's cache guard. Pass `--no-build` after the checkout path for a partial observation using existing artifacts.

The input has exactly the three displayed fields; module and target lists must be nonempty and duplicate-free. `domain.complete` is the caller's assertion that the list is its entire intended user population. It does **not** assert that the list covers all D5, or all reverse dependencies. If that population is not known, use `false`. The returned `domain` must accompany any reading. Unknown targets, unreadable modules, missing required values, a caller-incomplete population, a different/changing HEAD or modified Lean/Lake source inputs prevent a complete result. No incomplete result supplies an exact external user count. Successful acquisition from a clean fixed revision is required for exit 0; incomplete results exit 2 with named gaps and observed partial data.

`--no-build` skips compiler/cache acquisition and reads available artifacts. It always reports `freshness_unverified` or a named acquisition failure and exits 2; it cannot certify artifact freshness or an exact zero. Missing reader/stamp files report `missing_artifacts`, failed builds report `build_failed` with their exit code, and compiler read failures retain their original `raw.*` detail, including missing `.olean.server` / `.olean.private` parts. The default build path can repair missing artifacts; a failed repair remains an acquisition failure, separate from an empty source selection.

The `compiled-dependencies-v1` output contains every declaration in each successfully read domain module, with its compiler name, user name, owner, kind, private/internal flags and two edge records. `type` contains constants in the compiled type **and constructor names for an inductive**. `value` contains constants in the raw proof/definition value, using `CompiledAxioms.declarationDependencyParts`; `none` is `status: no_value` and `forward: null`, whereas `some []` has an observed empty direct list. Theorems, definitions and opaques missing a value produce `MISSING_REQUIRED_VALUE`. Axioms, inductives, constructors and recursors can legitimately have no value. Module `imports` are separate edges, associated with declarations by their owner module.

Each edge record has `forward` (what the declaration/module references) and `reverse` (which domain declarations/modules reference it), each with `direct` and `transitive` lists. Direct means one constant occurrence edge or one import edge; transitive includes direct edges and all positive-length paths of the **same kind**, excluding the starting node. Type and value paths are never mixed. Intermediate declarations/modules must belong to the explicit domain; outgoing constants/imports outside it are terminal boundaries. `boundary_constants` names the unexpanded constants. A complete result is exact only for these restricted paths, and makes no claim about paths that leave and then reenter the domain. Include additional modules and rebuild when such paths matter.

For each requested target, `external_value_users` selects public non-internal theorem/definition/opaque declarations in other domain modules with a raw value path to it; `value_paths` supplies one shortest witness per selected user. Private declarations and Lean internal-detail implementation constants remain graph vertices, and are excluded from this user list. User counts are distinct declaration identities, never a sum of intermediates or paths. Compiler kinds and Lean's `Name.isInternalDetail` determine this filter; these flags do not authenticate author intent or source-level relevance. Inspect the named users before treating them as research sources.

**Raw expression occurrence is not a live path after reduction and dead-term removal under `CLAUDE.md` §3.2.** It establishes neither indispensability, an escape witness nor research value. Imports and type references supply no proof-use evidence. This command is a source-screening readout, not a proof-shape or admission judge; the existing §3.2/§3.3 evaluation remains responsible for those conclusions. No whole-D5 ranking or historical selection conclusion follows from a finite query.
