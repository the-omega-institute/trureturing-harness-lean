# Omega audit allocation

Run `trureturing-omega-audit-profile allocate PLAN REMAINING` with the frozen plan path and a positive time allowance of at most 7,200 seconds. Supply the ordered waves of unit-key batches as JSON on stdin. The caller supplies `chrono-ci` on PATH. The host pins both executables in `Meta/omega-audit-profile/mise.toml`.

The planner counts distinct owners by comparison backend and ordered basis. A basis-only unit uses its module as its basis. The load is the sum of group sizes plus the largest group size. The largest hosted group and the largest intersection of hosted and strict owners at one basis determine the requested stage. Mixed contributions must come from distinct bases. A large batch with at least two heavy backend and workspace groups is eligible for the tail. Its tail weight includes its keys and the separate load of each workspace.

Chrono assigns integer shares. Each nonempty assignment needs a positive share and the total must match the whole-second allowance. A positive fractional allowance suffices for an empty plan. There can be at most one deferred batch per wave.

In the final audit wave, independent batches of at least 60 strict-only units use stage two. When such a batch is present, other independent stage-two batches move to stage one except for wide hosted comparisons that also carry compilation or multiple strict groups.

A wide hosted comparison has at least 60 distinct direct consumer modules in one backend. Basis-only rows and imported owners do not add consumers. Strict groups split by backend and by whether the basis is empty. The planner uses declared comparisons. The worker records actual completion and remaining time. Missing dependency information disables the reordering. Each end of a dependency across batches in the same wave keeps its assigned stage.

An independent, nondeferred opening batch in the final wave that also compiles modules can use returned time. Count distinct planned strict-only clients separately per backend and per empty or nonempty basis. A group of at least 32 clients with an empty basis runs in stage two. Otherwise a group of at least 32 with a nonempty basis runs in stage one. Compilation can later identify Mathlib-only clients and exclude them from comparison. Staging preserves nominal seconds and key order. The worker still needs verified usage from all preceding stages.

If the final audit wave has no ordinary opening batch after these decisions, the planner can use stage zero for earlier returns. Every batch in the wave must be independent. Stage-one batches that combine compilation with a direct hosted comparison on an empty basis wait for receipts. When at least one such batch exists, the other stage-one batches start in stage zero. A comparison may also include strict work. Basis-only rows do not qualify. Stage two and the deferred batch keep their positions.

The command writes one object in scheduling order with unit keys, integer seconds, and any applicable stage or deferred flag. Invalid inputs, a failed scheduler, or an invalid reply cause exit 2 before any assignment is written.
