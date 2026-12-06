#!/usr/bin/env bash
# Assemble the real Lake workspace and managed fixture inputs used by the registered checks.
set -euo pipefail
mode=${1:?expected local or github}
case "$mode" in
    local|github) ;;
    *) echo "expected local or github" >&2; exit 2 ;;
esac
root=$(git rev-parse --show-toplevel)
candidate=$(git rev-parse HEAD)
host_revision=faf861bcd817f4a6fbfc03fd11c5b072f019a395
fixture_revision=99d9a3d7de8d8e2f2be3e0372169928d781fcb7e
scratch=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/inspector-check.XXXXXXXX")
if [[ $mode == local ]]; then
    trap 'rm -rf "$scratch"' EXIT
fi
host="$scratch/host"
export PATH="$root/.chrono-harness/bin:$PATH"
cd "$root"

if ! command -v elan >/dev/null || ! elan which lean >/dev/null 2>&1; then
    tool="$root/tools/lean-toolchain"
    export MISE_CEILING_PATHS="$root/tools"
    mise -C "$tool" trust
    mise -C "$tool" install http:elan-init
    CARGO_TARGET_DIR="$scratch/lean-toolchain" mise -C "$tool" exec http:elan-init -- \
        cargo run --quiet --locked --release --manifest-path "$tool/Cargo.toml" -- \
        "$root/lean-toolchain" --github-path "$scratch/lean-bin"
    export PATH="$(cat "$scratch/lean-bin"):$PATH"
    unset MISE_CEILING_PATHS
fi
if ! python3 -I -c 'import tomllib' >/dev/null 2>&1; then
    mise install python@3.12.10
    export PATH="$(mise where python@3.12.10)/bin:$PATH"
fi
if ! dotnet --list-runtimes 2>/dev/null | grep -q '^Microsoft.NETCore.App 10\.'; then
    mise install dotnet@10.0.103
    export DOTNET_ROOT="$(mise where dotnet@10.0.103)"
    export PATH="$DOTNET_ROOT:$PATH"
fi

git init --quiet "$host"
git -C "$host" remote add origin https://github.com/the-omega-institute/trureturing.git
git -C "$host" config remote.origin.promisor true
git -C "$host" config remote.origin.partialclonefilter blob:none
git -C "$host" sparse-checkout set --no-cone '/D5/' '/Reg/' '/lakefile.toml' '/lake-manifest.json' '/lean-toolchain' '/.config/mise/conf.d/compiled-judge-runtime.toml'
git -C "$host" fetch --quiet --filter=blob:none --depth=1 origin "$host_revision" "$fixture_revision"
git -C "$host" checkout --quiet --detach "$host_revision"
git -C "$host" archive "$fixture_revision" -- Makefile Reg/lakefile.toml Reg/lake-manifest.json | tar -xf - -C "$host"
git archive "$candidate" -- tools/lean-inspector tools/lean-inspector-interface tools/lean-inspector-reg | tar -xf - -C "$host"

runtime_config="$scratch/runtime"
mkdir "$runtime_config"
cp "$host/.config/mise/conf.d/compiled-judge-runtime.toml" "$runtime_config/mise.toml"
mise -C "$runtime_config" trust
mise -C "$runtime_config" install http:trureturing-compiled-judge-runtime
runtime=$(dirname "$(mise -C "$runtime_config" which trureturing-compiled-judge-runtime)")
cp -R "$runtime/tools/scripts" "$runtime/tools/StrataLint.Lean" "$host/tools/"
export STRATALINT_NATIVE_SOURCE_ROOT="$host"
export STRATALINT_NATIVE_DOTNET_CLI="$runtime/managed/StrataLint.Lean.dll"

# These are the Mathlib roots imported by the registered Inspector fixtures.
export MATHLIB_NO_CACHE_ON_UPDATE=1
(cd "$host" && lake exe cache get \
    Mathlib.Algebra.BigOperators.Field Mathlib.Algebra.BigOperators.Fin \
    Mathlib.Algebra.BigOperators.Group.Finset.Basic Mathlib.Algebra.BigOperators.Ring.Finset \
    Mathlib.Algebra.Order.Ring.Rat Mathlib.Data.Finset.Card Mathlib.Data.Finset.Fold \
    Mathlib.Data.Finset.SDiff Mathlib.Data.Fintype.Basic Mathlib.Data.Fintype.EquivFin \
    Mathlib.Data.Fintype.Lattice Mathlib.Data.Fintype.Pi Mathlib.Data.Fintype.Prod \
    Mathlib.Data.Fintype.Sum Mathlib.Data.Quot Mathlib.Data.Rat.Cast.Order \
    Mathlib.Data.Set.Basic Mathlib.Data.Set.Card Mathlib.Data.Set.Image Mathlib.Data.Set.Lattice \
    Mathlib.Data.Setoid.Basic Mathlib.Logic.Equiv.Sum Mathlib.Logic.Function.Basic \
    Mathlib.Order.Fin.Basic Mathlib.Tactic.FinCases Mathlib.Tactic.TFAE)
(cd "$host/tools/lean-inspector" && lake build reportInspector inputDiscovery +DependencyReadoutMain:olean)
targets=(+LeanInformationAuditRegTests.DependencyReadoutTests:olean)
for side in Source Left Right ConflictRight SharedRight; do
    targets+=("+LeanInformationAuditRegTests.NativeCapacity.$side:olean")
done
jq -r '.scripts[] | select(.id == "scoped-report-policy") | .actions[] |
    if (.operation | startswith("verify.inspector-reg-import-") or startswith("verify.inspector-catalog-consumer-")) then .argv[5]
    elif (.operation | startswith("verify.inspector-wire-") or startswith("verify.inspector-compiler-control-") or startswith("verify.inspector-reg-fixture-")) then .argv[4] else empty end' \
    .chrono-harness/projects.json | sort -u > "$scratch/registered-reg-modules"
while IFS= read -r module; do targets+=("+$module:olean"); done < "$scratch/registered-reg-modules"
(cd "$host/tools/lean-inspector-reg" && lake build "${targets[@]}")
LEAN_PATH=$(cd "$host/tools/lean-inspector-reg" && lake env printenv LEAN_PATH)
export LEAN_PATH
if [[ $mode == github ]]; then
    printf 'LEAN_PATH=%s\nSTRATALINT_NATIVE_SOURCE_ROOT=%s\nSTRATALINT_NATIVE_DOTNET_CLI=%s\n' \
        "$LEAN_PATH" "$host" "$STRATALINT_NATIVE_DOTNET_CLI" >> "$GITHUB_ENV"
    if [[ -n ${DOTNET_ROOT:-} ]]; then
        printf 'DOTNET_ROOT=%s\n' "$DOTNET_ROOT" >> "$GITHUB_ENV"
    fi
    for command in chrono-harness lean python3 dotnet; do
        dirname "$(command -v "$command")"
    done >> "$GITHUB_PATH"
else
    "$root/.chrono-harness/bin/chrono-harness" check
fi
