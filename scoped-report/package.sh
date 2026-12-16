#!/usr/bin/env bash
# Pack a tested assembler and the Python entry points that load it.
set -euo pipefail
binary=${1:?expected the release assembler}
output=${2:?expected the archive path}
reader=${3:?expected the utility workspace reader}
root=$(cd "$(dirname "$0")/.." && pwd -P)
stage=$(mktemp -d)
trap 'rm -rf -- "$stage"' EXIT
package="$stage/trureturing-lean-report"
inspector="$package/tools/lean-inspector"
mkdir -p "$inspector/bin" "$package/tools/scripts/report"
install -m 644 "$root/LICENSE" "$package/LICENSE"
install -m 755 "$root/tools/lean-inspector/scoped.py" "$inspector/trureturing-lean-report"
for module in build_work compiled_scope materials native program_inputs publication report_trace report_workspace; do
    install -m 644 "$root/tools/lean-inspector/$module.py" "$inspector/$module.py"
done
install -m 644 "$root/tools/scripts/report/lean-report-selection.py" "$package/tools/scripts/report/"
install -m 755 "$binary" "$inspector/bin/trureturing-scoped-report"
install -m 755 "$reader" "$inspector/bin/trureturing-compiler-publication"
install -m 755 "$(dirname "$binary")/trureturing-interface-inventory" "$inspector/"
install -m 755 "$(dirname "$binary")/trureturing-reg-manifest" "$inspector/"
PYTHONDONTWRITEBYTECODE=1 "$inspector/trureturing-lean-report" --help >/dev/null
tar -czf "$output" -C "$stage" trureturing-lean-report
