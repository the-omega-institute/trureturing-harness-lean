#!/bin/sh
set -eu
test "$(readlink AGENTS.md)" = CLAUDE.md
chrono-instructions rules --host-root . > /dev/null
chrono-pr pr-reminders
chrono-ci verify --host-root . --config .chrono-harness/ci/github.json
bash -n tools/lean-inspector/check-environment.sh
status=0
bash tools/lean-inspector/check-environment.sh invalid >/dev/null 2>&1 || status=$?
test "$status" -eq 2
