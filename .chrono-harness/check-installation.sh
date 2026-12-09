#!/bin/sh
set -eu
# Match the local bootstrap adapters to chrono-harness-template commit 38fd2ab1733633f4c956e72ebee373f462edaea4.
test "$(git hash-object .chrono-harness/setup.sh)" = 3a94550f406c639accc8b63e439c7699cdb0df88
test "$(git hash-object .config/mise/conf.d/template-bootstrap.toml)" = 27ec59f1279685acc25fb54f0314ca04e7814d28
test "$(readlink AGENTS.md)" = CLAUDE.md
chrono-instructions rules --host-root . > /dev/null
chrono-pr pr-reminders
chrono-ci verify --host-root . --config .chrono-harness/ci/github.json
bash -n tools/lean-inspector/check-environment.sh
status=0
bash tools/lean-inspector/check-environment.sh invalid >/dev/null 2>&1 || status=$?
test "$status" -eq 2
