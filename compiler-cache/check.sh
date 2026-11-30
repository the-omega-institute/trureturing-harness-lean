#!/bin/sh
set -eu
cd "$(dirname "$0")"
: "${CHRONO_CACHE:?set CHRONO_CACHE to the pinned chrono-cache executable}"
: "${VERUS:?set VERUS to the pinned verifier}"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cargo fmt --check
cargo build --release --locked
"$VERUS" --crate-type=lib --no-cheating --no-external-by-default --num-threads 2 src/policy.rs -o "$tmp/policy.rlib"
python3 tests/admission.py "$CHRONO_CACHE" "${CARGO_TARGET_DIR:-target}/release/trureturing-compiler-cache"
