#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/.."
binary=$(mktemp)
trap 'rm -f "$binary"' EXIT
rustc -O ../attempt_0193*/work/profiles.rs -o "$binary"
"$binary" 35 53 0 > work/cap449_35_53_profiles.txt
../../.venv/bin/python work/subspace_probe.py > work/cap449_subspaces.json
../../.venv/bin/python work/near_frontier.py > work/cap449_near.json
../../.venv/bin/python work/last_449.py > work/cap449_integer.jsonl
