#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")/.."
export LEAN_PATH="$(realpath ../../lean_proj/.lake/build/lib/lean)"
for exits in 3 4 Early; do
  PYTHONDONTWRITEBYTECODE=1 python3 ../../scripts/ir_to_lean.py "work/terminal_${exits,,}_colored.ir" "work/Terminal${exits}.lean"
  lean +leanprover/lean4:v4.36.0 "work/Terminal${exits}.lean"
done
