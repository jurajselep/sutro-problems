#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
root=$(realpath ../..)
py="$root/.venv/bin/python"
ir=$(realpath "$1")
proof=$(realpath -m "$2")
"$py" -B work/score.py "$ir"
"$py" -B "$root/scripts/ir_to_lean.py" "$ir" "$proof"
printf '\n#print axioms Matmul4x4.UpperBound.matmul_4x4_upper_bound\n' >> "$proof"
cd "$root/lean_proj"
LEAN_PATH="$root/lean_proj/.lake/build/lib/lean" lean --root="$(dirname "$proof")" "$proof"
