#!/usr/bin/env bash
set -euo pipefail
export PYTHONPATH=../../..
export TMPDIR="$PWD/work/tmp"
p=../../.venv/bin/python
ir="${1:-candidate/best_4x4.ir}"
"$p" -B ../../.locked_eval/evaluator.py --mode ub --ir "$ir"
"$p" -B ../../scripts/ir_to_lean.py "$ir" work/VerifiedUpperBound.lean
printf '\n#print axioms Matmul4x4.UpperBound.matmul_4x4_upper_bound\n' >>work/VerifiedUpperBound.lean
root="$PWD"
(cd ../../lean_proj && LEAN_PATH="$PWD/.lake/build/lib/lean" lean "$root/work/VerifiedUpperBound.lean")
