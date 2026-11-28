#!/usr/bin/env bash
set -euo pipefail
export PYTHONPATH=../../..
export TMPDIR="$PWD/work/tmp"
py=../../.venv/bin/python
ir="$1"
"$py" -B ../../.locked_eval/evaluator.py --mode ub --ir "$ir"
"$py" -B ../../scripts/ir_to_lean.py "$ir" ${2:-work/VerifiedUpperBound.lean}
printf '\n#print axioms Matmul4x4.UpperBound.matmul_4x4_upper_bound\n' >>${2:-work/VerifiedUpperBound.lean}
root="$PWD"
(cd ../../lean_proj && LEAN_PATH="$PWD/.lake/build/lib/lean" lean "$root/${2:-work/VerifiedUpperBound.lean}")
