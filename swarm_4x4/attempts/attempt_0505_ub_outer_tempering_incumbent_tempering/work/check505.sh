#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
root=$(realpath ../..)
ir=$(realpath "${1:-candidate/best_4x4.ir}")
prior=(../attempt_0084*/work)
PYTHONPATH="$(realpath "${prior[0]}")" "$root/.venv/bin/python" - "$ir" "${2:-0}" <<'AUDIT'
from audit import tile_product_audit
from search import *

path, index = sys.argv[1:]
tile = tiles[int(index)]
tile_product_audit('work/incumbent.ir', tile, 8)
tile_product_audit(path, tile, 7)
raw = Path(path).read_text()
program, _ = parse_ir_to_ssa(raw)
score = verify_and_score_ir(raw)
for tiers in (7, 8):
    _, cost, exact = solve_tier_exact(program, max_tier=tiers, need_assignment=False, time_limit=10)
    assert exact and cost == score, (tiers, cost, exact, score)
    print('exact fixed trace', tiers, cost)
AUDIT
"$root/.venv/bin/python" "$root/.locked_eval/evaluator.py" --mode ub --ir "$ir"
"$root/.venv/bin/python" "$root/scripts/ir_to_lean.py" "$ir" work/UpperBound.lean
gate_cache=$(find "$root/attempts" -maxdepth 1 -name 'attempt_0196*' -print -quit)/work/replay/.lake/build/lib/lean
overlay="$(realpath work)/lean505"
mkdir -p "$overlay/Matmul4x4"
for module in Locked Proofs LowerBound.olean; do
    ln -sfn "$gate_cache/Matmul4x4/$module" "$overlay/Matmul4x4/$module"
done
src=$(realpath work/UpperBound.lean)
cd "$root/lean_proj"
LEAN_PATH="$gate_cache" lean --root="$(dirname "$src")" -o "$overlay/Matmul4x4/UpperBound.olean" "$src"
LEAN_PATH="$overlay:$gate_cache" lean "$root/lean_proj/Matmul4x4/Locked/CheckGate.lean"
