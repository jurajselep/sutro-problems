#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
py=../../.venv/bin/python
"$py" - <<'PY'
import sys
sys.path.insert(0, 'work')
from adjoint479 import WORK, check, parse_ir_to_ssa
from exact_neighbors import rotations

seed = parse_ir_to_ssa((WORK/'prior-route-seed.ir').read_text())[0]
new = next(pg for key,pg in rotations(seed) if key == ('rotate', 80, 35, 55))
assert check(new, WORK/'replay-rotation.ir') == 665
PY
"$py" work/gap_route.py work/replay-final.ir --reference work/replay-rotation.ir \
    --owners 31 30 --pin --window 76 111 --cap 665 --seconds 12 --lead 8 --band 4
cmp work/replay-final.ir candidate/best_4x4.ir
bash work/check.sh work/replay-final.ir
