#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1
export PATH="$HOME/.elan/bin:$PATH"
tile=${1:-1}
proposal=${2:-candidate/best_4x4.ir}
prior=(../attempt_0084*/work)
PYTHONPATH="$(realpath "${prior[0]}")" ../../.venv/bin/python - "$tile" "$proposal" <<'PY'
from audit import *
tile=tiles[int(sys.argv[1])]
path=sys.argv[2]
tile_product_audit('work/incumbent.ir',tile,8)
tile_product_audit(path,tile,7)
prog,_=parse_ir_to_ssa(Path(path).read_text())
for tiers in (7,8):
    _,value,exact=solve_tier_exact(prog,max_tier=tiers,need_assignment=False,time_limit=8)
    assert exact and value==verify_and_score_ir(Path(path).read_text())
    print('fixed trace',tiers,value,exact)
PY
checker=(../attempt_0075*/work/check_witness.sh)
bash "${checker[0]}" "$proposal"
