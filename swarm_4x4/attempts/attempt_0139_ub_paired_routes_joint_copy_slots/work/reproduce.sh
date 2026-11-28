#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 PYTHONPATH=work
../../.venv/bin/python - <<'PY'
from certify_panels import lower_bound
from panels import HERE, dependencies, ea, restrictions, rewrite

seed, _ = ea.parse_ir_to_ssa((HERE / "frozen.ir").read_text())
aliases, products = dependencies(seed)
panel, mapping = next(
    (panel, mapping) for panel, mapping in restrictions(products, (2,))
    if panel[:4] == ("A", (3,), (0, 1), (1, 0))
)
trace = rewrite(seed, aliases, mapping)
assignment, cost, optimum = ea.solve_tier_exact(trace, max_tier=8, time_limit=8)
assert assignment and optimum and cost == 672
ir = ea.emit_ir_from_ssa(trace, assignment)
assert ea.verify_and_score_ir(ir) == 672
print("replayed panel", panel, "exact score", cost, "integer LP floor", lower_bound(trace))
(HERE / "reproduced_672.ir").write_text(ir)
PY
bash ../attempt_0094_ub_paired_routes_joint_copy_slots/work/check.sh work/reproduced_672.ir work/check_reproduced
cmp work/reproduced_672.ir work/panel_672.ir
../../.venv/bin/python work/capture_check.py
../../.venv/bin/python work/capture_check.py --certify
bash ../attempt_0094_ub_paired_routes_joint_copy_slots/work/check.sh work/capture_668.ir work/check_capture
