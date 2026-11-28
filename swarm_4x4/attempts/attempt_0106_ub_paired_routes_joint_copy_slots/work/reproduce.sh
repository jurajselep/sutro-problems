#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
p=../../.venv/bin/python
"$p" - <<'PY'
import sys
sys.path.insert(0, 'work')
from relay import ATTEMPTS, HERE, ea, input_routes, trace

control = HERE/'control.ir'
alternative = next(ATTEMPTS.glob('attempt_0062*/work/cooler_416.ir'))
for name, seed, move in (
    ('reproduced_b31', control, (29, 113, 113, (1, 2, 2, 2))),
    ('reproduced_separated', alternative, (15, 92, 96, (1, 1, 2, 2))),
    ('reproduced_descending', control, (23, 19, 26, (0, 1, 2, 2))),
):
    program, _ = ea.parse_ir_to_ssa(seed.read_text())
    routed = trace(program, *input_routes(program), *move)
    assignment, score, optimal = ea.solve_tier_exact(routed)
    assert optimal and assignment, name
    ir = ea.emit_ir_from_ssa(routed, assignment)
    assert ea.verify_and_score_ir(ir) == score, name
    (HERE/f'{name}.ir').write_text(ir)
    root = move[0]
    _, slots, _ = input_routes(routed)
    addresses = [assignment[root]]+[assignment[routed.ops[k].dest] for k in slots[root]]
    print(name, score, addresses)
PY
bash work/check.sh candidate/best_4x4.ir work/check_candidate
