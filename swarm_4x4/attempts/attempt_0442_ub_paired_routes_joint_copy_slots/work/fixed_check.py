"""Reallocate the emitted fixed copy trace under exact per-tier capacities."""
from pathlib import Path
import sys

from search_scipy import ea

ir = Path(sys.argv[1]).read_text()
program, _ = ea.parse_ir_to_ssa(ir)
for width in (7,8):
    assignment, cost, exact = ea.solve_tier_exact(program,max_tier=width,time_limit=15)
    print(f'tiers={width} cost={cost} exact={exact}')
    assert exact and assignment is not None
    assert ea.verify_and_score_ir(ea.emit_ir_from_ssa(program,assignment)) == cost
    assert ea.verify_and_score_ir(ir) == cost
