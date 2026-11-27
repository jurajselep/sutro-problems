"""Retry fixed traces whose initial coloring run reached its time limit."""
from pathlib import Path
import sys
from time import monotonic

from exact_alloc import emit_ir_from_ssa, parse_ir_to_ssa, solve_tier_exact, verify_and_score_ir

start = monotonic()
paths = {
    line.split()[0]
    for log in sys.argv[1:]
    for line in Path(log).read_text().splitlines()
    if line.endswith(" unproved")
}
for name in sorted(paths):
    path = Path(name)
    program, _ = parse_ir_to_ssa(path.read_text())
    assignment, score, optimal = solve_tier_exact(program, max_tier=8, time_limit=5.0)
    print(path, score, "optimal" if optimal else "unproved", flush=True)
    if assignment is not None and score < 665:
        ir = emit_ir_from_ssa(program, assignment)
        assert verify_and_score_ir(ir) == score
        path.with_suffix(".retry.ir").write_text(ir)
print("retried", len(paths), "wall_seconds", monotonic() - start, flush=True)
