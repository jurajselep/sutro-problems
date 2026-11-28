"""Exact per-tier coloring of distinct SSA traces emitted by the native search."""
from pathlib import Path
import sys
import dual
from exact_alloc import parse_ir_to_ssa, solve_tier_exact, emit_ir_from_ssa, verify_and_score_ir

seen = set()
best = 668
out = Path(sys.argv[1])
for path in map(Path, sys.argv[2:]):
    raw = path.read_text()
    prog, _ = parse_ir_to_ssa(raw)
    key = repr(prog)
    if key in seen:
        continue
    seen.add(key)
    assignment, score, optimal = solve_tier_exact(prog, max_tier=8, time_limit=1.0)
    original = verify_and_score_ir(raw)
    print(path, original, score, 'optimal' if optimal else 'unproved', flush=True)
    if assignment is None or score >= best:
        continue
    witness = emit_ir_from_ssa(prog, assignment)
    assert verify_and_score_ir(witness) == score
    best = score
    out.with_suffix('.tmp').write_text(witness)
    out.with_suffix('.tmp').replace(out)
print('distinct exact-coloring inputs', len(seen), flush=True)
