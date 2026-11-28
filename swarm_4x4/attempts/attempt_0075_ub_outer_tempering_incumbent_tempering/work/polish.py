"""Apply exact per-tier coloring to distinct SSA traces from the native search."""
import argparse
from pathlib import Path

from exact_alloc import emit_ir_from_ssa, parse_ir_to_ssa, solve_tier_exact, verify_and_score_ir

parser = argparse.ArgumentParser()
parser.add_argument("--skip-log", action="append", type=Path, default=[])
parser.add_argument("--time-limit", type=float, default=1.0)
parser.add_argument("output", type=Path)
parser.add_argument("inputs", nargs="+", type=Path)
args = parser.parse_args()

seen = set()
for log in args.skip_log:
    for line in log.read_text().splitlines():
        if line.endswith(" optimal"):
            checked = Path(line.split()[0])
            if checked.is_file():
                trace, _ = parse_ir_to_ssa(checked.read_text())
                seen.add(repr(trace))

best = 668
count = 0
for path in args.inputs:
    raw = path.read_text()
    prog, _ = parse_ir_to_ssa(raw)
    key = repr(prog)
    if key in seen:
        continue
    seen.add(key)
    count += 1
    assignment, score, optimal = solve_tier_exact(prog, max_tier=8, time_limit=args.time_limit)
    original = verify_and_score_ir(raw)
    print(path, original, score, "optimal" if optimal else "unproved", flush=True)
    if assignment is None or score >= best:
        continue
    witness = emit_ir_from_ssa(prog, assignment)
    assert verify_and_score_ir(witness) == score
    best = score
    tmp = args.output.with_suffix(".tmp")
    tmp.write_text(witness)
    tmp.replace(args.output)
print("distinct exact-coloring inputs", count, flush=True)
