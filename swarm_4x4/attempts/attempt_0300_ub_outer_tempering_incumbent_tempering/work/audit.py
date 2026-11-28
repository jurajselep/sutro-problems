"""Report exact cost composition and check unrestricted fixed-trace bounds."""
from collections import Counter
from pathlib import Path
import sys

from rectangle import addr_cost, parse_ir_to_ssa, verify_and_score_ir
from exact_alloc import extract_liveness_and_cliques
from price import unrestricted_bound


def audit(path):
    ir = path.read_text()
    program, physical = parse_ir_to_ssa(ir)
    cost = Counter(exit=sum(addr_cost(physical[v]) for v in program.outputs))
    counts = Counter(op.code for op in program.ops)
    for op in program.ops:
        cost[op.code] += sum(addr_cost(physical[v]) for v in op.srcs)
    score = verify_and_score_ir(ir)
    assert sum(cost.values()) == score
    _, _, _, reads, _, live = extract_liveness_and_cliques(program)
    print(path.name, "score", score, "unrestricted lower bound", unrestricted_bound(program),
          "ops", dict(counts), "reads", sum(reads), "peak live", live,
          "cost", dict(cost), flush=True)


if __name__ == "__main__":
    for filename in sys.argv[1:]:
        audit(Path(filename))
