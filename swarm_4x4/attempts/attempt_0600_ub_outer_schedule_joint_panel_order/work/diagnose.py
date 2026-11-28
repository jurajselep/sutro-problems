"""Price the pure same-slot control and summarize read costs for a witness."""
import argparse
from collections import Counter
import json
from pathlib import Path

from cyclic import WORK, ea, rewrite, integer_floor


def cost_parts(raw):
    prog, addr = ea.parse_ir_to_ssa(raw)
    costs = Counter()
    counts = Counter()
    degrees = dict.fromkeys(range(32), 1)
    for op in prog.ops:
        degree = (sum(degrees[v] for v in op.srcs) if op.code == "mul"
                  else max(degrees[v] for v in op.srcs))
        degrees[op.dest] = degree
        label = "prep" if degree == 1 and op.code in {"add", "sub"} else op.code
        costs[label] += sum(ea.addr_cost(addr[v]) for v in op.srcs)
        counts[label] += 1
    costs["exit"] = sum(ea.addr_cost(addr[v]) for v in prog.outputs)
    print("read costs", dict(costs), "operations", dict(counts), flush=True)


def diagnostics(anchor, name):
    raw = anchor.read_text()
    base, _ = ea.parse_ir_to_ssa(raw)
    record = json.loads((WORK / (name + "-best.json")).read_text())
    filename, rows, cols, support, order, *batch = record["case"]
    assert filename == anchor.name
    pure = rewrite(base, rows, cols, support, order, batch or None, pure_control=True)
    transformed = rewrite(base, rows, cols, support, order, batch or None)
    mapping, cost, exact = ea.solve_tier_exact(pure, max_tier=7, time_limit=10)
    assert exact and mapping
    ir = ea.emit_ir_from_ssa(pure, mapping)
    assert ea.verify_and_score_ir(ir) == cost == integer_floor(pure)
    (WORK / (name + "-matched.ir")).write_text(ir)
    for label, pg, program in (
        ("anchor", base, raw),
        ("transformed", transformed, (WORK / (name + "-best.ir")).read_text()),
        ("pure same slots", pure, ir),
    ):
        _, birth, end, _, _, peak = ea.extract_liveness_and_cliques(pg)
        print(label, ea.verify_and_score_ir(program), "peak", peak,
              "total live intervals", sum(z-a for a, z in zip(birth, end)), flush=True)
        cost_parts(program)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("anchor", type=Path)
    parser.add_argument("name")
    args = parser.parse_args()
    diagnostics(args.anchor, args.name)
