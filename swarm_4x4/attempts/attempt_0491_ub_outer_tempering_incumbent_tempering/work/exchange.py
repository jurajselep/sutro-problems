"""Fixed-order quadratic basis exchange, with direct staging controls."""
import argparse
from collections import Counter
from pathlib import Path
import sys

WORK = Path(__file__).resolve().parent
sys.path.insert(0, str(next(WORK.parent.parent.glob("attempt_0097*/work"))))
from exact_alloc import (
    SSAOp, SSAProgram, canonicalize_ssa, emit_ir_from_ssa,
    parse_ir_to_ssa, solve_tier_exact, verify_and_score_ir,
)


def cases(program, exhaustive):
    owner = {}
    uses = {}

    def visit(value, output):
        if value < 32:
            return
        step = value - 32
        op = program.ops[step]
        if op.code not in ("mul", "add"):
            return
        owner[value] = output
        if op.code == "add":
            for source in op.srcs:
                uses[source] = step
                visit(source, output)

    for output, root in enumerate(program.outputs):
        visit(root, output)

    plans = []
    for anchor, index in owner.items():
        anchor_last = uses.get(anchor, len(program.ops))
        for target, read in uses.items():
            if owner[target] == index:
                continue
            first = max(anchor, target) - 31
            last = min(anchor_last, read - 1)
            if first > last:
                continue
            gaps = range(first, last + 1) if exhaustive else sorted({first, last})
            for gap in gaps:
                # Favor releasing Y for a long interval without extending X.
                priority = (max(0, read - anchor_last), -(read - gap))
                plans.append((priority, (anchor, target, gap, read)))
    return [plan for _, plan in sorted(plans)]


def transform(program, plan, kind):
    anchor, target, gap, read = plan
    stored = 32 + len(program.ops)
    decoded = stored + 1
    rewritten = []
    for step, op in enumerate(program.ops):
        if step == gap:
            encoding = (SSAOp("add", stored, (anchor, target)) if kind == "sum"
                        else SSAOp("copy", stored, (target,)))
            rewritten.append(encoding)
        if step == read:
            if kind == "sum":
                rewritten.append(SSAOp("sub", decoded, (stored, anchor)))
            elif kind == "double":
                rewritten.append(SSAOp("copy", decoded, (stored,)))
            else:
                decoded = stored
            op = SSAOp(op.code, op.dest,
                       tuple(decoded if s == target else s for s in op.srcs))
        rewritten.append(op)
    return canonicalize_ssa(SSAProgram(rewritten, program.outputs))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--all-gaps", action="store_true")
    parser.add_argument("--limit", type=int)
    parser.add_argument("--prefix", default="edge")
    parser.add_argument("--include-leaves", action="store_true")
    parser.add_argument("--include-roots", action="store_true")
    args = parser.parse_args()
    program, _ = parse_ir_to_ssa((WORK / "control.ir").read_text())
    menu = [
        plan for plan in cases(program, args.all_gaps)
        if (args.include_leaves
            or all(program.ops[v - 32].code == "add" for v in plan[:2]))
        and (args.include_roots or plan[0] not in program.outputs)
    ]
    print("menu", len(menu), flush=True)
    best = float("inf")
    status = Counter()
    for i, plan in enumerate(menu[:args.limit], 1):
        trace = transform(program, plan, "sum")
        addresses, score, optimal = solve_tier_exact(trace, max_tier=8, time_limit=2,
                                                      cutoff=None if best == float("inf") else best)
        if not optimal:
            status["unproven_at_cutoff"] += 1
        else:
            status["optimal"] += 1
        if addresses and score < best:
            best = score
            for kind in ("sum", "single", "double"):
                if kind != "sum":
                    trace = transform(program, plan, kind)
                    addresses, score, optimal = solve_tier_exact(trace, max_tier=8, time_limit=3)
                if addresses:
                    ir = emit_ir_from_ssa(trace, addresses)
                    assert verify_and_score_ir(ir) == score
                    (WORK / f"{args.prefix}-{kind}.ir").write_text(ir)
                print(i, plan, kind, score, optimal, flush=True)
    print("done", sum(status.values()), dict(status), best, flush=True)


if __name__ == "__main__":
    main()
