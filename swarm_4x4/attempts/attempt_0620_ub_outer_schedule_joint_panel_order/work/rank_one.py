"""Fixed-slot census of the shared rank-one update and its controls."""
import argparse
from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path
import sys

WORK = Path(__file__).resolve().parent
ATTEMPTS = WORK.parents[1]
DISPATCH = WORK.parent / "candidate/best_4x4.ir"
SEAM = next(ATTEMPTS.glob("attempt_0555*/work/addition-24740.ir"))
sys.path.insert(0, str(next(ATTEMPTS.glob("attempt_0075*/work"))))
import exact_alloc as ea
sys.path.insert(0, str(next(ATTEMPTS.glob("attempt_0429*/work"))))
from audit import integer_floor


def rewrite(base, semantics, rows, cols, left_pair, mode):
    right_pair = tuple(k for k in range(4) if k not in left_pair)
    latest = {semantics[i]: i for i in range(32)}
    sums = {}
    mixes = {}
    ops = []
    next_id = 32 + len(base.ops)

    def emit(code, a, b):
        nonlocal next_id
        value = next_id
        next_id += 1
        ops.append(ea.SSAOp(code, value, (a, b)))
        return value

    def prepare(side, lane, k, support, targets, code):
        key = side, lane, k
        if key not in mixes:
            sum_key = side, lane
            pure = (lambda i: latest["A", lane, i]) if side == "A" else (
                lambda i: latest["B", i, lane]
            )
            if mode == "duplicate" or sum_key not in sums:
                sums[sum_key] = emit("add", *(pure(i) for i in support))
            for target in targets if mode == "eager" else (k,):
                mixes[side, lane, target] = emit(code, pure(target), sums[sum_key])
        return mixes[key]

    for op in base.ops:
        tag = semantics[op.dest]
        if op.code == "copy" and tag[0] in ("A", "B"):
            latest[tag] = op.dest
        if op.code == "mul":
            _, output, mask = tag
            row, col = divmod(output, 4)
            k = mask.bit_length() - 1
            if row in rows and col in cols:
                if mode == "classical":
                    src = latest["A", row, k], latest["B", k, col]
                elif k in left_pair:
                    src = latest["A", row, k], prepare(
                        "B", col, k, right_pair, left_pair, "sub"
                    )
                else:
                    src = (prepare("A", row, k, left_pair, right_pair, "add"),
                           latest["B", k, col])
                op = ea.SSAOp("mul", op.dest, src)
        ops.append(op)
    return ea.canonicalize_ssa(ea.SSAProgram(ops, base.outputs))


def allocate(trace):
    floor = integer_floor(trace)
    mapping, cost, exact = ea.solve_tier_exact(trace, max_tier=8, time_limit=3)
    if mapping is None:
        return {"floor": floor, "cost": None, "exact": False}, None
    ir = ea.emit_ir_from_ssa(trace, mapping)
    assert ea.verify_and_score_ir(ir) == cost
    pg, addr = ea.parse_ir_to_ssa(ir)
    breakdown = Counter()
    for op in pg.ops:
        breakdown[op.code] += sum(ea.addr_cost(addr[src]) for src in op.srcs)
    breakdown["exit"] = sum(ea.addr_cost(addr[out]) for out in pg.outputs)
    assert sum(breakdown.values()) == cost and floor <= cost
    return {"floor": floor, "cost": cost, "exact": exact or floor == cost,
            "reads": breakdown, "ops": Counter(op.code for op in pg.ops)}, ir


def main():
    cli = argparse.ArgumentParser()
    cli.add_argument("scope", choices=("pilot", "rectangles"))
    cli.add_argument("--anchor", choices=("seam", "dispatch"), default="seam")
    cli.add_argument("--mode", choices=("shared", "eager", "duplicate", "classical"), default="shared")
    cli.add_argument("--column", type=int, choices=range(4), default=0,
                     help="output column for the pilot")
    args = cli.parse_args()
    scope = f"pilot-col{args.column}" if args.scope == "pilot" and args.column else args.scope
    name = f"{scope}-{args.anchor}-{args.mode}"
    anchor = SEAM if args.anchor == "seam" else DISPATCH
    raw = anchor.read_text()
    assert ea.verify_and_score_ir(raw) == 665
    base, _ = ea.parse_ir_to_ssa(raw)
    semantics = ea.decompile_semantics(base)
    groups = [(i,) for i in range(4)] + list(combinations(range(4), 2)) + [tuple(range(4))]
    patches = ([((row,), (args.column,)) for row in range(4)] if args.scope == "pilot"
               else product(groups, repeat=2))
    best = float("inf")
    for rows, cols in patches:
        for left in combinations(range(4), 2):
            trace = rewrite(base, semantics, rows, cols, left, args.mode)
            record, ir = allocate(trace)
            record.update(rows=rows, cols=cols, left=left, mode=args.mode)
            print(json.dumps(record), flush=True)
            if ir and record["cost"] < best:
                best = record["cost"]
                (WORK / f"{name}-best.ir").write_text(ir)
                (WORK / f"{name}-best.json").write_text(json.dumps(record) + "\n")


if __name__ == "__main__":
    main()
