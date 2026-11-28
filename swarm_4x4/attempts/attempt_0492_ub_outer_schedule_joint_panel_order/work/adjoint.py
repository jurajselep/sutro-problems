"""Construct and score the adjoints of the incumbent's two linear maps."""
import argparse
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path
import sys

WORK = Path(__file__).resolve().parent
ATTEMPTS = WORK.parents[1]
sys.path.insert(0, str(next(ATTEMPTS.glob("attempt_0075_*/work"))))
import exact_alloc as ea

ea.TIER_CAPS_8 = tuple(2 * t - 1 for t in range(1, 100))


def transpose_index(index):
    row, col = divmod(index, 4)
    return 4 * col + row


def adjoint(base, fixed, stage, transfer="eager", bypass=()):
    ops = []
    coefficients = {}
    staged_inputs = {}
    uses = Counter()
    cotangent = {}
    root = {i: i for i in range(32)}
    for op in base.ops:
        if op.code == "copy":
            root[op.dest] = root[op.srcs[0]]

    def emit(code, *srcs):
        dest = 32 + len(ops)
        ops.append(ea.SSAOp(code, dest, srcs))
        return dest

    def accumulate(forward, value):
        if transfer == "eager":
            forward = root.get(forward, forward)
        if forward in cotangent:
            value = emit("add", cotangent[forward], value)
        cotangent[forward] = value

    linear_offset = 16 if fixed == "A" else 0
    coefficient_offset = 16 - linear_offset
    for i, out in enumerate(base.outputs):
        cotangent[out] = linear_offset + i
    for op in reversed(base.ops):
        if op.dest not in cotangent:
            continue
        value = cotangent[op.dest]
        if op.code == "add":
            for src in op.srcs:
                accumulate(src, value)
        elif op.code == "copy":
            accumulate(op.srcs[0], value)
        elif op.code == "mul":
            c, x = sorted(op.srcs, key=root.__getitem__, reverse=fixed == "B")
            home = coefficient_offset + transpose_index(root[c] - coefficient_offset)
            if c >= 32 and c not in coefficients and c not in bypass:
                coefficients[c] = emit("copy", home)
            if value < 32:
                assert linear_offset <= value < linear_offset + 16
                use = uses[value]
                uses[value] += 1
                span = (0, 4) if stage is True else stage.get(value) if stage else None
                if span and span[0] <= use < span[1]:
                    if value not in staged_inputs:
                        staged_inputs[value] = emit("copy", value)
                    value = staged_inputs[value]
            accumulate(x, emit("mul", coefficients.get(c, home), value))
        else:
            raise ValueError(op)
    outs = tuple(cotangent[linear_offset + i] for i in range(16))
    return ea.SSAProgram(ops, outs)


def score(pg, seconds):
    assert ea.verify_classical_ssa(pg)
    peak = ea.extract_liveness_and_cliques(pg)[-1]
    tiers = (peak + 2) // 2
    alloc, cost, exact = ea.solve_tier_exact(pg, max_tier=tiers, time_limit=seconds)
    ir = ea.emit_ir_from_ssa(pg, alloc) if alloc is not None else None
    if ir is not None:
        assert ea.verify_and_score_ir(ir) == cost
    return cost, exact, ir, peak


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--transfer", default="eager", choices=("eager", "structural"))
    args = parser.parse_args()
    base, _ = ea.parse_ir_to_ssa((WORK / "control.ir").read_text())
    for fixed, stage in product("AB", (False, True)):
        pg = adjoint(base, fixed, stage, args.transfer)
        cost, exact, ir, peak = score(pg, 20)
        label = f"{args.transfer}-{fixed}-{int(stage)}"
        print(label, cost, exact, peak, dict(Counter(op.code for op in pg.ops)), flush=True)
        if ir:
            (WORK / f"{label}.ir").write_text(ir)


if __name__ == "__main__":
    main()
