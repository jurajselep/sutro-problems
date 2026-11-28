"""Transpose a classical matmul circuit in either of its linear arguments."""
import argparse
from collections import Counter, defaultdict
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(next(HERE.parent.parent.glob("attempt_0009*/work"))))
import exact_alloc as ea


def transpose_grid(index):
    return 4 * (index % 4) + index // 4


def adjoint(program, fixed, merge="online", staging="tree"):
    operations = []

    def emit(code, *sources):
        value = 32 + len(operations)
        operations.append(ea.SSAOp(code, value, sources))
        return value

    fixed_base = 0 if fixed == "A" else 16
    linear_base = 16 - fixed_base
    coefficient = {
        fixed_base + i: fixed_base + transpose_grid(i) for i in range(16)
    }
    alias = {i: i for i in range(32)}
    copy_parent = {}
    for op in program.ops:
        alias[op.dest] = op.dest
        if op.code == "copy":
            copy_parent[op.dest] = op.srcs[0]
            alias[op.dest] = alias[op.srcs[0]]

    def factor(value):
        if staging != "tree":
            root = alias[value]
            if staging == "none" or value == root:
                return coefficient[root]
            if value not in coefficient:
                coefficient[value] = emit("copy", coefficient[root])
            return coefficient[value]
        if value not in coefficient:
            coefficient[value] = emit("copy", factor(copy_parent[value]))
        return coefficient[value]

    pending = defaultdict(list)

    def contribute(value, term):
        terms = pending[value]
        if merge == "online" and terms:
            terms[0] = emit("add", terms[0], term)
        else:
            terms.append(term)

    def finish(value):
        terms = pending.pop(value)
        while len(terms) > 1:
            terms = [
                emit("add", *terms[i:i + 2]) if i + 1 < len(terms) else terms[i]
                for i in range(0, len(terms), 2)
            ]
        return terms[0]

    for i, output in enumerate(program.outputs):
        contribute(output, linear_base + i)
    for op in reversed(program.ops):
        if op.dest not in pending:
            continue
        term = finish(op.dest)
        if op.code == "mul":
            coeff, source = op.srcs
            if alias[coeff] not in range(fixed_base, fixed_base + 16):
                coeff, source = source, coeff
            assert alias[source] in range(linear_base, linear_base + 16)
            contribute(source, emit("mul", factor(coeff), term))
        elif op.code in ("add", "copy"):
            for source in op.srcs:
                contribute(source, term)
        else:
            raise ValueError(op)
    outputs = [finish(linear_base + i) for i in range(16)]
    assert not pending
    assert Counter(op.code for op in operations if op.code != "copy") == {
        "mul": 64, "add": 48,
    }
    return ea.SSAProgram(operations, outputs)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seed", type=Path, default=HERE / "frozen.ir", nargs="?")
    parser.add_argument("--staging", choices=("tree", "flat", "none"), nargs="+", default=["tree"])
    parser.add_argument("--merge", choices=("online", "balanced"), nargs="+", default=["online", "balanced"])
    parser.add_argument("--tiers", type=int, default=8)
    args = parser.parse_args()
    program, _ = ea.parse_ir_to_ssa(args.seed.read_text())
    for fixed in ("A", "B"):
        for staging in args.staging:
            for merge in args.merge:
                trace = adjoint(program, fixed, merge, staging)
                allocation, cost, exact = ea.solve_tier_exact(
                    trace, max_tier=args.tiers, time_limit=8
                )
                label = f"{args.seed.stem}_{fixed}_{staging}_{merge}_t{args.tiers}"
                if allocation:
                    ir = ea.emit_ir_from_ssa(trace, allocation)
                    assert ea.verify_and_score_ir(ir) == cost
                    (HERE / f"{label}.ir").write_text(ir)
                print(label, cost, exact, Counter(op.code for op in trace.ops), flush=True)


if __name__ == "__main__":
    main()
