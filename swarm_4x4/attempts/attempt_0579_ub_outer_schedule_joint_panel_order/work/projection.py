"""Price the classical same-address projection of the selected rectangle witness."""
from pathlib import Path
import sys

from rectangle import ea


def breakdown(program, addresses):
    costs = {}
    for op in program.ops:
        costs[op.code] = costs.get(op.code, 0) + sum(
            ea.addr_cost(addresses[src]) for src in op.srcs
        )
    costs["exit"] = sum(ea.addr_cost(addresses[src]) for src in program.outputs)
    return costs


def project(program):
    pure = set(range(32))
    projected = []
    for op in program.ops:
        if op.code == "copy" and op.srcs[0] in pure:
            pure.add(op.dest)
        if op.code == "add" and all(src in pure for src in op.srcs):
            # The target operand is the first operand of both preparations.
            pure.add(op.dest)
            op = ea.SSAOp("copy", op.dest, op.srcs[:1])
        if op.code == "sub":
            op = ea.SSAOp("copy", op.dest, op.srcs[:1])
        projected.append(op)
    return ea.SSAProgram(projected, program.outputs)


def main():
    witness, baseline = map(Path, sys.argv[1:])
    for source in [baseline, witness]:
        program, addresses = ea.parse_ir_to_ssa(source.read_text())
        print(source.name, ea.verify_and_score_ir(source.read_text()), breakdown(program, addresses))
    classical = project(program)
    ir = ea.emit_ir_from_ssa(classical, addresses)
    score = ea.verify_and_score_ir(ir)
    print("same-address projection", score, breakdown(classical, addresses))
    witness.with_name(witness.stem + "-projection.ir").write_text(ir)
    optimal, score, exact = ea.solve_tier_exact(classical, time_limit=5)
    assert optimal and exact
    ir = ea.emit_ir_from_ssa(classical, optimal)
    assert ea.verify_and_score_ir(ir) == score
    print("recolored projection (tiers 1–7)", score, breakdown(classical, optimal))


if __name__ == "__main__":
    main()
