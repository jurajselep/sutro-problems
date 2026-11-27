"""Transpose one input and the output of a classical 4x4 multiplication trace."""

import argparse
from pathlib import Path
import sys


def tools_for(root):
    sys.path.insert(0, str(root))
    sys.path.insert(
        0, str(next((root / "swarm_4x4/attempts").glob("attempt_0009*/work")))
    )
    import exact_alloc

    return exact_alloc


def adjoint(ea, program, target, split):
    # dA = Z B^T, dB = A^T Z; the derivatives are exactly 4x4 matmuls.
    semantic = ea.decompile_semantics(program)
    ends = {v: i for i, v in enumerate(program.outputs)}
    fixed = "B" if target == "A" else "A"
    ops = []
    grads = {}
    fixed_alias = {}
    z_alias = {}

    def addop(code, *xs):
        dest = 32 + len(ops)
        ops.append(ea.SSAOp(code, dest, tuple(xs)))
        return dest

    def accumulate(src, value):
        grads[src] = value if src not in grads else addop("add", grads[src], value)

    for cell, dest in enumerate(program.outputs):
        grads[dest] = cell if target == "A" else 16 + cell
    for op in reversed(program.ops):
        sem = semantic[op.dest]
        if op.code == "mul":
            l, r = op.srcs
            fixed_val, target_val = (l, r) if semantic[l][0] == fixed else (r, l)
            _, i, j = semantic[fixed_val]
            fixed_input = j * 4 + i + (16 if target == "A" else 0)
            z = grads[op.dest]
            if split in ("fixed", "both") and fixed_val >= 32:
                if fixed_val not in fixed_alias:
                    fixed_alias[fixed_val] = addop("copy", fixed_input)
                fixed_input = fixed_alias[fixed_val]
            accumulate(target_val, addop("mul", fixed_input, z))
        elif op.code == "add":
            z = grads[op.dest]
            for s in op.srcs:
                if split in ("z", "both") and semantic[s][2].bit_count() > 1:
                    z_alias[s] = addop("copy", z)
                    grads[s] = z_alias[s]
                else:
                    grads[s] = z
        elif op.code == "copy":
            if sem[0] == fixed:
                continue
            if sem[0] == "C":
                grads[op.srcs[0]] = grads[op.dest]
            elif op.dest in grads:
                accumulate(op.srcs[0], grads[op.dest])
        else:
            raise ValueError(op.code)
    result = ea.canonicalize_ssa(
        ea.SSAProgram(
            ops, tuple(grads[(0 if target == "A" else 16) + i] for i in range(16))
        )
    )
    ea.decompile_semantics(result)
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("root", type=Path)
    p.add_argument("seed", type=Path)
    p.add_argument("out", type=Path)
    p.add_argument("--target", choices=("A", "B"), default="A")
    p.add_argument("--split", choices=("none", "fixed", "z", "both"), default="both")
    args = p.parse_args()
    ea = tools_for(args.root.resolve())
    s, _ = ea.parse_ir_to_ssa(args.seed.read_text())
    program = adjoint(ea, s, args.target, args.split)
    a, c, opt = ea.solve_tier_exact(program, max_tier=7, time_limit=8)
    out = ea.emit_ir_from_ssa(program, a)
    assert ea.verify_and_score_ir(out) == c
    args.out.write_text(out)
    print(
        "score",
        c,
        "optimal",
        opt,
        "ops",
        len(program.ops),
        "copies",
        sum(x.code == "copy" for x in program.ops),
    )


if __name__ == "__main__":
    main()
