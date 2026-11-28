"""Replace selected paired classical leaves by shared quadratic corrections."""
import argparse
from collections import defaultdict
from itertools import combinations, product
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(next(HERE.parents[1].glob("attempt_0097*/work"))))
from exact_alloc import (
    SSAOp, SSAProgram, addr_cost, canonicalize_ssa, decompile_semantics,
    emit_ir_from_ssa, extract_liveness_and_cliques, parse_ir_to_ssa,
    solve_tier_exact, verify_and_score_ir,
)

BASE, PHYSICAL = parse_ir_to_ssa((HERE / "control.ir").read_text())
SEM = decompile_semantics(BASE)
_, BIRTH, END, _, _, _ = extract_liveness_and_cliques(BASE)
VERSIONS = defaultdict(list)
for value, tag in SEM.items():
    if tag[0] != "C":
        VERSIONS[tag].append(value)
LEAVES = {(SEM[op.dest][1], SEM[op.dest][2].bit_length()-1): op.dest
          for op in BASE.ops if op.code == "mul"}


def supply(tag, at, policy):
    def key(value):
        expired = END[value] <= at
        tier = addr_cost(PHYSICAL[value])
        if policy == "latest":
            return -BIRTH[value], tier
        if policy == "cheap":
            return tier, expired, -END[value]
        return expired, tier, -END[value]

    return min((value for value in VERSIONS[tag] if BIRTH[value] <= at), key=key)


def build(rows, cols, inners, anchor, decode, policy, timing="decode", sign="sum",
          moves=None, *, project=False, form_anchor=None, correction_timing=None):
    first, second = inners
    cells = [4*i+j for i, j in product(rows, cols)]
    times = {cell: sorted(BIRTH[LEAVES[cell,k]] for k in inners) for cell in cells}
    if moves:
        times = {cell: [max(0, time + moves.get(cell, 0)) for time in pair]
                 for cell, pair in times.items()}
    anchors = dict.fromkeys(cells, anchor) if isinstance(anchor, int) else anchor
    mixed_at = {cell: times[cell][anchors.get(cell, 0)] for cell in cells}
    inline = {
        "inline": (0, 1), "root": (), "row-first": (0,), "column-first": (1,)
    }[decode]
    assert not project or decode in ("inline", "root")
    root = tuple(side for side in (0, 1) if side not in inline)
    root_at = {cell: BIRTH[BASE.outputs[cell]] for cell in cells}
    scheduled = []
    replacement = {}
    next_id = 32 + len(BASE.ops)

    def add(at, code, *srcs):
        nonlocal next_id
        dest = next_id
        next_id += 1
        scheduled.append((at, SSAOp(code, dest, srcs)))
        return dest

    def correct(at, accumulated, corrections):
        if project:
            pair = add(at, "mul", *corrections)
            return add(at, "add", accumulated, pair)
        opcode = "sub" if sign == "sum" else "add"
        for correction_value in corrections:
            accumulated = add(at, opcode, accumulated, correction_value)
        return accumulated

    def correction(group, tags, side):
        mode = timing if correction_timing is None else correction_timing[side]
        if mode == "early":
            at = min(times[cell][0] for cell in group)
        elif mode == "mixed":
            at = min(mixed_at[cell] for cell in group)
        else:
            consumption = mixed_at if side in inline else root_at
            at = min(consumption[cell] for cell in group)
        if project:
            return add(at, "copy", supply(tags[1], at, policy))
        return add(at, "mul", *(supply(tag, at, policy) for tag in tags))

    row_corr = {
        i: correction([4*i+j for j in cols], (("A",i,first), ("A",i,second)), 0)
        for i in rows
    }
    col_corr = {
        j: correction([4*i+j for i in rows], (("B",first,j), ("B",second,j)), 1)
        for j in cols
    }
    corrections = {}
    for cell in cells:
        i, j = divmod(cell, 4)
        at = mixed_at[cell]
        left_at, right_at = (at, at) if form_anchor is None else (
            times[cell][form_anchor[0]], times[cell][form_anchor[1]])
        a = supply(("A",i,first), left_at, policy)
        b = supply(("A",i,second), right_at, policy)
        x = supply(("B",second,j), left_at, policy)
        y = supply(("B",first,j), right_at, policy)
        if project:
            left, right = add(left_at,"copy",a), add(right_at,"copy",y)
        elif sign == "sum":
            left, right = add(left_at,"add",a,x), add(right_at,"add",b,y)
        else:
            left, right = add(left_at,"sub",a,x), add(right_at,"sub",y,b)
        mixed = add(at,"mul",left,right)
        corrections[cell] = (row_corr[i], col_corr[j])
        if inline:
            mixed = correct(at, mixed, tuple(corrections[cell][side] for side in inline))
        preferred = min((LEAVES[cell,k] for k in inners), key=BIRTH.__getitem__)
        replacement[preferred] = mixed
        for k in inners:
            replacement.setdefault(LEAVES[cell,k], None)

    original = []
    for op in BASE.ops:
        if op.dest in replacement:
            continue
        surviving = tuple(replacement.get(src,src) for src in op.srcs)
        if None in surviving:
            assert op.code == "add"
            replacement[op.dest] = next((src for src in surviving if src is not None), None)
        else:
            original.append((BIRTH[op.dest]-0.5, SSAOp(op.code, op.dest, surviving)))
    outputs = [replacement.get(out,out) for out in BASE.outputs]
    if root:
        for cell in cells:
            values = tuple(corrections[cell][side] for side in root)
            outputs[cell] = correct(root_at[cell], outputs[cell], values)

    pending = sorted(original + scheduled, key=lambda entry: entry[0])
    program = []
    ready = set(range(32))
    while pending:
        index = next(i for i, (_, op) in enumerate(pending) if ready.issuperset(op.srcs))
        _, op = pending.pop(index)
        program.append(op)
        ready.add(op.dest)
    return canonicalize_ssa(SSAProgram(program,tuple(outputs)))


def run(extended):
    _, baseline, exact = solve_tier_exact(BASE)
    assert exact and baseline == 665
    best = float("inf")
    trials = 0
    uncertified = 0
    configurations = (
        (tuple(range(4)), cols, (0,3), anchor, "inline", "live", "decode", "sum")
        for cols, anchor in product(combinations(range(4),3), range(2))
    )
    if extended:
        configurations = (
            (rows, cols, inner, anchor, decode, policy, timing, sign)
            for rows, cols in [(tuple(range(4)), c) for c in combinations(range(4),3)]
                              + [(tuple(range(4)), tuple(range(4)))]
            for inner, anchor, decode, policy, timing, sign in product(
                combinations(range(4),2), range(2), ("inline", "root"),
                ("live", "cheap", "latest"), ("early", "mixed", "decode"), ("sum", "difference")
            )
        )
    tag = "extended" if extended else "cheap"
    for config in configurations:
        trace = build(*config)
        args = {"cutoff": best} if extended and best < float("inf") else {}
        assignment, score, exact = solve_tier_exact(trace, time_limit=0.7, **args)
        trials += 1
        if assignment is None and score < best or assignment is not None and not exact:
            uncertified += 1
        if assignment is not None and score < best:
            best = score
            ir = emit_ir_from_ssa(trace, assignment)
            assert verify_and_score_ir(ir) == score
            (HERE / f"{tag}-best.ir").write_text(ir)
            (HERE / f"{tag}-best.txt").write_text(repr(config)+"\n")
            print(f"best {trials=} {score=} {exact=} {config=}", flush=True)
        if not extended or trials % 100 == 0:
            print(f"{trials=} {best=} {score=} {exact=} {uncertified=}", flush=True)
    print(f"FINAL {trials=} {best=} {uncertified=}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--extended", action="store_true")
    run(parser.parse_args().extended)
