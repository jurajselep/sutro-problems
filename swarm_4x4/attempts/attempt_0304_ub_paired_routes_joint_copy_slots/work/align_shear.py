"""Align the two products of a singleton output shear at either original slot."""
from collections import Counter
from itertools import permutations, product
from pathlib import Path

from output_shear import certified_floor, ea, schedule, transform

WORK = Path(__file__).resolve().parent


def align(program, tags, target, donor, k, col, move, moved_first):
    lookup = {op.dest: op for op in program.ops}
    products = {c: v for v, (kind, c, mask) in tags.items()
                if kind == "C" and mask == 1 << k and lookup[v].code == "mul"}
    target_product = products[4*target+col]
    donor_product = products[4*donor+col]
    moving, anchor = ((target_product, donor_product) if move == "target"
                      else (donor_product, target_product))
    shared = next(s for s in lookup[anchor].srcs if tags[s][0] == "B")
    row = target if move == "target" else donor
    root = 4*row+k
    routed = max((v for v, tag in tags.items() if tag == tags[root] and v < anchor),
                 default=root)
    shifted = ea.SSAOp("mul", moving, (routed, shared))
    ops = []
    for op in program.ops:
        if op.dest == moving:
            continue
        if op.dest != anchor:
            ops.append(op)
        elif moved_first:
            ops.extend((shifted, op))
        else:
            ops.extend((op, shifted))
    return schedule(ops, program.outputs)


def floor(trace):
    num, den = certified_floor(trace)
    return (num + den - 1)//den


def emit(trace, name, bound):
    layout, score, optimal = ea.solve_tier_exact(trace, max_tier=8, time_limit=5)
    assert layout and optimal and score >= bound
    ir = ea.emit_ir_from_ssa(trace, layout)
    assert ea.verify_and_score_ir(ir) == score
    (WORK/name).write_text(ir)
    return score


def main():
    control, _ = ea.parse_ir_to_ssa((WORK/"control.ir").read_text())
    stats = Counter()
    seen = set()
    best = float("inf")
    best_plain = float("inf")
    min_paired_delta = float("inf")
    min_floor = float("inf")
    with (WORK/"align.tsv").open("w") as log:
        for axis, base in [("rows", control), ("cols", ea.transpose_ssa(control))]:
            tags = ea.decompile_semantics(base)
            for (target, donor), k, col, move, moved_first in product(
                    permutations(range(4), 2), range(4), range(4),
                    ("target", "donor"), (True, False)):
                label = (axis, target, donor, k, col, move, moved_first)
                aligned = align(base, tags, target, donor, k, col, move, moved_first)
                if axis == "cols":
                    plain = ea.transpose_ssa(aligned)
                else:
                    plain = aligned
                plain_floor = floor(plain)
                stats["plain"] += 1
                if plain_floor < best_plain:
                    best_plain = emit(plain, "align_plain.ir", plain_floor)
                    print("plain best", best_plain, plain_floor, label, flush=True)
                for placement, anchor in product(("subtree", "final"), ("first", "replace")):
                    trace = transform(aligned, ea.decompile_semantics(aligned),
                                      (target, donor, 1 << k, (col,)), placement, "latest", anchor)
                    if axis == "cols":
                        trace = ea.transpose_ssa(trace)
                    signature = tuple(trace.ops), trace.outputs
                    if signature in seen:
                        stats["duplicate"] += 1
                        continue
                    seen.add(signature)
                    bound = floor(trace)
                    min_floor = min(min_floor, bound)
                    min_paired_delta = min(min_paired_delta, bound-plain_floor)
                    stats["distinct"] += 1
                    stats["excluded_664"] += bound > 664
                    print(*label, placement, anchor, plain_floor, bound,
                          sep="\t", file=log, flush=True)
                    if bound >= best:
                        continue
                    best = emit(trace, "align.ir", bound)
                    paired_cost = emit(plain, "align_paired_plain.ir", plain_floor)
                    print("shear best", best, bound, "paired plain", paired_cost, label,
                          placement, anchor, dict(Counter(o.code for o in trace.ops)), flush=True)
    print("summary", dict(stats), "minimum floor", min_floor, "best", best,
          "best plain", best_plain, "minimum matched floor delta", min_paired_delta, flush=True)


if __name__ == "__main__":
    main()
