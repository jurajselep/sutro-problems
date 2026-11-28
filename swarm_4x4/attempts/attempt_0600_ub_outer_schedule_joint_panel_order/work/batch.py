"""Test the same basis change when the transformed products share a short batch."""
import argparse
from itertools import combinations, permutations, product
import json
from pathlib import Path

from cyclic import WORK, ea, rewrite, integer_floor


def cases(base, rows, cols, support):
    semantics = ea.decompile_semantics(base)
    selected = []
    for slot, op in enumerate(base.ops):
        if op.code != "mul":
            continue
        _, index, mask = semantics[op.dest]
        row, col = divmod(index, 4)
        k = mask.bit_length() - 1
        if row in rows and col in cols and k in support:
            selected.append((slot, row, col, k))
    selected_values = {base.ops[slot].dest for slot, _, _, _ in selected}
    first = selected[0][0]
    use = min(slot for slot, op in enumerate(base.ops)
              if selected_values.intersection(op.srcs))
    for cut in sorted({first, (first + use) // 2, use}):
        orders = {tuple(x[0] for x in sorted(selected, key=key)) for key in (
            lambda x: (x[3], x[1], x[2]),
            lambda x: (x[1], x[3], x[2]),
            lambda x: (x[2], x[3], x[1]),
        )}
        for slots in sorted(orders):
            yield cut, slots


def run(anchors, full_width, name):
    best = float("inf")
    seen = set()
    for anchor in anchors:
        base, _ = ea.parse_ir_to_ssa(anchor.read_text())
        groups = [(i,) for i in range(4)] + list(combinations(range(4), 2))
        support = (1, 2, 3)
        rectangles = ([(g, tuple(range(4))) for g in groups] +
                      [(tuple(range(4)), g) for g in groups] if full_width else
                      product(groups, repeat=2))
        for rows, cols in rectangles:
            for cut, slots in cases(base, rows, cols, support):
                for order in permutations(range(3)):
                    pg = rewrite(base, rows, cols, support, order, (cut, slots))
                    signature = (tuple(pg.ops), pg.outputs)
                    if signature in seen:
                        continue
                    seen.add(signature)
                    floor = integer_floor(pg)
                    record = {"case": [anchor.name, rows, cols, support, order, cut, slots],
                              "floor": floor}
                    if floor <= best:
                        peak = ea.extract_liveness_and_cliques(pg)[-1]
                        tiers = max(7, ea.addr_cost(peak))
                        ea.TIER_CAPS_8 = tuple(2*t-1 for t in range(1, tiers+1))
                        mapping, cost, exact = ea.solve_tier_exact(
                            pg, max_tier=tiers, time_limit=2,
                        )
                        record.update(cost=cost, exact=exact, peak=peak)
                        if mapping and cost < best:
                            ir = ea.emit_ir_from_ssa(pg, mapping)
                            assert ea.verify_and_score_ir(ir) == cost
                            best = cost
                            (WORK / (name + "-best.ir")).write_text(ir)
                            (WORK / (name + "-best.json")).write_text(json.dumps(record) + "\n")
                    print(json.dumps(record), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("anchors", nargs="+", type=Path)
    parser.add_argument("--full-width", action="store_true")
    parser.add_argument("--name", default="batch")
    args = parser.parse_args()
    run(args.anchors, args.full_width, args.name)
