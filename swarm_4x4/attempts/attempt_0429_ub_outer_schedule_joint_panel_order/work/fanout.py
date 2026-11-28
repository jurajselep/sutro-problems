"""Price aggregates shared by three or four opposite-direction consumers."""
from collections import Counter
from itertools import combinations, product
import json

from audit import integer_floor
from probe import Anchor, WORK, eligible, score


def supports(anchor):
    for k, axis, (y, z), width in product(
        range(4), range(2), list(combinations(range(4), 2)), (3, 4)
    ):
        def at(a, b):
            return anchor.products[a, k, b] if axis == 0 else anchor.products[b, k, a]
        for lines in combinations(range(4), width):
            for direction in product((0, 1), repeat=width):
                if all(d == direction[0] for d in direction):
                    continue
                pairs = tuple((at(a, z), at(a, y)) if d else (at(a, y), at(a, z))
                              for a, d in zip(lines, direction, strict=True))
                yield pairs


def main():
    anchor = Anchor((WORK/"control.ir").read_text())
    seen = set()
    counts = Counter()
    minimum = {}
    best = {}
    for pairs in supports(anchor):
        # Prefer a correction at the first legal join, with a final-add fallback.
        modes = tuple(next((m for m in ("sibling", "final")
                            if eligible(anchor, (pair,), m)), None) for pair in pairs)
        if None in modes:
            continue
        for prep in ("latest", "capture"):
            pg = anchor.build(pairs, modes, prep, "live")
            key = tuple(pg.ops), pg.outputs
            if key in seen:
                continue
            seen.add(key)
            width = len(pairs)
            floor = integer_floor(pg)
            row = dict(pairs=pairs, decode=modes, prep=prep, route="live", floor=floor)
            counts[width] += 1
            minimum[width] = min(floor, minimum.get(width, float("inf")))
            if floor < best.get(width, float("inf")):
                cost, exact, ir, peak = score(pg, 2.0)
                row.update(cost=cost, optimal=exact, peak=peak)
                if ir is not None and cost < best.get(width, float("inf")):
                    best[width] = cost
                    (WORK/f"fanout{width}_best.ir").write_text(ir)
                    (WORK/f"fanout{width}_best.json").write_text(json.dumps(row)+"\n")
            print(json.dumps(row), flush=True)
    print("summary", "counts", counts, "min floor", minimum, "best", best, flush=True)


if __name__ == "__main__":
    main()
