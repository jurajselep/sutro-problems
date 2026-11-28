"""Screen opposite-direction rectangles with independently placed corrections."""
from collections import Counter
from itertools import permutations, product
import json
import sys

from audit import integer_floor
from probe import Anchor, WORK, eligible, score


def main():
    anchor = Anchor((WORK/"control.ir").read_text())
    compact = "--compact" in sys.argv
    label = "asymmetric_compact" if compact else "asymmetric"
    preps = ("latest",) if compact else ("latest", "donor", "capture")
    routes = ("live",) if compact else ("live", "home")
    # Anchor an exact witness from the symmetric sweep before pricing.
    incumbent = json.loads((WORK/"opposed_best.json").read_text())
    best = incumbent["cost"]
    (WORK/(label+"_start.json")).write_text(json.dumps(incumbent)+"\n")
    counts = Counter()
    floors = Counter()
    seen = set()
    for pairs in anchor.rectangles([3, 2, 1, 0]):
        for mode, prep, route in product(
            permutations(("product", "first", "sibling", "final"), 2),
            preps,
            routes,
        ):
            if not eligible(anchor, pairs, mode):
                continue
            pg = anchor.build(pairs, mode, prep, route)
            key = tuple(pg.ops), pg.outputs
            if key in seen:
                continue
            seen.add(key)
            row = dict(pairs=pairs, decode=mode, prep=prep, route=route)
            floor = integer_floor(pg)
            floors[floor] += 1
            row["floor"] = floor
            if floor >= best:
                counts["priced"] += 1
            else:
                cost, optimal, ir, peak = score(pg, 2.0)
                row.update(cost=cost, optimal=optimal, peak=peak)
                counts["exact" if optimal else "unresolved"] += 1
                if ir is not None and cost < best:
                    best = cost
                    (WORK/(label+"_best.ir")).write_text(ir)
                    (WORK/(label+"_best.json")).write_text(json.dumps(row)+"\n")
            print(json.dumps(row), flush=True)
    print("summary", counts, "best", best, "floor distribution", sorted(floors.items()), flush=True)


if __name__ == "__main__":
    main()
