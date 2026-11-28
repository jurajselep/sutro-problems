"""Finish the symmetric rectangle coverage by pricing unresolved fixed traces."""
import json

from audit import build, integer_floor
from probe import Anchor, WORK, eligible, score
from itertools import product


def main():
    anchor = Anchor((WORK/"control.ir").read_text())
    best = json.loads((WORK/"opposed_best.json").read_text())["cost"]
    snapshot = (WORK/"opposed.log").read_text().splitlines()
    exact = set()
    for line in snapshot:
        if not line.startswith("{"):
            continue
        try:
            row = json.loads(line)
        except json.JSONDecodeError:
            continue
        if row["optimal"]:
            assert row["cost"] >= best
            trace = build(anchor, row)
            exact.add((tuple(trace.ops), trace.outputs))
    print("Exact fixed traces in log snapshot", len(exact), flush=True)
    seen = set()
    floors = []
    for pairs in anchor.rectangles([3, 2, 1, 0]):
        for mode, prep, route in product(("final", "first", "sibling"),
                                         ("latest", "capture", "donor"),
                                         ("live", "home")):
            if not eligible(anchor, pairs, mode):
                continue
            trace = anchor.build(pairs, mode, prep, route)
            key = tuple(trace.ops), trace.outputs
            if key in seen:
                continue
            seen.add(key)
            if key in exact:
                continue
            floor = integer_floor(trace)
            floors.append(floor)
            record = dict(pairs=pairs, decode=mode, prep=prep, route=route, floor=floor)
            if floor < best:
                cost, optimal, ir, peak = score(trace, 3.0)
                record.update(cost=cost, optimal=optimal, peak=peak)
                if ir is not None and cost < best:
                    best = cost
                    (WORK/"close_best.ir").write_text(ir)
                    (WORK/"close_best.json").write_text(json.dumps(record)+"\n")
            print(json.dumps(record), flush=True)
    print("summary", len(seen), "exact", len(exact), "priced", len(floors),
          "floor", min(floors, default=None), "best", best, flush=True)


if __name__ == "__main__":
    main()
