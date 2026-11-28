"""Classify identity replays and price timeouts in the sparse block tests."""
from collections import Counter
import json

from block import TileProbe, WORK
from block_bounds import integer_floor


def main():
    probe = TileProbe(WORK / "control.ir")
    for path in sorted(WORK.glob("sparse-*.log")):
        counts = Counter()
        costs = []
        floors = []
        best = None
        for line in path.read_text().splitlines():
            if not line.startswith("{"):
                continue
            row = json.loads(line)
            changed = row.get("changed")
            if changed is None or not row["exact"]:
                pg = probe.build(
                    row["fixed"], tuple(row["ids"]), (row["line"],), row["route"],
                    contracted=tuple(row["contracted"]), omit=tuple(row["omit"]),
                )
                changed = pg != probe.base
            if not changed:
                counts["identity"] += 1
            elif row["exact"]:
                counts["exact"] += 1
                costs.append(row["cost"])
                if best is None or row["cost"] < best["cost"]:
                    best = row
            else:
                counts["timed"] += 1
                floor = integer_floor(pg)
                floors.append(floor)
                print(path.stem, "bound", floor, row)
        print(path.stem, dict(counts), "changed range", min(costs, default=None),
              max(costs, default=None), "floor", min(floors, default=None), "best", best)


if __name__ == "__main__":
    main()
