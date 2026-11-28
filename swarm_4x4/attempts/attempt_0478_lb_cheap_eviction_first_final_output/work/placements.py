"""Resolve placements of the old pivot and maximal total virgin occupancy."""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import json
from pathlib import Path
from probe import rows, solve

here = Path(__file__).resolve().parent


def test(profile):
    row = rows[profile["row_id"]]
    args = (row, profile["exits"], profile["pivot"], *profile["permanent"])
    keep = [solve(*args, strengthen=2, original=o) for o in (0, 1)]
    # Exact use of the maximum per-band virgin capacities compatible with
    # the proposed permanent and old-pivot reservations (Z can be zero).
    liquid = [4 - args[3], 5 - args[4]]
    checks = []
    for b in range(2):
        virgin = [None, None]
        virgin[b] = liquid[b]
        checks.append([bool(solve(*args, strengthen=k, virgin=virgin)) for k in (0, 1, 2)])
    return dict(key=list(args[1:]), row_id=profile["row_id"], old_pivot=keep, max_virgin=checks)


if __name__ == "__main__":
    profiles = json.loads((here / "witnesses.json").read_text())
    profiles = [r for r in profiles if r["baseline"]]
    with ProcessPoolExecutor(max_workers=2) as pool:
        data = list(pool.map(test, profiles, chunksize=6))
    for e in (0, 1):
        part = [r for r in data if r["key"][0] == e]
        print("high exits", e, "retained at least one old pivot case", sum(
            any(r["old_pivot"]) for r in part), "rows", len({r["row_id"] for r in part if any(r["old_pivot"])}))
        print("old pivot cases by (destination band, is surviving original):",
              sorted(Counter((r["key"][1], o) for r in part for o, w in enumerate(r["old_pivot"]) if w).items()))
        for b in range(2):
            print("max virgin band", b, [sum(r["max_virgin"][b][k] for r in part) for k in range(3)])
    (here / "placements.json").write_text(json.dumps(data) + "\n")
