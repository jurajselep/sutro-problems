"""Report globally distinct schedules in the route-based exact recolor logs."""
import collections
import json
import time
from pathlib import Path

import topology as t

W = t.W


def data_for(name):
    if name in ("pairs", "wide", "full"):
        return 0
    return int(name.lstrip("abcdefghijklmnopqrstuvwxyz"))


def main():
    tests = collections.Counter()
    statuses = collections.Counter()
    seen = set()
    checked = 0
    start = time.monotonic()
    paths = [
        W/"pairs.jsonl", W/"wide.jsonl", W/"full.jsonl",
        *W.glob("pair[0-9]*.jsonl"), *W.glob("anchor[0-9]*.jsonl"), *W.glob("order[0-9]*.jsonl"),
    ]
    for path in paths:
        if not path.exists():
            continue
        layout = data_for(path.stem)
        t.DATA = json.loads((W/f"layout{layout}.json").read_text())
        for line in path.read_text().splitlines():
            try:
                row = json.loads(line)
            except json.JSONDecodeError:
                continue
            mods = {int(r): x for r, x in row["changes"].items()}
            pg = t.build(mods)
            key = (tuple(pg.ops), pg.outputs)
            seen.add(key)
            checked += 1
            tests[path.stem.rstrip("0123456789")] += 1
            statuses["sentinel"] += row["cost"] == 10**9
            statuses["strict witnesses"] += row["witness"] and row["cost"] < 667
            statuses["ties"] += row["witness"] and row["cost"] == 667
    print(f"{checked} route recolor calls, {len(seen)} globally distinct SSA schedules")
    print(dict(tests))
    print(dict(statuses))
    print(f"dedup seconds={time.monotonic()-start:.3f}")


if __name__ == "__main__":
    main()
