"""Enumerate prefix support and matching rank jointly for permanent labels."""
from collections import Counter, defaultdict
from itertools import combinations
import json
import sys
from probe import HERE, grid, label_support, profiles, test

def matching(labels):
    for size in reversed(range(len(labels) + 1)):
        for subset in combinations(labels, size):
            if len({i for i, _ in subset}) == size == len({j for _, j in subset}):
                return size

shapes = sorted({(p, label_support(labels), matching(labels))
                 for p in range(4) for labels in combinations(grid, p)})
baseline = {(r["row_id"], tuple(r["key"])) for r in
            json.loads((HERE / "support_results.json").read_text()) if r["witness"]}
counts = Counter()
rows = defaultdict(set)
for profile in profiles:
    e, _, low, mid = profile["key"]
    if (profile["row_id"], tuple(profile["key"])) not in baseline:
        continue
    for shape in shapes:
        p, _, _ = shape
        if not low + mid + e <= p:
            continue
        if test(profile, shape, span="--span" in sys.argv) is not None:
            counts[e, shape] += 1
            rows[e, shape].add(profile["row_id"])
for e in (0, 1):
    for shape in shapes:
        print(e, shape, counts[e, shape], len(rows[e, shape]))
