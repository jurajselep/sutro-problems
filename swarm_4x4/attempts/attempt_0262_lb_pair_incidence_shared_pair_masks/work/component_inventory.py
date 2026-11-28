"""Build a degree-two rank-only control from a small inventory of tagged components."""
from collections import Counter
from itertools import product
from pathlib import Path
import json

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp

from probe_rank_only import ranks
from replay_controls import CHARACTERS, visible

WORK = Path(__file__).resolve().parent


def templates():
    for a in CHARACTERS:
        yield "path", (a,)
    for a, b in product(CHARACTERS, repeat=2):
        if a == b:
            continue
        yield "cycle4", (a, b, a, a ^ b)
        for c in CHARACTERS:
            if c not in (a, b, a ^ b):
                yield "cycle6", (a, b, a, a ^ b, a, c)


def edges_of(kind, tags, start=0):
    n = len(tags) + (kind == "path")
    return [(start + i, start + (i + 1) % n, tag) for i, tag in enumerate(tags)]


def main():
    classes = ("path", "cycle4", "cycle6")
    columns = {}
    for kind, tags in templates():
        rr = tuple(ranks(edges_of(kind, tags)))
        key = tuple(int(c == kind) for c in classes) + rr
        columns.setdefault(key, (kind, tags))
    matrix = np.array(list(columns)).T
    floors = np.array([8, 6, 1] + [32] * 15)
    caps = np.array([8, 6, 1] + [np.inf] * 15)
    solution = milp(np.zeros(len(columns)), integrality=np.ones(len(columns)),
                    bounds=Bounds(0, 8), constraints=LinearConstraint(matrix, floors, caps),
                    options={"time_limit": 25})
    print("Unique columns", len(columns), "MILP status", solution.status, solution.message)
    if solution.x is None:
        return
    counts = np.rint(solution.x).astype(int)
    assert np.max(np.abs(solution.x - counts)) < 1e-5
    assert np.all(floors <= matrix @ counts) and np.all(matrix @ counts <= caps)
    inventory = [(kind, tags, int(n)) for (kind, tags), n in zip(columns.values(), counts) if n]
    edges = []
    stars = [[] for _ in range(46)]
    start = 0
    for kind, tags, count in inventory:
        for _ in range(count):
            edges.extend(edges_of(kind, tags, start))
            start += len(tags) + (kind == "path")
    assert start == 46 and len(edges) == 38
    measured = ranks(edges)
    assert min(measured) >= 32
    for i, j, tag in edges:
        stars[i].append(tag)
        stars[j].append(tag)
    active = [sum(any(visible(f, t) for t in s) for s in stars) for f in CHARACTERS]
    out = dict(products=38, directions=46, frequent=0, edges=edges, ranks=measured,
               active=active, component_tag_multiplicities=inventory,
               edge_tag_multiplicities=sorted(Counter(t for _, _, t in edges).items()),
               star_tag_multiplicities=sorted(Counter(tuple(sorted(s)) for s in stars).items()))
    (WORK / "fresh_rank_only_counterexample.json").write_text(json.dumps(out, indent=2) + "\n")
    print("Ranks", measured, "active nullity", sum(active) - sum(measured))
    print("Component inventory", inventory)


if __name__ == "__main__":
    main()
