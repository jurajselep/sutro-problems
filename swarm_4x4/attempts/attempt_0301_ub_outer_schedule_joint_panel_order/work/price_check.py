"""Integer replay of LP capacity prices for time-limited traces."""
import ast
import re
import sys

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

from exchange import WORK, ea, rewrite


def bound(trace):
    count, _, _, weights, cliques, peak = ea.extract_liveness_and_cliques(trace)
    tiers = (peak + 2) // 2
    scale = 1_000_000
    cost = np.asarray(weights, dtype=np.int64)[:, None] * np.arange(1, tiers + 1)
    rows, columns, caps = [], [], []
    for clique in cliques:
        for tier in range(tiers):
            cap = 2 * tier + 1
            if len(clique) <= cap:
                break
            rows.extend([len(caps)] * len(clique))
            columns.extend(v * tiers + tier for v in clique)
            caps.append(cap)
    keys = np.arange(count * tiers)
    ub = coo_matrix((np.ones(len(rows)), (rows, columns)), shape=(len(caps), len(keys))).tocsc()
    eq = coo_matrix((np.ones(len(keys)), (keys // tiers, keys)), shape=(count, len(keys))).tocsc()
    lp = linprog(cost.ravel(), A_ub=ub, b_ub=caps, A_eq=eq, b_eq=np.ones(count),
                 bounds=(0, None), method="highs")
    assert lp.success
    prices = np.rint(np.maximum(-lp.ineqlin.marginals, 0) * scale).astype(np.int64)
    # Every nonnegative price vector yields a valid Lagrangian bound.
    surcharges = np.zeros(len(keys), dtype=np.int64)
    np.add.at(surcharges, columns, prices[rows])
    numer = int((cost * scale + surcharges.reshape(count, tiers)).min(axis=1).sum())
    numer -= int(np.dot(prices, caps))
    return -(-numer // scale)


pattern = re.compile(r"^(\(\d+, \d+\)) (\[.*\]) (\d+) (\w+) (?:None|\d+) False$")
for mode in sys.argv[1:]:
    floors = []
    for row in (WORK / f"{mode}.log").read_text().splitlines():
        match = pattern.fullmatch(row)
        if match is None:
            continue
        pair, runs, lead, route = match.groups()
        trace = rewrite(ast.literal_eval(pair), ast.literal_eval(runs), lead=int(lead),
                        first_route=route, handoff=mode == "handoff")
        floor = bound(trace)
        floors.append(floor)
        print(mode, pair, runs, lead, route, floor, flush=True)
    print("summary", mode, len(floors), min(floors, default=None), flush=True)
