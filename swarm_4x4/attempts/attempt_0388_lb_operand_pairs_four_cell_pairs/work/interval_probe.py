"""Minimum broken consecutive-use gaps in a fixed product order."""
from collections import defaultdict
import json
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp


def read_trace(path):
    lines = path.read_text().splitlines()
    memory = {int(a): 1 << i for i, a in enumerate(lines[0].split(","))}
    for line in lines[1:]:
        fields = line.split()
        if len(fields) != 2:
            continue
        op, args = fields
        dst, *sources = map(int, args.split(","))
        values = [memory[a] for a in sources]
        if op == "mul":
            yield list(zip(values, sources))
            memory[dst] = 0
        elif op == "copy":
            memory[dst] = values[0]
        else:
            memory[dst] = values[0] ^ values[1]


def probe(demands, capacity=4, certificate=None):
    uses = defaultdict(list)
    for t, row in enumerate(demands):
        for value in row:
            uses[value].append(t)
    gaps = [(v, i, j) for v, ts in uses.items() for i, j in zip(ts, ts[1:])]
    cuts = np.array([[i < t < j for _, i, j in gaps] for t in range(len(demands))], dtype=int)
    spare = np.array([capacity - len(row) for row in demands])
    excess = np.maximum(0, cuts.sum(axis=1) - spare)
    result = milp(np.ones(len(gaps)), integrality=np.ones(len(gaps)),
                  bounds=Bounds(0, 1), constraints=LinearConstraint(cuts, excess, np.inf))
    assert result.success, result.message
    broken = np.rint(result.x).astype(int)
    assert np.all(cuts @ broken >= excess)
    # Integral cut packing dual. Every selected witness cut shares no gap.
    dual = milp(-excess, integrality=np.ones(len(demands)), bounds=Bounds(0, 1),
                constraints=LinearConstraint(cuts.T, 0, 1))
    assert dual.success, dual.message
    selected = np.rint(dual.x).astype(int)
    assert np.all(cuts.T @ selected <= 1)
    assert int(excess @ selected) <= int(broken.sum())
    if certificate is not None:
        proof = {
            "capacity": capacity,
            "breaks": [gap for gap, removed in zip(gaps, broken) if removed],
            "cuts": [
                {"product_index": t, "mandatory": sorted(demands[t]),
                 "crossing_gaps": [gap for gap, covers in zip(gaps, cuts[t]) if covers],
                 "deficit": int(excess[t])}
                for t in range(len(demands)) if selected[t] and excess[t]
            ],
        }
        certificate.write_text(json.dumps(proof, indent=2) + "\n")
    # Earlier disjoint-window certificate uses the hull of every active gap.
    windows = []
    for t in np.flatnonzero(excess):
        active = [gap for gap, covers in zip(gaps, cuts[t]) if covers]
        windows.append((min(i for _, i, _ in active), max(j for _, _, j in active), excess[t]))
    best = [0] * (len(demands) + 1)
    for t in range(len(demands)):
        best[t + 1] = max([best[t]] + [best[i + 1] + charge for i, j, charge in windows if j == t])
    return dict(gaps=len(gaps), peak=int(max(cuts.sum(axis=1) + capacity - spare)),
                exact_breaks=int(broken.sum()), disjoint_full_hulls=int(best[-1]),
                gap_disjoint_dual=int(excess @ selected))


if __name__ == "__main__":
    trace = list(read_trace(Path("candidate/best_4x4.ir")))
    cases = {
        "physical cheap": [{v for v, a in row if a <= 4} for row in trace],
        "hypothetical all cheap": [{v for v, _ in row} for row in trace],
        "overlapping hull example": [
            set("ab"), set("cw"), set("xy"), set("ad"), set("bc"),
            set("ef"), set("uv"), set("de"), set("fr")
        ],
    }
    for label, demands in cases.items():
        target = Path("work/all_cheap_certificate.json") if label == "hypothetical all cheap" else None
        print(label, probe(demands, certificate=target), flush=True)
