"""Use one row-major exit chronology and nested read counters in all four tiers."""
from itertools import combinations
import json
from pathlib import Path

from z3 import Implies, Int, Solver, sat

from shaped_footprint import rank_floor


def check(row):
    c, _, _, n4, m4, q4, _, _, _, e4, r9, r16, r25, _ = row["counter_tuple"]
    m9 = row["witness"]["m9"]
    solver = Solver()
    prior = None
    for tier, slots, e, upper in [(4,4,e4,n4+m4+q4+e4), (9,9,7,r9),
                                  (16,16,0,r16), (25,16,0,r25)]:
        cheap = set(range(16-slots,16))
        linear = [Int(f"linear_{tier}_{i}") for i in range(18)]
        quad = [Int(f"quad_{tier}_{i}") for i in range(18)]
        solver.add(linear[0] == 0, quad[0] == 0, linear[-1]+quad[-1]+e == upper)
        if tier == 4:
            solver.add(linear[-1] == n4+m4, quad[-1] == q4)
        if tier == 9:
            solver.add(linear[-1] >= m9+23-c)
        for i in range(17):
            solver.add(linear[i+1] >= linear[i], quad[i+1] >= quad[i])
            if prior:
                previous_linear, previous_quad = prior
                solver.add(linear[i+1]-linear[i] <= previous_linear[i+1]-previous_linear[i],
                           quad[i+1]-quad[i] <= previous_quad[i+1]-previous_quad[i])
        for lo,hi in combinations(range(18),2):
            targets = tuple(sorted(set(range(lo,min(hi,16))) | {k for k in cheap if k < lo}))
            if lo == 0:
                solver.add(linear[hi] >= max(0,rank_floor(targets,0)-tier))
            else:
                for q in range(q4+1):
                    cap = tier+q
                    required = rank_floor(targets,cap)-cap
                    if required > 0:
                        solver.add(Implies(quad[hi]-quad[lo] == q,
                                           linear[hi]-linear[lo] >= required))
        prior = linear,quad
    return solver.check() == sat


source = Path(__file__).with_name("join_integer.log")
rows, _ = json.JSONDecoder().raw_decode(source.read_text())
for row in rows:
    if row["joined"]:
        print(row["index"],check(row))
