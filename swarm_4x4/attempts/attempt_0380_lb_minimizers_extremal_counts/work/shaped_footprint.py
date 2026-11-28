"""Try freely timed read splits with concrete output shapes and cheap exit masks."""
from functools import cache
from itertools import combinations
import json
from pathlib import Path

from z3 import Implies, Int, Solver, sat


@cache
def rank_floor(targets, slots):
    best = 32
    for rows in range(16):
        for cols in range(16):
            covered = sum(bool(rows & (1 << (k // 4))) and bool(cols & (1 << (k % 4)))
                          for k in targets)
            missed = len(targets) - covered
            if missed <= slots:
                best = min(best, 4*(rows.bit_count()+cols.bit_count()) + missed)
    return best


def check(linear_budget, quad_budget, cheap):
    solver = Solver()
    linear = [Int(f"linear_{i}") for i in range(18)]
    quad = [Int(f"quad_{i}") for i in range(18)]
    for counter, budget in ((linear,linear_budget),(quad,quad_budget)):
        solver.add(counter[0] == 0, counter[-1] == budget)
        solver.add(*(a <= b for a,b in zip(counter,counter[1:])))
    for lo,hi in combinations(range(18),2):
        targets = tuple(sorted(set(range(lo,min(hi,16))) | {k for k in cheap if k < lo}))
        if lo == 0:
            solver.add(linear[hi] >= max(0,rank_floor(targets,0)-4))
        else:
            for q in range(quad_budget+1):
                slots = 4+q
                required = rank_floor(targets,slots)-slots
                if required > 0:
                    solver.add(Implies(quad[hi]-quad[lo] == q,linear[hi]-linear[lo] >= required))
    if solver.check() == sat:
        model = solver.model()
        return [model[x].as_long() for x in linear], [model[x].as_long() for x in quad]


if __name__ == "__main__":
    source = Path(__file__).with_name("join_integer.log")
    rows, _ = json.JSONDecoder().raw_decode(source.read_text())
    for row in rows:
        if not row["joined"]:
            continue
        _, _, _, n4, m4, q4, _, _, _, e4, *_ = row["counter_tuple"]
        k = 16-e4
        for cheap in (range(k),range(16-k,16),range(0,4*k,4),range(16-4*k,16,4)):
            solution = check(n4+m4,q4,tuple(cheap))
            if solution:
                print(row["index"],list(cheap),*solution)
                break
        else:
            print(row["index"],"no tested row-major witness")
