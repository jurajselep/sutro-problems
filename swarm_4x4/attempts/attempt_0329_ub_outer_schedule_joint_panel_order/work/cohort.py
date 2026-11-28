"""Unlock connected cohorts around fixed add slots, retaining all trees."""
from collections import Counter, defaultdict
from itertools import combinations
import random
import time

from flow import parser, solve
from pilot import WORK, ea


def main():
    panel = tuple(range(16))
    path = WORK/"control.ir"
    pg, _ = ea.parse_ir_to_ssa(path.read_text())
    sem = ea.decompile_semantics(pg)
    cuts = defaultdict(list)
    g = 0
    for op in pg.ops:
        if op.code == "add":
            cuts[sem[op.dest][1]].append(g)
        else:
            g += 1
    edges = {tuple((a,b)) for a,b in combinations(panel,2)
             if any(0 < abs(x-y) <= 2 for x in cuts[a] for y in cuts[b])}
    domains = sorted(edges)
    triples = [group for group in combinations(panel,3)
               if sum(pair in edges for pair in combinations(group,2)) >= 2]
    random.Random(329).shuffle(triples)
    domains += triples
    deadline = time.monotonic() + 90
    count = Counter()
    for group in domains:
        if time.monotonic() > deadline:
            break
        opts = parser().parse_args([
            "--panel", ",".join(map(str,panel)), "--band", "2", "--tight",
            "--movable", ",".join(map(str,group)), "--relax", "--min-cost",
            "--target", "999", "--seconds", "5",
            "--output", str(WORK/"cohort-best.ir")])
        print("cohort", group, flush=True)
        stat, objective = solve(opts)
        count[("LP",len(group),stat)] += 1
        if stat != 0:
            continue
        floor, scale = objective
        if floor > 664 * scale:
            count[("certificate",len(group))] += 1
            continue
        opts.relax = opts.min_cost = False
        opts.highs = True
        opts.target = 664
        result, score = solve(opts)
        count[("MIP",len(group),result)] += 1
        if result == "witness":
            break
    print("totals",len(edges),len(triples),count,flush=True)


if __name__ == "__main__":
    main()
