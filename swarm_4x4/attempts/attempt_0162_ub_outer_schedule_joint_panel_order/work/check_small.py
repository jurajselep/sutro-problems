"""Check complete DP windows against independent order and tier enumeration."""
from collections import Counter
from itertools import permutations, product
from pathlib import Path
from random import Random
import subprocess
from types import SimpleNamespace

from search import WORK, ea, query


def brute(pg, tiers, flexible, left, right, radius):
    assignment = dict(enumerate(tiers))
    domains = [range(max(1, tiers[v]-radius), min(7, tiers[v]+radius)+1) for v in flexible]
    best = float('inf')
    for middle in permutations(range(left,right)):
        produced = set(range(32+left))
        for k in middle:
            op = pg.ops[k]
            if not produced.issuperset(op.srcs):
                break
            produced.add(op.dest)
        else:
            order = list(range(left)) + list(middle) + list(range(right,len(pg.ops)))
            q = ea.canonicalize_ssa(ea.SSAProgram([pg.ops[k] for k in order],pg.outputs))
            _, _, _, reads, cliques, _ = ea.extract_liveness_and_cliques(q)
            prior_values = list(range(32)) + [pg.ops[k].dest for k in order]
            for chosen in product(*domains):
                assignment.update(zip(flexible,chosen,strict=True))
                tiers_by_id = [assignment[v] for v in prior_values]
                charge = sum(w*t for w,t in zip(reads,tiers_by_id,strict=True))
                if charge >= best:
                    continue
                profiles = (Counter(tiers_by_id[v] for v in clique) for clique in cliques)
                if all(all(c <= 2*t-1 for t,c in counts.items()) for counts in profiles):
                    best = charge
    return best


def main():
    raw = Path(WORK/'frozen.ir').read_text()
    q, at = ea.parse_ir_to_ssa(raw)
    tiers = [ea.addr_cost(at[v]) for v in range(len(at))]
    info = ea.extract_liveness_and_cliques(q)
    _, b, e, _, _, _ = info
    rng = Random(162)
    args = SimpleNamespace(radius=1, slack=0, limit=100000, retain=1, band=10,
                           forced={}, marked=set())
    base = ea.verify_and_score_ir(raw)
    with subprocess.Popen([WORK/'frontier'], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          text=True) as solver:
        for left in (0, 10, 38, 74, 80, 94, 108, 120, 126, 132):
            right = left+5
            ingress = [v for v in range(len(tiers)) if b[v] <= left < e[v]]
            flexible = sorted(rng.sample(ingress, 2) + rng.sample(list(range(left+32,right+32)), 2))
            paths, stats = query(solver,q,info,tiers,left,right,set(flexible),range(left,right),args)
            assert stats[2] == 0 and paths
            score = base + paths[0][2]
            reference = brute(q, tiers, flexible, left, right, args.radius)
            assert score == reference, (left, flexible, score, reference)
            print(left, right, score, stats, flush=True)


if __name__ == '__main__':
    main()
