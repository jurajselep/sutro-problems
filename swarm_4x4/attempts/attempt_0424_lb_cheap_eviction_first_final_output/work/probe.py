"""Search two permanent cuts with distinct, typed entering versions."""
import json
from itertools import combinations
from pathlib import Path
from functools import lru_cache

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT.parent / 'attempt_0323_lb_cheap_eviction_first_final_output/work/traces448.json'
THRESHOLDS = (4, 9, 16, 25)
DIMS = (0, 8, 12, 16, 16, 20, 20, 24, 24, 24, 28, 28, 28, 32, 32, 32, 32)
RECTS = [
    (sum(1 << (4*i+j) for i in range(4) for j in range(4)
         if (r >> i) & (c >> j) & 1), 4*(r.bit_count()+c.bit_count()))
    for r in range(16) for c in range(16)
]

@lru_cache(None)
def demand(target, q, exact):
    n = target.bit_count()
    if exact:
        return min(dim for rect, dim in RECTS if (target & ~rect).bit_count() <= q)
    return DIMS[max(0, n-q)]

def scan(inputs, events, exits):
    history = {a: (-1, False) for a in inputs}
    reads = []
    for _, dst, src, q, _ in events:
        reads.append([(a, *history[a]) for a in src])
        history[dst] = len(reads)-1, q
    birth = [history[a][0] for a in exits]
    assert len(set(birth)) == 16 and min(birth) >= 0
    cuts = [0] + sorted(b+1 for b in birth)
    boundaries = sorted(set(cuts + [len(reads)]))
    results = []
    for s in THRESHOLDS:
        budgets = ({}, {}, {}, {}, {}, {})
        raw = sum(a > s and not q for row in reads for a, _, q in row)
        for lo, hi in combinations(boundaries, 2):
            target = sum(1 << i for i,b in enumerate(birth) if lo <= b < hi)
            old = {a for a,b in zip(exits,birth) if a<=s and b<lo}
            occurrences = [(a,b,q) for row in reads[lo:hi] for a,b,q in row if b<lo]
            cheap = {a for a,_,_ in occurrences if a<=s} | old
            original_target = target | sum(1 << i for i,a in enumerate(exits) if a in old)
            old_q = len(cheap) + sum(a>s and q for a,_,q in occurrences) if lo else 0
            old_budget = old_q if lo else len(cheap)
            budgets[0][lo,hi] = max(0, min(DIMS[original_target.bit_count()-e] + e
                for e in range(min(old_q,original_target.bit_count())+1)) - old_budget)
            versions = set(occurrences)
            q_distinct = sum(q for _,_,q in versions)
            q_high_ports = sum(a>s and q for a,_,q in occurrences)
            q_low = sum(a<=s and q for a,_,q in versions)
            l_low = sum(a<=s and not q for a,_,q in versions)
            budgets[1][lo,hi] = max(0, demand(target,q_low+q_high_ports,False)-l_low)
            budgets[2][lo,hi] = max(0, demand(target,q_distinct,False)-l_low)
            budgets[3][lo,hi] = max(0, demand(target,q_distinct,True)-l_low)
            budgets[4][lo,hi] = max(0, demand(target,q_distinct,False)-l_low-q_distinct)
            budgets[5][lo,hi] = max(0, demand(target,q_distinct,True)-l_low-q_distinct)
        for tab in budgets:
            tab[len(reads),len(reads)] = 0
        pairs = list(combinations(range(1,17),2))
        def pair_cost(tab,i,j):
            a,b = cuts[i],cuts[j]
            return tab[0,a]+tab[a,b]+tab[b,boundaries[-1]]
        scores = [{(i,j):pair_cost(tab,i,j) for i,j in pairs} for tab in budgets]
        results.append((s, raw, scores))
    return results

def report(records):
    for k,s in enumerate(THRESHOLDS):
        runs = [row[k] for row in records]
        print(s, f'{len(runs)} traces', 'exclusions by variant',
              [sum(max(scores[v].values())>raw for _,raw,scores in runs) for v in range(6)])
        pairs = list(runs[0][2][-1])
        for v in range(6):
            best = max(
                (sum(scores[v][pair]>raw for _,raw,scores in runs),
                 min(scores[v][pair]-raw for _,raw,scores in runs), pair) for pair in pairs)
            print('variant', v, 'best common', best)
        print('strongest increase',max((max(scores[-1].values())-max(scores[0].values()),i)
                                      for i,(_,raw,scores) in enumerate(runs,1)))
    return records

if __name__ == '__main__':
    paths = json.loads(SOURCE.read_text())['paths']
    records = report([scan(p['inputs'],p['events'],p['exits']) for p in paths])
    out = [[[s, raw, [max((cost,*pair) for pair,cost in mode.items()) for mode in scores]]
            for s,raw,scores in row] for row in records]
    Path(__file__).with_name('pair_frontier.json').write_text(json.dumps(out,indent=2)+'\n')
