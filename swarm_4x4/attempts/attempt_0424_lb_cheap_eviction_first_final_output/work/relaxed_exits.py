"""Keep ports and destinations fixed, allow any 16 final quadratic cells as exits.

The cardinal floor admits arbitrary output-label assignment and gives every
entering quadratic version a free linear component.
"""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

from probe import DIMS, SOURCE, THRESHOLDS

def sweep(path):
    history = dict.fromkeys(path['inputs'], (-1, False))
    reads = []
    for pc, (_, dst, ports, quad, _) in enumerate(path['events']):
        reads.append([(addr, *history[addr]) for addr in ports])
        history[dst] = pc, quad
    exits = sorted(pc+1 for pc, quad in history.values() if quad and pc >= 0)
    end = len(reads)
    pairs = list(combinations(range(1,17),2))
    result = []
    for tier in THRESHOLDS:
        raw = sum(a>tier and not q for step in reads for a,_,q in step)
        edge = {}
        for lo, hi in combinations(sorted({0,end,*exits}),2):
            entry = {(a,b,q) for step in reads[lo:hi] for a,b,q in step if b<lo}
            q_count = sum(q for a,b,q in entry)
            free = sum(q or a<=tier for a,b,q in entry)
            edge[lo,hi] = [max(0,DIMS[max(0,n-q_count)]-free) for n in range(17)]
        edge[end,end] = [0]*17
        rejected = total = 0
        worst = None
        common_min = dict.fromkeys(pairs, 100)
        for schedule in combinations(exits,16):
            total += 1
            scores = []
            for a,b in pairs:
                left, mid = schedule[a-1], schedule[b-1]
                deficit = edge[0,left][a] + edge[left,mid][b-a] + edge[mid,end][16-b] - raw
                scores.append((deficit,a,b))
                common_min[a,b] = min(common_min[a,b],deficit)
            best = max(scores)
            rejected += best[0] > 0
            details = (best,schedule)
            if worst is None or details < worst:
                worst = details
        result.append(dict(tier=tier,total=total,rejected=rejected,worst=worst,
                           raw=raw,common=[(*pair,v) for pair,v in common_min.items()]))
    return result

if __name__ == '__main__':
    paths = json.loads(SOURCE.read_text())['paths']
    records = [sweep(path) for path in paths]
    for j,tier in enumerate(THRESHOLDS):
        recs = [row[j] for row in records]
        pair = max((min(rec['common'][k][2] for rec in recs),*row[:2])
                   for k,row in enumerate(recs[0]['common']))
        print(tier, 'excluded', sum(r['rejected'] for r in recs), '/', sum(r['total'] for r in recs),
              'common minimum and pair',pair,
              'weakest among optimized margins',min(r['worst'][0][0] for r in recs))
    Path(__file__).with_name('relaxed_exits.json').write_text(json.dumps(records,indent=2)+'\n')
