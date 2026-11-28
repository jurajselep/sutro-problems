"""Seeded paired rank bounds, with the same history generator as attempt 350."""
from collections import Counter
from functools import lru_cache
import json
import random
import sys
from paired import ANCHORS, OLDER, OUTPUTS, edges, exterior, reduce
sys.path.insert(0, str(OLDER))
from sample import saturated_173

@lru_cache(maxsize=16384)
def vector(pair):
    return exterior(*pair)

def basis_of(vectors):
    basis = {}
    for x in vectors:
        x = reduce(x,basis)
        if x:
            basis[x.bit_length()] = x
    return basis

def quotient(basis):
    extension = basis.copy()
    for x in OUTPUTS:
        x = reduce(x, extension)
        if x:
            extension[x.bit_length()] = x
    return len(extension)-len(basis)

def thresholds(ops,masks,mode):
    possible = edges(ops,masks,mode)
    bases = []
    for index in (0,1):
        byprice = {}
        for pair,tiers,_ in possible:
            price = tiers[index]
            byprice[pair] = min(byprice.get(pair,3),price)
        bases.append(tuple(quotient(basis_of(vector(p) for p,c in byprice.items() if c <= price))
                           for price in (0,1,2)))
    return bases

def examples(n):
    rng = random.Random(412)
    for i in range(n):
        _, ops = saturated_173(rng)
        m = {a: 1 << (a-1) for a in range(1,33)}
        touched = 0
        masks = [0, 0]
        for op,dst,*src in ops:
            if op == "cancel":
                masks[src[0]] = (rng.getrandbits(32)|rng.getrandbits(32)) & touched
                m[dst] = masks[src[0]]
            elif op == "add":
                touched |= m[src[0]] | m[src[1]]
                m[dst] = m[src[0]] ^ m[src[1]]
            else:
                m[dst] = m[src[0]]
        yield f"fresh-{i}", dict(row=[0,47,31,28,11,2,192,37,37,12,37,20,10,2],
                                 distinct=48,ops=ops,masks=masks)

if __name__ == '__main__':
    dist = Counter()
    survivors = []
    prior = [(p.stem, json.loads(p.read_text()))
             for p in [*sorted(ANCHORS.glob('anchor-*.json')), OLDER/'row-173-pair-OPTIMAL-0.json']]
    for label,data in [*prior,*examples(int(sys.argv[1]))]:
        if any(op[0]=="cancel" for op in data['ops']) and 'masks' not in data:
            print(label, 'missing masks')
            continue
        budgets = data['row'][4], data['row'][10]-31
        ranks = {mode:thresholds(data['ops'],data.get('masks',[]),mode)
                 for mode in ("all","no-slow","zero")}
        deficits = tuple(max(sum(r[:2])-b if r[2] == 0 else 100+r[2]
                             for r,b in zip(result,budgets)) for result in ranks.values())
        dist[deficits] += 1
        if not label.startswith("fresh-"):
            print(label, budgets, ranks, deficits)
        if deficits[0] <= 0:
            survivors.append(dict(label=label, deficits=deficits, **data))
    print("deficits all/no-slow/zero",sorted(dist.items()))
    from pathlib import Path
    Path("work/quotient-survivors.json").write_text(json.dumps(survivors)+"\n")
