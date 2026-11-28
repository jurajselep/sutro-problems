"""Cross-check prefix packing against direct subset enumeration."""
from itertools import combinations
from random import Random
from probe import packing

rng=Random(660)
bound=packing()
for iteration in range(400):
    intervals=[]
    for _ in range(rng.randint(1,11)):
        birth=rng.randrange(7)
        death=rng.randint(birth,7)
        intervals.append((birth,death,rng.randint(1,7)))
    masks=[sum(1<<g for g in range(a,b+1)) for a,b,_ in intervals]
    weights=[r for _,_,r in intervals]
    width=max(sum(bool(m&(1<<g)) for m in masks) for g in range(8))
    total=sum(weights)
    exact=total
    for capacity in (1,4,9):
        if capacity>=width:break
        packed=0
        for subset in range(1<<len(masks)):
            selected=[i for i in range(len(masks)) if subset&(1<<i)]
            if all(sum(bool(masks[i]&(1<<g)) for i in selected)<=capacity for g in range(8)):
                packed=max(packed,sum(weights[i] for i in selected))
        exact+=total-packed
    assert bound(intervals)==exact,(intervals,bound(intervals),exact)
print('400 exact integer prefix bounds agree with direct subset enumeration')
