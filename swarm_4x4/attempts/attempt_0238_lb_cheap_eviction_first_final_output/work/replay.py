"""Replay exact import identities at every pair of incumbent permanent writes."""
from collections import Counter
from itertools import combinations
from math import isqrt
from pathlib import Path

path = Path(__file__).resolve().parents[1] / 'candidate' / 'best_4x4.ir'
lines = path.read_text().splitlines()
inputs = list(map(int,lines[0].split(',')))
outputs = list(map(int,lines[-1].split(',')))
ops = [(op, *map(int,args.split(','))) for op,args in map(str.split,lines[1:-1])]
memory={a: (frozenset([i]),frozenset()) for i,a in enumerate(inputs)}
initial = memory.copy()
states=[initial]
reads=[]
last={}
for pc,(op,dst,*sources) in enumerate(ops):
    vals=[memory[a] for a in sources]
    reads.extend((pc,a,last.get(a,-1),v) for a,v in zip(sources,vals))
    if op=='mul':
        l,r=(v[0] for v in vals)
        assert not any(v[1] for v in vals)
        terms=set()
        for i in l:
            for j in r:
                if i!=j:
                    terms.symmetric_difference_update({tuple(sorted((i,j)))})
        value=(frozenset(),frozenset(terms))
    elif op in ('add','sub'):
        value=tuple(x ^ y for x,y in zip(*vals))
    else:
        assert op=='copy'
        value=vals[0]
    memory[dst]=value
    last[dst]=pc
    states.append(memory.copy())

for i,a in enumerate(outputs):
    r,c=divmod(i,4)
    assert memory[a] == (frozenset(),frozenset((4*r+k,16+4*k+c) for k in range(4)))
assert sum(1+isqrt(a-1) for _,a,_,_ in reads)+sum(1+isqrt(a-1) for a in outputs)==665

def inv(lo,hi,cap):
    hits=[(origin,v) for pc,a,origin,v in reads if a>cap and lo<=pc<hi]
    imports=[v for origin,v in hits if origin<lo]
    scratch=[v for a,v in states[lo].items() if 1<=a<=cap]
    h=len(set(scratch)|{v for v in imports if v[1]})
    w=len({v[0] for v in imports if not v[1]})
    return len(hits),len(imports),h,w

def pfx(hi,cap):
    return len({v[0] for pc,a,origin,v in reads if pc<hi and a>cap and origin==-1})

cuts=sorted(last[a]+1 for a in outputs)
for cap in (4,9,16,25):
    records=[]
    for (i,a),(j,b) in combinations(enumerate(cuts,1),2):
        m=inv(a,b,cap)
        e=inv(b,len(ops),cap)
        raw=sum(a0>cap for _,a0,_,_ in reads)
        exact=cap+pfx(a,cap)+sum(m[2:])+sum(e[2:])
        discount=3*cap+raw-exact
        records.append((discount,i,j,3*cap+raw,exact))
        assert discount>=0
    print('cap',cap,'pairs',len(records),'largest_discount',max(records),
          'cuts_3_11',next(x for x in records if x[1:3]==(3,11)))
