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
    reads.extend((pc,a,last.get(a,-1),v,op) for a,v in zip(sources,vals))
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
assert sum(1+isqrt(a-1) for _,a,_,_,_ in reads)+sum(1+isqrt(a-1) for a in outputs)==665


cuts = sorted(last[a]+1 for a in outputs)
for cap in (4,9,16,25):
    scores = []
    for (i,a),(j,b) in combinations(enumerate(cuts,1),2):
        local_muls = local_quads = repeated_muls = local_linears = original_repeats = 0
        for lo, hi in ((0,a),(a,b),(b,len(ops))):
            seen, original = set(), set()
            for pc,addr,birth,val,op in reads:
                if not lo <= pc < hi or addr <= cap:
                    continue
                if birth >= lo:
                    local_muls += op == 'mul'
                    local_linears += not val[1]
                    local_quads += bool(val[1])
                elif op == 'mul' and val[0] in seen:
                    repeated_muls += 1
                if birth == -1:
                    original_repeats += addr in original
                    original.add(addr)
                if birth < lo and not val[1]:
                    seen.add(val[0])
        scores.append((local_linears+original_repeats,local_quads,local_muls,repeated_muls,i,j))
    print(cap,len(scores),"linear loss, quadratic loss, local mul, repeated mul, cuts",
          max((s for s in scores if s[-1]<16),key=lambda s:sum(s[:2])),
          next(s for s in scores if s[-2:]==(3,11)))
