"""Replay the leaf sandwich on valid integer matmul programs with physical leaves."""
from collections import Counter
from pathlib import Path
from random import Random
import json
import sys

ROOT = Path(__file__).resolve().parents[4]
sys.path.insert(0, str(ROOT))
from matmul.matmul import score_4x4

def multiply(a, b):
    result = 0
    while b:
        if b & 1:
            result ^= a
        a = (a << 1) ^ (19 if a & 8 else 0)
        b >>= 1
    return result

def dot(a, b):
    return (a & b).bit_count() % 2

inv = [0] + [next(g for g in range(1, 16) if multiply(f, g) == 1) for f in range(1, 16)]
tags = [sum(((multiply(1 << b, 1 << j) >> i) & 1) << b for b in range(4))
        for i in range(4) for j in range(4)]

def canonical_form(f, i, j):
    if i >= 16 and j < 16:
        return canonical_form(f, j, i)
    if i >= 16 or j < 16 or i % 4 != (j-16)//4:
        return 0
    return (multiply(inv[f], 1 << (i//4)) >> ((j-16) % 4)) & 1

forms = [[sum(canonical_form(f, i, j) << j for j in range(32)) for i in range(32)]
         for f in range(16)]
def inverse_pair(u, v, f):
    return dot(v, sum(dot(row, u) << i for i, row in enumerate(forms[f])))

def generate(splits):
    """Replace chosen uv with (u+w)v−wv; emit IR and its actual product factors."""
    ir = [','.join(map(str, range(1, 33)))]
    rows = []
    for i in range(4):
        for j in range(4):
            output = 33 + 4*i+j
            for k in range(4):
                a, b, t = 4*i+k, 16+4*k+j, tags[4*i+j]
                if (i,j,k) in splits:
                    w = splits[i,j,k]
                    assert w != a
                    ir.extend((f'add 50,{a+1},{w+1}', f'mul 51,50,{b+1}',
                               f'mul 52,{w+1},{b+1}', 'sub 51,51,52'))
                    rows.extend((((1<<a)^(1<<w), 1<<b, t), (1<<w,1<<b,t)))
                else:
                    ir.append(f'mul 51,{a+1},{b+1}')
                    rows.append((1<<a,1<<b,t))
                ir.append(f'add {output},{output},51' if k else f'copy {output},51')
    ir.append(','.join(map(str,range(33,49))))
    return '\n'.join(ir), rows

def check(splits):
    ir,rows=generate(splits)
    cost=score_4x4(ir)
    assert cost>0
    occ=Counter(x for u,v,_ in rows for x in (u,v))
    leaves=[(x,y,t) for u,v,t in rows for x,y in ((u,v),(v,u)) if occ[x]==1 and t]
    degrees={f:Counter(x for u,v,t in rows if dot(f,t) for x in (u,v)) for f in range(1,16)}
    U=[f for f in degrees if len(degrees[f])==33]
    H=[f for f in degrees if len(degrees[f])>=34]
    assert all(len(degrees[f])>=32 for f in degrees)
    total=minimum=0
    for x,y,t in leaves:
        failed=[f for f in degrees if dot(f,t) and not inverse_pair(x,y,f)]
        assert len(failed)>=2 and all(f in U or f in H for f in failed)
        lam=sum(inverse_pair(x,y,fg) << b for b,fg in enumerate([1,9,13,15]))
        outside=lambda l:sum(dot(f,t) and not dot(l,inv[f]) for f in degrees if f not in H)
        subtotal=sum(f in U for f in failed)
        assert subtotal==outside(lam)
        total+=subtotal
        minimum+=min(map(outside,range(16)))
    cap=sum(2+sum(max(n-2,0) for n in degrees[f].values()) for f in U)
    lower=len(leaves)*max(2-len(H),0)
    assert lower<=minimum<=total<=cap
    return dict(score=cost,leaves=len(leaves),high=len(H),near=len(U),
                lower=lower,mask_minimum=minimum,actual_near_misses=total,capacity=cap)

rng=Random(187)
cases=[check({}),check({(0,0,0):1})]
for _ in range(128):
    choices={}
    for i,j,k in rng.sample([(i,j,k) for i in range(4) for j in range(4) for k in range(4)],rng.randrange(2,8)):
        choices[i,j,k]=rng.choice([w for w in range(16) if w!=4*i+k])
    cases.append(check(choices))
strong=max(cases,key=lambda c:c['mask_minimum']-c['lower'])
print(json.dumps({'valid_integer_programs':len(cases),'nonvacuous_near_tests':sum(c['actual_near_misses']>0 for c in cases),
                  'stronger_mask_cases':sum(c['mask_minimum']>c['lower'] for c in cases),
                  'one_split':cases[1], 'largest_extra_mask_lower':strong},indent=2))
