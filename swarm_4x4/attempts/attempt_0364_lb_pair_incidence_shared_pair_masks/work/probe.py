from collections import Counter
from itertools import combinations
from functools import reduce
from operator import xor

F=range(1,16)
I=(0,1,9,14,13,11,7,6,15,2,12,5,10,4,3,8)

def mask(fs):
    return sum(1<<f for f in fs)

def vis(f,t):
    return (f&t).bit_count()%2

def mul(a,b):
    out=0
    while b:
        if b&1: out^=a
        b>>=1
        a<<=1
        if a&16: a^=19
    return out

def orbit(us):
    for a in F:
        seq=[mul(a,f) for f in us]
        for _ in range(4):
            yield mask(seq)
            seq=[mul(f,f) for f in seq]

V={t:mask(f for f in F if vis(f,t)) for t in F}
pairs={(t,mask(f for f in F if vis(f,t) and not vis(I[f],l)))
       for t in F for l in F}
pairs={(t,m) for t,m in pairs if m.bit_count()==2}
stats=Counter()
for us in combinations(F,6):
    U=mask(us)
    if U!=min(orbit(us)):continue
    stats['orbit']+=1
    ss=[s for s in combinations(us,5) if not reduce(xor,s)]
    assert len(ss)<=1
    if not ss:continue
    stats['xor-zero']+=1
    s=set(ss[0])
    opts={(t,m) for t,m in pairs if m&U==m}
    if not opts:continue
    stats['options']+=1
    union=reduce(lambda x,y:x|y,(m for _,m in opts))
    if union!=U:continue
    stats['cover']+=1
    # In the equality case each member of U must exhaust its local cap.
    for a,b in __import__('itertools').combinations_with_replacement(sorted(s),2):
        caps=tuple(2+2*(f in s)+(f==a)+(f==b) for f in us)
        edges={tuple(int(bool(m>>f&1)) for f in us) for _,m in opts}
        reach={tuple([0]*6)}
        for _ in range(12):
            reach={q for p in reach for e in edges
                   for q in [tuple(x+y for x,y in zip(p,e))] if all(v<=c for v,c in zip(q,caps))}
        if caps in reach:
            stats['cap-compatible']+=1
            if stats['cap-compatible']==1:
                print('failure-only control',us,sorted(s),a,b,sorted(opts),flush=True)
print(stats)

for t in range(16):
    cut=[f for f in F if vis(f,t)]
    assert len(cut)%2==0
    for a in range(16):
        for b in range(16):
            assert sum(vis(f,a) or vis(f,b) for f in cut)%2==0
from functools import reduce
parity_masks=[us for us in combinations(F,6) if reduce(xor,us)==0]
branch=lambda us:sum(max(0,f.bit_count()-2) for f in us)
print('six-masks', 5005, 'xor-zero', len(parity_masks), 'max branch', max(map(branch,parity_masks)))
assert max(map(branch,parity_masks))==5
