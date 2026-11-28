"""Integer support cuts for all selector sets, including the marginal at every leaf and degree-two vertex."""
from collections import Counter
from functools import lru_cache
from itertools import combinations,combinations_with_replacement
from pathlib import Path
import json

work=Path(__file__).resolve().parent
allbits=(1<<15)-1
inv=(0,1,9,14,13,11,7,6,15,2,12,5,10,4,3,8)
def mask(elements):return sum(1<<(f-1) for f in elements)
def translate(p,bits):return mask(p[f] for f in range(1,16) if bits & 1<<(f-1))
def mul(x,y):
    z=0
    while y:
        if y&1:z^=x
        y>>=1
        x<<=1
        if x&16:x^=19
    return z

perms=set()
for a in range(1,16):
    linear=list(range(16))
    for _ in range(4):
        perms.add(tuple(mul(i,a) for i in linear))
        linear=[mul(i,i) for i in linear]
vis=[mask(f for f in range(1,16) if (f&t).bit_count()%2) for t in range(16)]
dual=[mask(f for f in range(1,16) if (inv[f]&t).bit_count()%2) for t in range(16)]
for perm in perms:
    assert set(translate(perm,v) for v in vis)==set(vis)
    assert set(translate(perm,b) for b in dual)==set(dual)
labels=sorted(set((v,v&h) for v in vis for h in dual))
branch={0}
for _ in range(4):branch={u|v for u in branch for v in vis}
def table(states):
    masks=sorted(set(v for v,b in states))
    idx={v:1<<i for i,v in enumerate(masks)}
    good=[0]*(1<<15)
    for v,b in states:good[v^b]|=idx[v]
    for i in range(15):
        bit=1<<i
        for e in range(1<<15):
            if e&bit:good[e]|=good[e^bit]
    return masks,good
leaves=table([(v,b) for v,b in labels if v])
pairs=table([(u|v,a^b) for (u,a),(v,b) in combinations_with_replacement(labels,2)])
def allowed(exc,table):
    masks,lookup=table
    return tuple(v for i,v in enumerate(masks) if lookup[exc]>>i&1)

@lru_cache(None)
def representatives(k):
    unseen={mask(c) for c in combinations(range(1,16),k)}
    reps=[]
    while unseen:
        s=min(unseen);orbit={translate(p,s) for p in perms};unseen-=orbit;reps.append((s,len(orbit)))
    return reps

@lru_cache(None)
def tests(exc):
    o=allbits^exc
    l=allowed(exc,leaves);p=allowed(exc,pairs)
    if not l:l=(0,)
    sub={allbits,o,exc}|set(vis)
    sub.update(1<<i for i in range(15))
    sub.update(o&v for v in vis)
    sub.update(exc&v for v in vis)
    for i in range(15):
        if o>>i&1:sub.update(((1<<i)|exc,o^(1<<i)))
    weights=set((t,0,0) for t in sub if t)
    for a in sub:
        for b in (o,o&a,o&~a):
            if a and b:
                # Subtract only fixed ordinary occupancies (exactly 32).
                weights.add((a,b,1))
                if a.bit_count()<=2:weights.add((a,b,2))
    def score(v):return (v&plus).bit_count()-scale*(v&minus).bit_count()
    result=[]
    for plus,minus,scale in weights:
        minimum=32*(plus.bit_count()-scale*minus.bit_count())
        result.append((minimum,(exc&plus).bit_count(),max(map(score,l)),max(map(score,p)),max(map(score,branch))))
    return result

def allowed_exception(profile,e):
    P,C,V,B,Z,H,N=profile
    deg2_or_more=2*P-V-B
    valid_leaves=V-deg2_or_more-Z
    checks=tests(e)
    if checks is None:return valid_leaves==0
    for ordinary_base,excpos,leafmax,pairmax,branchmax in checks:
        # Each positive exceptional coefficient receives at least +1.
        # At most N of those coefficients can belong to a near selector.
        minimum=ordinary_base+excpos+max(0,excpos-N)
        upper=valid_leaves*leafmax+deg2_or_more*pairmax+min(B,deg2_or_more)*(branchmax-pairmax)
        if upper<minimum:return False
    return True

if __name__=='__main__':
    for cap in (448,449):
        profiles=json.loads((work/f'frontier{cap}.json').read_text())['profiles']
        output=[]
        for pr in profiles:
            orbits=representatives(sum(pr[-2:]))
            survived=[(e,n) for e,n in orbits if allowed_exception(pr,e)]
            output.append(dict(profile=pr,tested=sum(n for _,n in orbits),surviving_sets=sum(n for _,n in survived),reps=survived))
        (work/f'cuts{cap}.json').write_text(json.dumps(output)+'\n')
        print(cap,'kept profiles',sum(bool(x['reps']) for x in output),'of',len(output),
              'mask assignments',sum(x['surviving_sets'] for x in output),'of',sum(x['tested'] for x in output),flush=True)
        print(Counter(tuple(x['profile'][:3]) for x in output if x['reps']),flush=True)
