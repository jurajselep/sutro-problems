"""Intersect the full degree partitions with local inverse parity, near-leaf capacities and edge counts."""
from functools import lru_cache
from itertools import combinations_with_replacement
from collections import Counter
from fractions import Fraction
from math import lcm
from pathlib import Path
import json,sys
import numpy as np
from scipy.optimize import linprog

work=Path(__file__).resolve().parent
root=work.parents[1]
old=next(root.glob('attempt_0197*/work'))
sys.path.insert(0,str(old))
import subspace_probe as sub
from star_model import F,V,Q

@lru_cache(maxsize=3000)
def pair_options(h,n):
    exc=h|n;sat=65534^exc
    marks=[[Q.get((t,l),0)&sat for l in range(16)] for t in range(16)]
    masks=[set(values) for values in marks]
    ans=[]
    for t,s in combinations_with_replacement(range(16),2):
        seen=V[t]|V[s]
        if any((seen&sat)^a in masks[s] for a in marks[t]):
            ans.append((seen,V[t]&V[s]))
    return tuple(set(ans))

@lru_cache(maxsize=3000)
def local(h,n,k,spare):
    fs=[f for f in F if n>>f&1]
    exc=h|n;ordinary=65534^exc
    maximum=16-(1<<(4-min(k,4)))
    rows=set()
    def add(seen,failed,counts):
        defect=maximum-seen.bit_count()
        if defect>spare:return
        occ=tuple(seen>>f&1 for f in F)
        failures=tuple((failed>>f&1)-max(0,q-2) for f,q in zip(fs,counts))
        edges=tuple(2*(failed>>f&1)-q for f,q in zip(fs,counts))
        rows.add((defect,*occ,*failures,*edges))
    if k==1:
        for t in F:
            for l in range(16):
                fail=V[t]^Q[t,l]
                if fail&ordinary==0:
                    add(V[t],fail,[V[t]>>f&1 for f in fs])
    elif k==2:
        for seen,both in pair_options(h,n):
            add(seen,0,[(seen>>f&1)+(both>>f&1) for f in fs])
    else:
        for seen in sub.options(h,n,k):
            add(seen,0,[k*(seen>>f&1) for f in fs])
    return sorted(rows)

def examine(case):
    P,D,C,h,n,spare,L,J,more=case
    cats={k:v for k,v in [(1,L),(2,J),*Counter(more).items()] if v}
    fs=[f for f in F if n>>f&1]
    rhs=list(cats.values())+[spare]+[32+2*(h>>f&1)+(n>>f&1) for f in F]+[2]*len(fs)+[-32]*len(fs)
    cols=[]
    for k in cats:
        options=local(h,n,k,spare)
        if not options:return ['empty',k]
        cols.extend([*(int(i==k) for i in cats),*row] for row in options)
    bounds=[(-1,1)]*len(cats)+[(0,1)]+[(-1,0) if h>>f&1 else (-1,1) for f in F]+[(0,1)]*(2*len(fs))
    A=np.array(cols)
    opt=linprog(rhs,A_ub=-A,b_ub=np.zeros(len(cols)),bounds=bounds,method='highs')
    assert opt.success,opt.message
    if opt.fun>=-1e-7:return None
    xs=[Fraction(float(w)).limit_denominator(1000000) for w in opt.x];den=lcm(*(x.denominator for x in xs))
    ints=[int(x*den) for x in xs]
    assert all((v>=0 or lo<0) and (v<=0 or hi>0) for v,(lo,hi) in zip(ints,bounds))
    assert sum(x*y for x,y in zip(ints,rhs))<0
    assert all(sum(x*y for x,y in zip(ints,col))>=0 for col in cols)
    return ints
if __name__=='__main__':
    rows=json.loads((next(root.glob('attempt_0590*/work'))/'frontier449.json').read_text())['profiles']
    profiles={tuple(r) for r in rows}
    summary={}
    with (work/'certs.jsonl').open('w') as certs, (work/'live.jsonl').open('w') as alive:
        for src in sorted(work.glob('native-*.txt')):
            tested=0;surv=0;hist=Counter()
            for case in sub.reps(src):
                P,D,C,h,n,s,L,J,more=case
                pr=(P,C,D,sum(k-2 for k in more),0,h.bit_count(),n.bit_count())
                if pr not in profiles:continue
                tested+=1
                sep=examine(case)
                if sep is None:
                    surv+=1;hist[pr]+=1;alive.write(json.dumps(case)+'\n')
                else:certs.write(json.dumps([case,sep])+'\n')
            print(src.name,tested,surv,len(hist),flush=True)
            summary[src.name]=dict(tested=tested,remaining=surv,profiles=[list(row) for row in hist])
            certs.flush();alive.flush()
    (work/'summary.json').write_text(json.dumps(summary,indent=1)+'\n')
