"""Jointly assign common inverse bits to all degree-one and degree-two incidences."""
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from pathlib import Path
import json
import sys

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

WORK=Path(__file__).resolve().parent
INV=[0,1,9,14,13,11,7,6,15,2,12,5,10,4,3,8]
FULL=(1<<16)-2
VIS=[sum(1<<s for s in range(1,16) if (t&s).bit_count()%2) for t in range(16)]
DUAL=[sum(1<<s for s in range(1,16) if (h&INV[s]).bit_count()%2) for h in range(16)]


def mul(a,b):
    out=0
    while b:
        if b&1:out^=a
        a=(a<<1)^(19 if a&8 else 0);b>>=1
    return out


def permutations():
    result=[]
    for a in range(1,16):
        images=list(range(16))
        for _ in range(4):
            result.append(tuple(mul(a,s) for s in images))
            images=[mul(s,s) for s in images]
    return result


def configurations(high,near):
    seen=set()
    perms=permutations()
    for exc in combinations(range(1,16),high+near):
        for ns in combinations(exc,near):
            hs=tuple(s for s in exc if s not in ns)
            if (hs,ns) in seen:continue
            orbit={(tuple(sorted(f[s] for s in hs)),tuple(sorted(f[s] for s in ns))) for f in perms}
            seen.update(orbit)
            yield hs,ns,len(orbit)


@lru_cache(maxsize=16)
def types(exc):
    low=FULL^sum(1<<s for s in exc)
    labels=[]; seen=set()
    for t in range(16):
        for h in range(16):
            v=VIS[t]; m=v&DUAL[h]&low
            if (v,m) not in seen:
                seen.add((v,m));labels.append((t,h,v,m))
    nodes=[(i,-1,l[2]) for i,l in enumerate(labels) if l[0]!=0 and l[3]==l[2]&low]
    for i,j in combinations_with_replacement(range(len(labels)),2):
        _,_,a,m=labels[i]; _,_,b,n=labels[j]
        if m^n==(a|b)&low:
            nodes.append((i,j,a|b))
    return labels,nodes


def build(p,d,hs,ns):
    labels,nodes=types(tuple(sorted(hs+ns)))
    # Columns are edge multiplicities followed by vertex multiplicities.
    le=len(labels)
    count=le+len(nodes)
    rows=[]; lower=[]; upper=[]
    def row(entries,lo,hi):
        rows.append(entries);lower.append(lo);upper.append(hi)
    row({i:1 for i in range(le)},p,p)
    row({le+i:1 for i in range(len(nodes))},d,d)
    by_label=[{i:-2} for i in range(le)]
    vis=[{} for s in range(16)]
    for k,(a,b,mask) in enumerate(nodes,le):
        by_label[a][k]=1
        if b>=0:by_label[b][k]=by_label[b].get(k,0)+1
        for s in range(1,16):
            if mask>>s&1:vis[s][k]=1
    for counts in by_label:row(counts,0,0)
    for s in range(1,16):
        lower_s=34 if s in hs else 33 if s in ns else 32
        row(vis[s],lower_s,d if s in hs else lower_s)
    return labels,nodes,count,rows,lower,upper


def run(p,d,hs,ns):
    labels,nodes,n,rows,lo,hi=build(p,d,hs,ns)
    a,b,c=[],[],[]
    for i,row in enumerate(rows):
        for j,v in row.items():a.append(i);b.append(j);c.append(v)
    matrix=coo_matrix((c,(a,b)),shape=(len(rows),n)).tocsr()
    lo=np.array(lo);hi=np.array(hi);eq=lo==hi
    # High-selector upper bounds are already implied by the D-vertex equality.
    test=linprog(np.zeros(n),A_eq=matrix[eq],b_eq=lo[eq],A_ub=-matrix[~eq],
                 b_ub=-lo[~eq],method="highs")
    assert test.status in (0,2),test.message
    return test.success


if __name__=="__main__":
    result=[]
    for p,d,high,near in [(37,48,4,0),(38,46,3,1),(38,46,3,2),(38,46,4,0)]:
        trials=[]
        for hs,ns,orbit in configurations(high,near):
            trials.append(dict(high=hs,near=ns,orbit=orbit,feasible=run(p,d,hs,ns)))
        summary=dict(p=p,d=d,high=high,near=near,orbits=len(trials),
                     feasible=sum(t['feasible'] for t in trials),weighted_feasible=sum(t['orbit'] for t in trials if t['feasible']),
                     weighted_total=sum(t['orbit'] for t in trials))
        print(summary,flush=True)
        result.append(dict(summary=summary,trials=trials))
        (WORK/"lp.json").write_text(json.dumps(result))
