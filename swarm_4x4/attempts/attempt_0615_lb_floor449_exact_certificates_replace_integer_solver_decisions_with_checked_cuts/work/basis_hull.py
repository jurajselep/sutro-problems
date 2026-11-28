"""Convex combination of actual four-tag bases for each full-rank branch."""
from itertools import combinations
from collections import defaultdict
from functools import lru_cache

@lru_cache(maxsize=None)
def admissible(ordinary,available):
    from general import F,V,Q
    opts={t:[(k,Q[t,k]&ordinary) for u,k in available if u==t] for t in F}
    out=[]
    for ts in combinations(F,4):
        if any(not any(V[t]&(1<<f) for t in ts) for f in F):continue
        a,b,c,d=(opts[t] for t in ts)
        left={x^y for _,x in a for _,y in b}
        right={x^y^ordinary for _,x in c for _,y in d}
        good=left&right
        if not good:continue
        labels=set()
        for i,x in a:
            for j,y in b:
                if x^y in good:labels.update(((ts[0],i),(ts[1],j)))
        for i,x in c:
            for j,y in d:
                if x^y^ordinary in good:labels.update(((ts[2],i),(ts[3],j)))
        excess={f:max(0,sum((V[t]>>f)&1 for t in ts)-2) for f in F}
        out.append((ts,labels,excess))
    return out

def append(case,roles,rows,box):
    P,D,C,h,n,sp,L,J,more=case
    if sp:return
    for bi,bs in enumerate(roles['br']):
        types=admissible(65534^(h|n),tuple(sorted(bs)))
        variables=[]
        for _ in types:variables.append(len(box));box.append([0,1])
        rows.append([1,1,{j:1 for j in variables}])
        for t in range(1,16):
            row={j:1 for j in variables if t in types[j-variables[0]][0]}
            row.update({j:-1 for a,j in bs.items() if a[0]==t});rows.append([0,0,row])
        for a,j in bs.items():
            row={v:1 for v,(_,labels,_) in zip(variables,types) if a in labels};row[j]=-1
            rows.append([0,None,row])
        for f,jj in roles['exc'].items():
            row={j:y for j,(_,_,ex) in zip(variables,types) if (y:=ex[f])}
            row[jj[bi]]=-1;rows.append([0,0,row])
