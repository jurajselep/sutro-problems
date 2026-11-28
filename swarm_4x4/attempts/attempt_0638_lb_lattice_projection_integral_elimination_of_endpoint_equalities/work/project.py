"""Exact integer projection with unit equalities, GCD rounding, and preserved variable bounds."""
from collections import Counter
from functools import reduce
from math import gcd
from pathlib import Path
import json,sys,time
w=Path(__file__).resolve().parent
attempts=w.parents[1]
sys.path.insert(0,str(next(attempts.glob('attempt_0633*/work'))))
from propagate import sparse,model,inventory,propagate
from low import Strong,exact
def ceildiv(a,b):return -((-a)//b)
class Infeasible(Exception):pass

def canonical(rows):
    table={}
    for lo,hi,row in rows:
        nz=sorted((j,int(a)) for j,a in row.items() if a)
        if not nz:
            if (lo is not None and lo>0) or (hi is not None and hi<0):raise Infeasible('constant row')
            continue
        g=reduce(gcd,(abs(a) for _,a in nz))
        if lo is not None:lo=ceildiv(lo,g)
        if hi is not None:hi=hi//g
        if nz[0][1]<0:
            hi,lo=(None if lo is None else -lo),(None if hi is None else -hi);g=-g
        key=tuple((j,a//g) for j,a in nz)
        oldlo,oldhi=table.get(key,(None,None))
        lo=oldlo if lo is None else lo if oldlo is None else max(lo,oldlo)
        hi=oldhi if hi is None else hi if oldhi is None else min(hi,oldhi)
        if lo is not None and hi is not None and lo>hi:raise Infeasible('incompatible rows')
        table[key]=lo,hi
    return [(lo,hi,dict(key)) for key,(lo,hi) in table.items()]

def project(rows,box,policy=0):
    active=set(range(len(box)))
    rows=canonical(rows+[(l,h,{j:1}) for j,(l,h) in enumerate(box)])
    subs=[]
    while True:
        degree=Counter(j for _,_,r in rows for j in r)
        eq=[(rhs,r) for lo,rhs,r in rows if lo is not None and lo==rhs]
        options=[((len(r)-1)*(degree[j]-1),len(r),degree[j],j,rhs,r) for rhs,r in eq for j,a in r.items() if abs(a)==1]
        if not options:break
        if policy==0:_,_,_,pivot,rhs,e=min(options,key=lambda t:t[:4])
        else:_,_,_,pivot,rhs,e=min(options,key=lambda t:(t[0],-t[3],t[1]))
        sign=e[pivot];constant=sign*rhs;coef={j:-sign*a for j,a in e.items() if j!=pivot}
        new=[]
        for lo,hi,r in rows:
            if pivot not in r:new.append((lo,hi,r));continue
            coeff=r[pivot];sub=r.copy();del sub[pivot]
            for j,a in coef.items():sub[j]=sub.get(j,0)+coeff*a
            offset=constant*coeff
            new.append((None if lo is None else lo-offset,None if hi is None else hi-offset,sub))
        subs.append([pivot,constant,sorted(coef.items())]);active.remove(pivot);rows=canonical(new)
    columns=sorted(active);ids={v:i for i,v in enumerate(columns)}
    rows=[(l,h,{ids[j]:a for j,a in row.items()}) for l,h,row in rows]
    return rows,[box[j] for j in columns],columns,subs
def hard(sym=0,policy=0,limit=500):
    case=[36,51,0,1738,0,0,30,21,[]]
    raw,box,roles=model(case,inventory(case),sym)
    rows,domain,initial=propagate(sparse(raw),box,True)
    t=time.perf_counter();reduced,small,cols,pivots=project(rows,domain,policy)
    newroles={key:[i for i,j in enumerate(cols) if j in ids] for key,ids in roles.items()}
    tag=f'{sym}-{policy}';summary=dict(original_columns=len(box),original_rows=len(raw),free_columns=len(cols),rows=len(reduced),pivots=len(pivots),
        remaining_equations=sum(l is not None and l==h for l,h,_ in reduced),seconds=time.perf_counter()-t,max_coefficient=max(abs(a) for _,_,r in reduced for a in r.values()))
    print(summary,flush=True)
    (w/f'projection-{tag}.json').write_text(json.dumps(dict(summary=summary,cols=cols,pivots=pivots,initial=initial,rows=[(l,h,list(r.items())) for l,h,r in reduced],box=small),separators=(',',':'))+'\n')
    s=Strong(reduced,small,newroles);t=time.perf_counter();pr=s.node(limit)
    if pr:exact.verify(reduced,small,pr)
    result=dict(nodes=s.nodes,seconds=time.perf_counter()-t,proof=pr)
    (w/f'search-{tag}.json').write_text(json.dumps(result,separators=(',',':'))+'\n');print(bool(pr),s.nodes,result['seconds'],flush=True)
if __name__=='__main__':hard(*map(int,sys.argv[1:]))
