"""Exact local saturated-character equations. The two degree-four vertices are relaxed."""
from collections import defaultdict, Counter
from itertools import combinations
from time import monotonic
from pathlib import Path
import json
from ortools.sat.python import cp_model
W=Path(__file__).resolve().parent
base=next(W.parents[1].glob("attempt_0193*/work"))
F=range(1,16)
I=[0,1,9,14,13,11,7,6,15,2,12,5,10,4,3,8]
vis=lambda t,f:(t&f).bit_count()%2
mask=lambda xs:sum(1<<f for f in xs)
V=[mask(f for f in F if vis(t,f)) for t in range(16)]
Q={(t,l):mask(f for f in F if vis(t,f)*vis(l,I[f])) for t in F for l in range(16)}
def test(case,paired,checksum,timeout=8,workers=1):
    P,D,c,h,u,spare,n1,n2,more=case
    assert u==spare==0 and all(k==4 for k in more)
    begin=monotonic()
    m=cp_model.CpModel()
    stars={1:[],2:[]}
    av=defaultdict(list); stubs=defaultdict(list)
    for i in F:
        for a in range(16):
            if not (Q[i,a]^V[i])&~h:
                v=m.new_int_var(0,n1,'')
                stars[1].append(v);stubs[i,a].append(v)
                for f in F:
                    if V[i]>>f&1:av[f].append(v)
    types=0
    for i,j in combinations(F,2):
        seen=V[i]|V[j]; good=0
        for a in range(16):
            for b in range(16):
                if not (Q[i,a]^Q[j,b]^seen)&~h:
                    v=m.new_int_var(0,n2,'')
                    stars[2].append(v); stubs[i,a].append(v);stubs[j,b].append(v)
                    good+=1
                    for f in F:
                        if seen>>f&1:av[f].append(v)
        types+=bool(good)
    for k,n in [(1,n1),(2,n2)]:m.add(sum(stars[k])==n)
    for f in F: m.add(sum(av[f])+len(more)==32+2*((h>>f)&1))
    if paired:
        free={};edges={}
        for key in Q:
            terms=stubs[key]
            if more:
                free[key]=m.new_int_var(0,len(more),'')
            if not terms and not more: continue
            e=m.new_int_var(0,P,'')
            m.add(2*e==sum(terms)+free.get(key,0))
            edges[key]=e
        if more:m.add(sum(free.values())==4*len(more))
        for f in F:m.add(sum(e for (t,l),e in edges.items() if vis(f,t))>=16)
        if checksum:
            for g in (1,2,4,8):
                for b in (1,2,4,8):
                    m.add(sum(e for (t,l),e in edges.items() if t&g and l&b)==2*m.new_int_var(0,P,''))
    sl=cp_model.CpSolver()
    sl.parameters.num_workers=workers
    sl.parameters.max_time_in_seconds=timeout
    status=sl.solve(m)
    return dict(case=case,paired=paired,checksum=checksum,status=sl.status_name(status),possible_tag_pairs=types,one_kinds=len(stars[1]),two_kinds=len(stars[2]),elapsed_ms=int(1000*(monotonic()-begin)))
if __name__=='__main__':
    for row in (base/'paired.jsonl').read_text().splitlines():
        item=json.loads(row)
        if item['status']!='OPTIMAL':continue
        for p,c in [(False,False),(True,False),(True,True)]:
            result=test(item['case'],p,c)
            print(json.dumps(result),flush=True)
            if result['status']=='INFEASIBLE':break
