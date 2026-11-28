"""Pair the two actual endpoints of each local label in the low-product survivors."""
from collections import defaultdict
from itertools import combinations_with_replacement
import json
from time import monotonic
from ortools.sat.python import cp_model
from branches import work,F,V,Q
def solve(case,seconds=10,workers=1):
    P,D,C,h,n,spare,L,J,more=case
    assert not more
    ordinary=65534^(h|n)
    model=cp_model.CpModel(); counts=[[],[]];stubs=defaultdict(list);occupied=defaultdict(list);failed=defaultdict(list)
    labels=[(t,l) for t in range(16) for l in range(16) if t or l==0]
    labels=[(t,l,V[t],Q.get((t,l),0)) for t,l in labels]
    def add(labels,seen,fail):
        k=len(labels);z=model.new_int_var(0,[L,J][k-1],'')
        counts[k-1].append(z)
        for t,l,v,mb in labels:stubs[t,l].append(z)
        for f in F:
            if seen>>f&1:occupied[f].append(z)
            if fail&n&(1<<f):failed[f].append(z)
    for l in labels:
        t,_,v,m=l
        fail=v^m
        if t and not fail&ordinary:add([l],v,fail)
    for l,r in combinations_with_replacement(labels,2):
        seen=l[2]|r[2]
        if 12-seen.bit_count()>spare:continue
        if not (seen^l[3]^r[3])&ordinary:add([l,r],seen,0)
    model.add(sum(counts[0])==L);model.add(sum(counts[1])==J)
    edges={}
    for key,ends in stubs.items():
        e=model.new_int_var(0,P,'')
        model.add(sum(ends)==2*e);edges[key]=e
    for f in F:
        active=sum(occupied[f]);loss=sum(failed[f])
        if h>>f&1:model.add(active>=34)
        elif n>>f&1:model.add(active==33);model.add(loss<=2)
        else:model.add(active==32)
        model.add(sum(e for (t,l),e in edges.items() if V[t]>>f&1)>=16+loss)
    for i in (1,2,4,8):
        for j in (1,2,4,8):
            model.add(sum(e for (t,l),e in edges.items() if t&i and l&j)==2*model.new_int_var(0,P,''))
    solver=cp_model.CpSolver();solver.parameters.num_workers=workers;solver.parameters.max_time_in_seconds=seconds
    started=monotonic();status=solver.solve(model)
    return dict(case=case,status=solver.status_name(status),seconds=round(monotonic()-started,2),
                edges={str(k):solver.value(e) for k,e in edges.items() if solver.value(e)} if status in (cp_model.FEASIBLE,cp_model.OPTIMAL) else None)
if __name__=='__main__':
    with (work/'edges.jsonl').open('w') as out:
        for line in (work/'live.jsonl').read_text().splitlines():
            case=json.loads(line)
            if case[0]>36:continue
            r=solve(case);print(r['case'][:5],r['status'],r['seconds'],flush=True);out.write(json.dumps(r)+'\n');out.flush()
