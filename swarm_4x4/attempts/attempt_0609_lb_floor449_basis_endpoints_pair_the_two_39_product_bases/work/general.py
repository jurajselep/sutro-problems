"""Pair physical product ends, with a common basis and inverse labels at a degree-four branch."""
from collections import defaultdict
from itertools import combinations
from pathlib import Path
from time import monotonic
from ortools.sat.python import cp_model
import json, sys
work=Path(__file__).resolve().parent
parent=next(work.parents[1].glob('attempt_0606*/work'))
sys.path.insert(0,str(parent))
from inventory import F,V,Q

def options(h,n):
    ordinary=65534^(h|n)
    leaves=[a for a,q in Q.items() if not (V[a[0]]^q)&ordinary]
    pairs=[]
    for a,b in combinations(Q,2):
        if a[0]==b[0]:continue
        seen=V[a[0]]|V[b[0]]
        if not (seen^Q[a]^Q[b])&ordinary:
            fail=(V[a[0]]^V[b[0]])&~(Q[a]|Q[b])
            pairs.append((a,b,fail))
    return leaves,pairs

def solve(case,res,W,limit=30,workers=1):
    P,D,C,h,n,sp,L,J,more=case
    assert all(k==4 for k in more) and more and len(W)==15
    start=monotonic();m=cp_model.CpModel()
    leaves,pairs=options(h,n)
    ordinary=65534^(h|n)
    # A branch label must have a second copy somewhere else. A basis has
    # distinct tags, so a second copy cannot occur within the branch.
    aa=set(leaves)|{a for a,b,f in pairs}|{b for a,b,f in pairs}
    if len(more)>1:aa=set(Q)
    aa=sorted(aa);W=dict(zip(F,W))
    ls={a:m.new_int_var(0,W[a[0]]//2,'') for a in leaves}
    ys={(a,b):m.new_int_var(0,min(W[t] for t in (a[0],b[0],a[0]^b[0])),'') for a,b,f in pairs}
    br=[{a:m.new_int_var(0,1 if sp==0 else 4,'') for a in aa} for k in more]
    bs={a:sum(t[a] for t in br) for a in aa}
    es={a:m.new_int_var(0,(W[a[0]]+4*len(br))//2,'') for a in aa}
    for t in br:m.add(sum(t.values())==4)
    stubs=defaultdict(list);lines=defaultdict(list);xors=defaultdict(list)
    for (a,b),y in ys.items():
        stubs[a].append(y);stubs[b].append(y);lines[tuple(sorted((a[0],b[0],a[0]^b[0])))].append(y)
        xors[a[0]^b[0]].append(y)
    m.add(sum(ls.values())==L);m.add(sum(ys.values())==J);m.add(sum(es.values())==P)
    ns={z:m.new_int_var(0,min(W[t] for t in z),'') for z in lines}
    for z,k in ns.items():m.add(k==sum(lines[z]))
    for a in aa:
        m.add(2*es[a]==ls.get(a,0)+sum(stubs[a])+bs[a])
        for b in br:m.add(b[a]<=es[a])
    for t in F:
        b=sum(z for a,z in bs.items() if a[0]==t)
        if sp==0:
            for r in br:m.add(sum(z for a,z in r.items() if a[0]==t)<=1)
        l=sum(z for a,z in ls.items() if a[0]==t)
        m.add(2*l+sum(k for line,k in ns.items() if t in line)==W[t])
        m.add(2*sum(e for a,e in es.items() if a[0]==t)+l+sum(xors[t])==W[t]+b)
    for f in F:
        flag=1<<f
        occupied=[];extra=[]
        for r in br:
            b=m.new_int_var(0,4,'');m.add(b==sum(z for a,z in r.items() if V[a[0]]&flag))
            seen=m.new_bool_var('');m.add(b>=seen);m.add(b<=4*seen)
            occupied.append(seen)
            if flag&ordinary:
                q=sum(z for a,z in r.items() if Q[a]&flag)
                m.add(q==2*m.new_int_var(0,2,'')+seen)
            if flag&n:
                exc=m.new_int_var(0,2,'');m.add_max_equality(exc,[0,b-2]);extra.append(exc)
        total=res[f]+sum(occupied)
        if flag&h:m.add(total>=34)
        else:m.add(total==32+int(bool(n&flag)))
        rank=sum(e for a,e in es.items() if V[a[0]]&flag)
        m.add(rank>=16)
        if flag&n:
            lf=sum(z for a,z in ls.items() if (V[a[0]]^Q[a])&flag)
            pf=sum(ys[a,d] for a,d,fail in pairs if fail&flag)
            excess=sum(extra)
            # Only one selected end at these failed leaves, including those
            # whose unselected degree was two. This uses physical_budget.
            m.add(lf+pf<=2+excess);m.add(rank>=16+lf)
    for i in [1,2,4,8]:
        for j in [1,2,4,8]:
            m.add(sum(e for (t,l),e in es.items() if t&i and l&j)==2*m.new_int_var(0,P//2,''))
    solver=cp_model.CpSolver();solver.parameters.num_workers=workers;solver.parameters.max_time_in_seconds=limit
    status=solver.solve(m)
    out=dict(case=case,leaves=len(ls),pairs=len(ys),available_branch_labels=len(bs),status=solver.status_name(status),seconds=round(monotonic()-start,3),branches=solver.num_branches)
    if status in (cp_model.FEASIBLE,cp_model.OPTIMAL):
        out['witness']={name:[[k,solver.value(z)] for k,z in vs.items() if solver.value(z)] for name,vs in [('leaves',ls),('pairs',ys),('branch',bs),('edges',es)]}
    return out

if __name__=='__main__':
    for c,ss in map(json.loads,(work/'near-survive.jsonl').read_text().splitlines()):
        if not c[-1] or c[-1]==[4] and c[5]==0:continue
        assert len(ss)==1
        r=solve(c,*ss[0],5,1)
        with (work/'general.jsonl').open('a') as out:out.write(json.dumps(r)+'\n')
        print(c[3:6],r['status'],r['seconds'],flush=True)
