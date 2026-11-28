"""Attempt concrete same-tag graph realizations of the ten saved histograms."""
from census import *
from collections import defaultdict
def rank(rows):
    piv={}
    for x in rows:
        while x:
            i=x.bit_length()-1
            if i not in piv:piv[i]=x;break
            x^=piv[i]
    return len(piv)
def realize(case,star,timeout):
    labels=[ts for ts,m,n in star for _ in range(n)]
    bytag=defaultdict(list)
    for v,ts in enumerate(labels):
        for t in ts:bytag[t].append(v)
    assert all(len(ts)==len(set(ts)) for ts in labels)
    edges=[(a,b,t) for t,idx in bytag.items() for a,b in combinations(idx,2)]
    model=cp_model.CpModel();on=[model.new_bool_var('') for e in edges]
    for t,vs in bytag.items():
        for v in vs:model.add_exactly_one(on[i] for i,(a,b,s) in enumerate(edges) if s==t and v in (a,b))
    for f in F:
        opt={i:model.new_bool_var('') for i,e in enumerate(edges) if vis(f,e[2])}
        for i,x in opt.items():model.add(x<=on[i])
        for v in range(len(labels)):model.add_at_most_one(x for i,x in opt.items() if v in edges[i][:2])
        model.add(sum(opt.values())>=16)
    st=time.monotonic();tries=0;cuts=0;last=[]
    while (left:=timeout-(time.monotonic()-st))>0:
        cp=cp_model.CpSolver();cp.parameters.num_search_workers=1;cp.parameters.max_time_in_seconds=left
        status=cp.solve(model)
        if status not in (cp_model.FEASIBLE,cp_model.OPTIMAL):return dict(status=cp.status_name(status),tries=tries,cuts=cuts)
        chosen=[(i,e) for i,e in enumerate(edges) if cp.value(on[i])]
        tries+=1; ranks=[];forbid=set()
        for f in F:
            rows=[0]*len(labels);neighbors=defaultdict(list)
            for i,(a,b,t) in chosen:
                if vis(f,t):
                    rows[a]^=1<<b;rows[b]^=1<<a
                    neighbors[a].append((b,i));neighbors[b].append((a,i))
            rk=rank(rows);ranks.append(rk)
            if rk>=32:continue
            seen=set()
            for v in neighbors:
                if v in seen:continue
                todo=[v]; seen.add(v); vertices=[];inside=set()
                while todo:
                    a=todo.pop();vertices.append(a)
                    for b,i in neighbors[a]:
                        inside.add(i)
                        if b not in seen: todo.append(b);seen.add(b)
                # This cut is sound when n_f=32 and the isolated component is singular:
                # require at least one edge of this component to change. Its active endpoint
                # multiplicities are already used by the listed present edges.
                if case[3]>>f&1==0 and rank(rows[a] for a in vertices)<len(vertices):
                    forbid.add(tuple(sorted(inside)))
        last=ranks
        if min(ranks)>=32:return dict(status='WITNESS',tries=tries,cuts=cuts,vertices=labels,edges=[e for i,e in chosen],rank=ranks)
        if not forbid:forbid.add(tuple(i for i,e in chosen))
        for block in forbid:model.add(sum(on[i] for i in block)<=len(block)-1)
        cuts+=len(forbid)
    return dict(status='TIME_LIMIT',tries=tries,cuts=cuts,last_ranks=last)
if __name__=='__main__':
    for ln in (W/'paired.jsonl').read_text().splitlines():
        q=json.loads(ln)
        if q['status']!='OPTIMAL':continue
        start=time.monotonic();r=realize(q['case'],q['witness'],4)
        print(json.dumps(dict(case=q['case'],result=r,seconds=time.monotonic()-start)),flush=True)
