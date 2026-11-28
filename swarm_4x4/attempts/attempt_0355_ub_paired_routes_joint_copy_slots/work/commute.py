"""Search constructive zero-cost reschedules under concrete physical hazards."""
from collections import Counter, defaultdict
from pathlib import Path
import argparse
import random
import time

from ortools.sat.python import cp_model
from exchange import WORK, allocate, candidate, ea, make_case, valid


def hazard_graph(program, loc):
    writer = {}
    readers = defaultdict(set)
    edges = set()
    for op in program.ops:
        for s in op.srcs:
            addr=loc[s]
            if addr in writer:
                edges.add((writer[addr],op.dest))
            readers[addr].add(op.dest)
        addr=loc[op.dest]
        if addr in writer:
            edges.add((writer[addr],op.dest))
        edges.update((v,op.dest) for v in readers.pop(addr,set()) if v!=op.dest)
        writer[addr]=op.dest
    return edges


def compress(p, loc, merge, readers, span, anchors, eligible, seconds):
    n,birth,end,*_=ea.extract_liveness_and_cliques(p)
    lo=max(1,birth[merge]-5)
    hi=min(len(p.ops),end[merge]+8)
    model=cp_model.CpModel()
    pos={v:model.NewIntVar(max(lo,birth[v]-12),min(hi,birth[v]+12),f'p{v}')
         if lo<=birth[v]<=hi else birth[v] for v in range(32,n)}
    model.AddAllDifferent([p for p in pos.values() if not isinstance(p,int)])
    for left,right in hazard_graph(p,loc):
        model.Add(pos[left]<pos[right])
    for v in readers:
        model.Add(pos[v]-pos[merge]<span)
    users=defaultdict(list)
    for op in p.ops:
        for s in op.srcs:
            users[s].append(pos[op.dest])
    for s in p.outputs:
        users[s].append(len(p.ops)+1)
    handoffs=[]
    for e in eligible:
        if loc[e]!=1:
            continue
        for v in anchors:
            for use in users[e]:
                gate=model.NewBoolVar(f'h{e}_{v}_{len(handoffs)}')
                model.Add(pos[e]<pos[v]).OnlyEnforceIf(gate)
                model.Add(use>=pos[v]).OnlyEnforceIf(gate)
                handoffs.append(gate)
    model.AddBoolOr(handoffs)
    for v,i in pos.items():
        if not isinstance(i,int):
            model.AddHint(i,birth[v])
    solver=cp_model.CpSolver()
    solver.parameters.max_time_in_seconds=seconds
    solver.parameters.num_search_workers=1
    solver.parameters.random_seed=355
    status=solver.Solve(model)
    if status not in (cp_model.FEASIBLE,cp_model.OPTIMAL):
        return solver.StatusName(status),None
    return solver.StatusName(status),sorted(pos,key=lambda v:solver.Value(pos[v]))


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('paths',nargs='+',type=Path)
    ap.add_argument('--seconds',type=int,default=75)
    opts=ap.parse_args()
    stop=time.monotonic()+opts.seconds
    work=[(path,c) for path in opts.paths for c in make_case(path)]
    random.Random(355).shuffle(work)
    stats=Counter()
    best=(666,0)
    for path,case in work:
        if time.monotonic()>stop:
            break
        a,b,root,readers,nodes,cuts,span,outs,origloc=case
        for p,eligible,raw,_,_ in candidate(case,tuple(nodes),require_shrink=False):
            ids={op.dest:i for i,op in enumerate(raw,32)}
            n,birth,end,*_=ea.extract_liveness_and_cliques(p)
            anchors=[ids[v] for v in cuts]
            potential=[v for v in ids if v!=a and origloc[v]!=1
                       and any(birth[ids[v]] < birth[c]+12 and end[ids[v]]>=birth[c]-12
                               for c in anchors)]
            choices=[eligible,tuple(ids[v] for v in potential),()]
            for need in dict.fromkeys(choices):
                loc,score,exact=allocate(p,cutoff=666,eligible=need,time_limit=.5)
                if not loc:
                    stats['fixed cutoff']+=1
                    continue
                stats['fixed 665']+=1
                status,ordered=compress(p,loc,ids[a],[ids[v] for v in readers],
                                        span,anchors,[ids[v] for v in potential],1.0)
                stats[status]+=1
                if ordered is None:
                    continue
                order=tuple(raw[v-32].dest for v in ordered if raw[v-32].dest!=a)
                for q,qeligible,qraw,shrink,aligned in candidate(case,order):
                    newloc,cost,exact=allocate(q,cutoff=best[0]+1,eligible=qeligible,time_limit=1)
                    stats[cost if newloc else 'recolor cutoff']+=1
                    if not newloc or (cost,-shrink)>=best:
                        continue
                    ir=ea.emit_ir_from_ssa(q,newloc)
                    assert ea.verify_and_score_ir(ir)==cost
                    best=cost,-shrink
                    hits=[(qraw[i-32].dest,qraw[i-32].code) for i in qeligible if newloc[i]==1]
                    detail=dict(seed=str(path),replicas=case[:3],readers=sorted(readers),
                                span=span,shrink=shrink,cuts=aligned,hits=hits,
                                exact=exact,score=cost,order=order)
                    print({k:v for k,v in detail.items() if k!='order'},flush=True)
                    (WORK/'commute.ir').write_text(ir)
                    (WORK/'commute.txt').write_text(repr(detail)+'\n')
    print('finish',dict(stats),flush=True)

if __name__=='__main__':
    main()
