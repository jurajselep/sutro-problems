"""Jointly schedule a competitor and coalesced donor under exact tier capacities."""
import argparse
import ast
from pathlib import Path

from ortools.sat.python import cp_model
from bridge import WORK, allocate, ea, valid
from capture import donor_details
from dual import lifetimes


def main(a):
    data=ast.literal_eval(a.recipe.read_text())
    p,oldloc,donor,span,anchors=donor_details(a.base,Path(data['seed']),data['pair'])
    comp=a.competitor
    oldb,olde,reads=lifetimes(p)
    kept=next(v for v in anchors if oldb[comp]<v-31<=olde[comp])
    print('setup',donor,span,comp,kept,a.ranges,flush=True)
    model=cp_model.CpModel()
    n=len(p.ops)+32
    ranges=[(x,y) for x,y in zip(a.ranges[::2],a.ranges[1::2])]
    variable=set().union(*(set(range(lo,hi+1)) for lo,hi in ranges))
    nodes={o.dest:o for o in p.ops}
    users={v:[] for v in range(n)}
    for op in p.ops:
        for s in op.srcs:
            users[s].append(op.dest)
    offsets={}
    for v in range(32,n):
        if v in variable:
            lo,hi=next((lo,hi) for lo,hi in ranges if lo<=v<=hi)
            offsets[v]=(lo-31,hi-31)
        else:
            offsets[v]=(v-31,v-31)
    step={v:model.new_int_var(*offsets[v],f'step{v}') if v in variable else v-31 for v in nodes}
    for lo,hi in ranges:
        model.add_all_different([step[v] for v in range(lo,hi+1)])
    for op in p.ops:
        for v in op.srcs:
            if v>=32 and (v in variable or op.dest in variable):
                model.add(step[v]<step[op.dest])
    for x in a.adjacent:
        model.add(step[x]+1==step[x+1])
    T=8
    intervals=[[] for _ in range(T)]
    score=[]
    flags={}
    for v in range(n):
        begin=step[v] if v>=32 else 0
        if v in p.outputs:
            end=len(p.ops)+1
        elif any(u in variable for u in users[v]):
            end=model.new_int_var(min(offsets[u][0] for u in users[v]),max(offsets[u][1] for u in users[v]),f'end{v}')
            model.add_max_equality(end,[step[u] for u in users[v]])
            model.add_hint(end,olde[v])
        else:
            end=olde[v]
        if v==donor:
            model.add(end-begin<=span-1)
        if v==comp:
            model.add(begin<step[kept])
            model.add(end>=step[kept])
        lengths=end-begin
        if not isinstance(lengths,int):
            length=model.new_int_var(0,len(p.ops)+1,f'length{v}')
            model.add(length==lengths)
            model.add_hint(length,olde[v]-oldb[v])
        else:
            length=lengths
        row=[]
        oldtier=ea.addr_cost(oldloc[v])
        changing=bool((v in variable or any(u in variable for u in users[v])) or a.all_tiers)
        domain=range(1,T+1) if changing else (oldtier,)
        if v==comp:
            domain=(1,)
        for t in domain:
            flag=model.new_bool_var(f'v{v}t{t}')
            row.append(flag)
            score.append(reads[v]*t*flag)
            if reads[v]:
                intervals[t-1].append(model.new_optional_interval_var(begin,length,end,flag,f'live{v}t{t}'))
            model.add_hint(flag,int(t==oldtier))
        model.add_exactly_one(row)
        flags[v]=tuple(zip(domain,row))
    for t,ivs in enumerate(intervals,1):
        model.add_cumulative(ivs,[1]*len(ivs),2*t-1)
    cost=sum(score)
    model.add(cost<=a.cap)
    model.minimize(cost)
    for v in variable:
        model.add_hint(step[v],v-31)
    solver=cp_model.CpSolver()
    solver.parameters.max_time_in_seconds=a.seconds
    solver.parameters.num_search_workers=a.workers
    solver.parameters.random_seed=477
    status=solver.solve(model)
    print('status',solver.status_name(status), 'integer lower bound',solver.best_objective_bound,flush=True)
    if status not in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        return
    order=tuple(sorted(nodes,key=lambda v:solver.value(step[v])))
    q=valid([nodes[v] for v in order],p.outputs)
    ids={v:i for i,v in enumerate(order,32)}
    locs,score,exact=allocate(q,eligible=(ids[comp],),cutoff=a.cap+1,max_tier=8,time_limit=8)
    if locs is None:
        tiers=[next(t for t,flag in flags[v] if solver.value(flag)) for v in (*range(32),*order)]
        n,b,e,r,*_=ea.extract_liveness_and_cliques(q)
        locs=ea.color_tiers_fast(n,b,e,r,tiers)
        score=int(solver.objective_value)
    ir=ea.emit_ir_from_ssa(q,locs)
    assert ea.verify_and_score_ir(ir)==score
    (WORK/(a.label+'.ir')).write_text(ir)
    result=dict(base=str(a.base),parent=str(a.recipe),order=order,donor=ids[donor],
                competitor=ids[comp],aligned=ids[kept],score=score,exact=exact,solver=solver.status_name(status))
    (WORK/(a.label+'.recipe')).write_text(repr(result)+'\n')
    print('witness',{k:v for k,v in result.items() if k!='order'},flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('base',type=Path)
    p.add_argument('recipe',type=Path)
    p.add_argument('label')
    p.add_argument('--competitor',type=int,required=True)
    p.add_argument('--ranges',nargs='+',type=int,required=True)
    p.add_argument('--adjacent',nargs='*',type=int,default=[])
    p.add_argument('--cap',type=int,default=665)
    p.add_argument('--seconds',type=int,default=70)
    p.add_argument('--workers',type=int,default=2)
    p.add_argument('--all-tiers',action='store_true')
    main(p.parse_args())
