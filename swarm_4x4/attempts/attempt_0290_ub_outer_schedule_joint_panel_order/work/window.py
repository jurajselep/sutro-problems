"""Exact cumulative slot model for two independently ordered separator windows."""
import argparse
from ortools.sat.python import cp_model
from separator import *
from probe import save
from duals import reads
from mandatory import tier_support

def joint(windows, target, anchor, cap, seconds, pins, edges, label):
    m=cp_model.CpModel()
    p,q=target
    pos={g:j for j,g in enumerate(anchor)}
    minpos=[pos[g] for g in identity]
    maxpos=minpos.copy()
    for lo,hi in windows:
        for g in anchor[lo:hi]:
            amin,amax=pins.get(g,(lo,hi-1))
            assert lo<=amin<=amax<hi
            minpos[g],maxpos[g]=amin,amax
            pos[g]=m.new_int_var(amin,amax,f'pos{g}')
        m.add_all_different([pos[g] for g in anchor[lo:hi]])
    precedents=[set(ps) for ps in pred]
    for a,b in edges:
        precedents[b].add(a)
    for g in identity:
        for d in precedents[g]:
            if maxpos[d]>=minpos[g]:
                m.add(pos[d]<pos[g])
    m.add(pos[q]-pos[p]<q-p)
    # Tier 23 alone can hold any clique of up to 45 live values.
    # In these windows an exhaustive upper bound on liveness may be larger,
    # so compute a conservative bound from all possible intervals.
    lower=[]
    upper=[]
    for v in addresses:
        d=producer.get(v)
        lower.append(0 if d is None else minpos[d]+1)
        upper.append(n+1 if v in base.outputs else max(maxpos[g] for g in uses[v])+1)
    live_upper=max(sum(l<=g<h for l,h in zip(lower,upper)) for g in range(n+1))
    last_tier=(live_upper+2)//2
    latest_birth=[0 if v not in producer else maxpos[producer[v]]+1 for v in addresses]
    earliest_end=[n+1 if v in base.outputs else max(minpos[g] for g in uses[v])+1
                  for v in addresses]
    from functools import lru_cache
    @lru_cache(None)
    def all_ancestors(g):
        return precedents[g] | set().union(*(all_ancestors(d) for d in precedents[g]))
    ancestors=[all_ancestors(g) for g in identity]
    def precedes(a,b):
        return a in ancestors[b] or maxpos[a]<minpos[b]
    extra=[]
    for gate in identity:
        for after in (False,True):
            mandatory=[]
            for v in addresses:
                d=producer.get(v)
                born=d is None or precedes(d,gate) or (after and d==gate)
                ending=v in base.outputs or any(precedes(gate,u) or (not after and u==gate)
                                                for u in uses[v])
                if born and ending:
                    mandatory.append(v)
            extra.append(tuple(mandatory))
    floor,support,saturated=tier_support(latest_birth,earliest_end,last_tier,cap,extra)
    print('mandatory floor',floor,'tier domains',sum(map(len,support.values())), 'saturated',len(saturated),flush=True)
    if floor>cap:
        print('windows',windows,'tiers',last_tier,'cap',cap,'INFEASIBLE by integer prices',flush=True)
        return
    intervals=defaultdict(list)
    objective=[]
    chosen={}
    for v in addresses:
        d=producer.get(v)
        start=pos[d]+1 if d is not None else 0
        if v in base.outputs:
            end=n+1
        elif len(uses[v])==1:
            end=pos[uses[v][0]]+1
        elif len(uses[v])>1:
            lo=max(minpos[g] for g in uses[v])+1
            hi=max(maxpos[g] for g in uses[v])+1
            end=lo
            if lo!=hi:
                end=m.new_int_var(lo,hi,f'end{v}')
                m.add_max_equality(end,[pos[g]+1 for g in uses[v]])
        else:
            assert False,v
        if isinstance(start,int) and isinstance(end,int):
            length=end-start
        else:
            length=m.new_int_var(1,n+1,f'len{v}')
            m.add(length==end-start)
        assignment=[]
        for tier in support[v]:
            active=m.new_bool_var(f't{v}_{tier}')
            chosen[v,tier]=active
            assignment.append(active)
            if 2*tier-1 < live_upper:
                intervals[tier].append(m.new_optional_interval_var(start,length,end,active,
                                                                   f'int{v}_{tier}'))
            objective.append(int(reads[v])*tier*active)
        m.add_exactly_one(assignment)
    for tier, items in intervals.items():
        m.add_cumulative(items,[1]*len(items),2*tier-1)
    for live,tier,capacity in saturated:
        m.add(sum(chosen[v,tier] for v in live if (v,tier) in chosen)==capacity)
    m.add(sum(objective)<=cap)
    for g in identity:
        if minpos[g]!=maxpos[g]:
            m.add_hint(pos[g],anchor.index(g))
    trial=ea.canonicalize_ssa(ea.SSAProgram([ops[i] for i in anchor],base.outputs))
    amap,score,exact=ea.solve_tier_exact(trial,max_tier=last_tier,time_limit=2)
    assert score==665 and exact
    # An incumbent just above the cutoff provides an allocation hint.
    remap={g+32:j+32 for j,g in enumerate(anchor)}|{i:i for i in range(32)}
    for v in addresses:
        old=ea.addr_cost(amap[remap[v]])
        for tier in support[v]:
            m.add_hint(chosen[v,tier], int(tier==old))
    print('pins',pins,'precedences',edges,flush=True)
    solver=cp_model.CpSolver()
    solver.parameters.num_workers=1
    solver.parameters.max_time_in_seconds=seconds
    solver.parameters.random_seed=290
    status=solver.solve(m)
    print('windows',windows,'tiers',last_tier,'cap',cap,solver.status_name(status),
          'branches',solver.num_branches,flush=True)
    if status in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        order=tuple(sorted(identity,key=lambda g:solver.value(pos[g])))
        score,ir=allocate(order,True,5)
        assert score is not None and score<=cap
        span=order.index(q)-order.index(p)
        save(label,score,ir,order,dict(target=target,span=span,gain=q-p-span,
             crossing=96,separator=[100,126],region=[g for g in identity if order[g]!=g]))

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--cap',type=int,default=664)
    ap.add_argument('--seconds',type=int,default=35)
    ap.add_argument('--target',default='68:126')
    ap.add_argument('--dispatch',action='store_true')
    ap.add_argument('--pin',action='append',default=[])
    ap.add_argument('--edge',action='append',default=[])
    ap.add_argument('--label',default='window')
    ap.add_argument('windows')
    args=ap.parse_args()
    bounds=[tuple(map(int,w.split(':'))) for w in args.windows.split(',')]
    anchor=tuple(json.loads((W/'window_anchor.json').read_text())['order'])
    pins={}
    for pin in args.pin:
        g,lo,hi=map(int,pin.split(':'))
        pins[g]=(lo,hi)
    edges=[tuple(map(int,edge.split(':'))) for edge in args.edge]
    target=tuple(map(int,args.target.split(':')))
    joint(bounds,target,identity if args.dispatch else anchor,args.cap,args.seconds,
          pins,edges,args.label)
