"""Jointly solve two endpoint neighborhoods with an explicit slot handover."""
import argparse
from ast import literal_eval
from collections import Counter, defaultdict
from pathlib import Path
import sys

from ortools.sat.python import cp_model

WORK = Path(__file__).resolve().parent
sys.path.insert(0,str(next(WORK.parents[1].glob('attempt_0119*/work'))))
from coalesce import ea, graph, pairs, valid
from force_slot import allocator

def model_case(base, layout, a, b, radius, seconds, cap, max_tier, competitor_kind, guide, fixed):
    roots, uses = graph(base)
    _, starts, stops, *_ = ea.extract_liveness_and_cliques(base)
    span = max(stops[a]-starts[a], stops[b]-starts[b])
    consumers = sorted({v for v,_ in uses[a]+uses[b]} - {a,b})
    if any(v >= len(base.ops)+32 for v in consumers):
        return
    old_slot_ops = set(range(a, max(u for u,_ in uses[a]))) - {a,b}
    anchors = old_slot_ops or {a-1}
    nodes = {op.dest:op for op in base.ops if op.dest not in (a,b)}
    raw = [ea.SSAOp(op.code,op.dest,tuple(a if s==b else s for s in op.srcs))
           for op in nodes.values()]
    offset = next(j for j,op in enumerate(raw) if op.dest==consumers[0])
    byid={op.dest:op for op in raw}
    raw=[byid[v] for v in guide['order']]
    offset=min(i for i,op in enumerate(raw) if op.dest in consumers)
    raw.insert(offset,ea.SSAOp('copy',a,(roots[a],)))
    centers = [min(guide['cuts'])+1, max(i for i,op in enumerate(raw,1) if op.dest in consumers)]
    n = len(raw)
    m = cp_model.CpModel()
    positions = {}
    bounds = {}
    free = set()
    for j,op in enumerate(raw,1):
        if any(abs(j-c) <= radius for c in centers):
            free.add(j)
    for j,op in enumerate(raw,1):
        lo = min((k for k in free if j-radius <= k <= j+radius),default=j)
        hi = max((k for k in free if j-radius <= k <= j+radius),default=j)
        if j not in free or op.dest==guide['predecessor']:
            lo = hi = j
        positions[op.dest] = m.NewIntVar(lo,hi,f'pos{op.dest}') if lo != hi else j
        bounds[op.dest] = (lo,hi)
    m.AddAllDifferent([positions[op.dest] for j,op in enumerate(raw,1) if j in free])
    reads = Counter(base.outputs)
    readers = defaultdict(list)
    for op in raw:
        for s in op.srcs:
            reads[s] += 1
            readers[s].append(op.dest)
            if s in positions:
                m.Add(positions[s] < positions[op.dest])
    end, start, duration, tiers = {}, {}, {}, {}
    for v in reads:
        start[v] = positions.get(v,0)
        if v in base.outputs:
            end[v] = n+1
        else:
            ends = [positions[u] for u in readers[v]]
            lo = max(bounds[u][0] for u in readers[v])
            hi = max(bounds[u][1] for u in readers[v])
            end[v] = m.NewIntVar(lo,hi,f'end{v}') if lo!=hi else lo
            if lo != hi:
                m.AddMaxEquality(end[v],ends)
        if isinstance(start[v],int) and isinstance(end[v],int):
            duration[v] = end[v]-start[v]
        else:
            duration[v] = m.NewIntVar(1,n+1,f'span{v}')
            m.Add(duration[v] == end[v]-start[v])
        tiers[v] = [m.NewBoolVar(f't{v}_{i+1}') for i in range(max_tier)]
        m.AddExactlyOne(tiers[v])
    m.Add(duration[a] < span)
    for i in range(max_tier):
        intervals = [m.NewOptionalIntervalVar(start[v],duration[v],end[v],tiers[v][i],f'i{v}_{i}')
                     for v in reads]
        m.AddCumulative(intervals,[1]*len(intervals),2*i+1)
    choices = []
    for cut in guide['cuts'][1:]:
        for v,*_ in guide['occupants']:
            hit = m.NewBoolVar(f'hit{cut}_{v}')
            m.AddImplication(hit,tiers[v][0])
            m.Add(start[v] <= cut).OnlyEnforceIf(hit)
            m.Add(cut < end[v]).OnlyEnforceIf(hit)
            choices.append((cut,v,hit))
    m.AddBoolOr([hit for _,_,hit in choices])
    cost = sum(reads[v]*(i+1)*x for v,ts in tiers.items() for i,x in enumerate(ts))
    m.Add(cost <= cap)
    m.Minimize(cost)
    initial = valid(raw,base.outputs)
    if initial is not None:
        initial_layout,_,_ = ea.solve_tier_exact(initial, max_tier=max_tier,time_limit=0.5)
        for j,op in enumerate(raw,1):
            if not isinstance(positions[op.dest],int):
                m.AddHint(positions[op.dest],j)
        if initial_layout:
            # Use the exact forced starting coloring as the seed and
            # optionally pin tiers of values disjoint from both windows.
            initial_layout,_,_ = allocator(ea)(initial,
                 eligible=tuple(i for _,i,*_ in guide['occupants']),max_tier=max_tier,time_limit=2)
            old_to_new = {op.dest:j for j,op in enumerate(raw,32)} | {v:v for v in range(32)}
            for v,ts in tiers.items():
                t = ea.addr_cost(initial_layout[old_to_new[v]])
                if fixed:
                    v_lo = bounds[v][0] if v in bounds else 0
                    e_hi = max((bounds[u][1] for u in readers[v]), default=n+1)
                    if v in base.outputs:
                        e_hi=n+1
                    if all(e_hi<=c-radius or v_lo>=c+radius for c in centers):
                        m.Add(ts[t-1]==1)
                for i,x in enumerate(ts,1):
                    m.AddHint(x,int(i==t))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_search_workers = 1
    solver.parameters.random_seed = 292
    status = solver.Solve(m)
    print('solver',roots[a],radius,max_tier,cap,competitor_kind,solver.StatusName(status),
          round(solver.WallTime(),2),solver.NumBranches(),solver.BestObjectiveBound(),flush=True)
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return
    arranged = sorted(raw,key=lambda op:solver.Value(positions[op.dest]))
    proposal = valid(arranged,base.outputs)
    _, birth, end, weights, *_ = ea.extract_liveness_and_cliques(proposal)
    new = {op.dest:i for i,op in enumerate(arranged,32)} | {i:i for i in range(32)}
    group = [0]*len(weights)
    for v,ts in tiers.items():
        group[new[v]] = next(i for i,x in enumerate(ts,1) if solver.Value(x))
    selected = [(q,v,new[v],q) for q,v,hit in choices if solver.Value(hit)]
    eligible = set()
    for q,v,hit in choices:
        cut = q
        if birth[new[v]] <= cut < end[new[v]]:
            eligible.add(new[v])
    physical = ea.color_tiers_fast(len(weights),birth,end,weights,group)
    score = int(solver.ObjectiveValue())
    exact_layout,exact_score,optimal = allocator(ea)(proposal, eligible=eligible, cutoff=score+1,
                                                      max_tier=8,time_limit=2)
    if exact_layout:
        score,physical=exact_score,exact_layout
    selected = [(q,v,new[v],q) for q,v,hit in choices
                if new[v] in eligible and physical[new[v]]==1
                and birth[new[v]]<=q<end[new[v]]]
    assert selected and end[new[a]]-birth[new[a]] < span
    ir = ea.emit_ir_from_ssa(proposal,physical)
    assert ea.verify_and_score_ir(ir) == score
    details = {'root':roots[a], 'seed_pair':(a,b), 'seed_intervals':[(layout[v],starts[v],stops[v]) for v in (a,b)],
               'merge':(new[a],physical[new[a]],birth[new[a]],end[new[a]]), 'slot':selected,
               'occupants':[(newv,birth[newv],end[newv]) for q,v,newv,cut in selected],
               'order':[op.dest for op in arranged], 'score':score, 'exact':optimal}
    return score, ir, details

def main():
    p=argparse.ArgumentParser()
    p.add_argument('seed')
    p.add_argument('roots', type=int,nargs='+')
    p.add_argument('--radii', type=int,nargs='+',default=[3,5])
    p.add_argument('--seconds',type=float,default=4)
    p.add_argument('--tier',type=int,default=7)
    p.add_argument('--cap',type=int,default=665)
    p.add_argument('--kind',default='all')
    p.add_argument('--label',default='joint')
    p.add_argument('--guide',required=True)
    p.add_argument('--fixed',action='store_true')
    args=p.parse_args()
    guide=literal_eval(Path(args.guide).read_text())
    seed=Path(args.seed).read_text()
    base,layout=ea.parse_ir_to_ssa(seed)
    assert ea.verify_and_score_ir(seed) == 665
    roots,_=graph(base)
    best=args.cap
    for radius in args.radii:
        for a,b in pairs(base):
            if roots[a] not in args.roots or layout[a]!=1:
                continue
            result=model_case(base,layout,a,b,radius,args.seconds,best,args.tier,args.kind,guide,args.fixed)
            if result:
                score,ir,details=result
                best=score
                print('witness',details,flush=True)
                stem=f'{args.label}_{roots[a]}_{radius}_{score}'
                (WORK/f'{stem}.ir').write_text(ir)
                (WORK/f'{stem}.txt').write_text(repr(details))

if __name__=='__main__':
    main()
