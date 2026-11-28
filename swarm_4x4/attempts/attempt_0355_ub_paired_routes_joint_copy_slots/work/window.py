"""Jointly schedule and color a coalesced donor window with CP-SAT."""
from collections import defaultdict
from math import isqrt
from pathlib import Path
import argparse

from ortools.sat.python import cp_model

from exchange import ea, make_case, valid, WORK


def solve(path, root, radius, width, cap, seconds, label):
    case = next(c for c in make_case(path) if c[2] == root)
    a,b,root,readers,nodes,cuts,span,outputs,old_addr = case
    nodes[a] = ea.SSAOp('copy',a,(root,))
    ordered = sorted(nodes)
    left = max(1,ordered.index(a)+1-radius)
    right = min(len(ordered),ordered.index(max(readers))+1+radius)
    model = cp_model.CpModel()
    pos = {v: model.NewIntVar(left,right,f'p{v}') if left<=i<=right else i
           for i,v in enumerate(ordered,1)}
    model.AddAllDifferent([p for p in pos.values() if not isinstance(p,int)])
    reads = defaultdict(list)
    for v,op in nodes.items():
        for s in op.srcs:
            reads[s].append(pos[v])
    for v in outputs:
        reads[v].append(len(nodes)+1)
    first = model.NewIntVar(left,right,'first')
    model.AddMinEquality(first,[pos[v] for v in readers])
    model.Add(first==pos[a]+1)
    tiers = {}
    ends = {}
    begin = {**dict.fromkeys(range(32),0),**pos}
    costs = []
    intervals = defaultdict(list)
    for v, start in begin.items():
        consumers = reads[v]
        assert consumers, v
        if all(isinstance(p,int) for p in consumers):
            end = max(consumers)
        else:
            end = model.NewIntVar(1,len(nodes)+1,f'e{v}')
            model.AddMaxEquality(end,consumers)
        ends[v] = end
        for read in consumers:
            model.Add(start<read)
        old_tier = isqrt(old_addr[v]-1)+1
        if isinstance(end,int) and end<left:
            menu = [old_tier]
        elif isinstance(start,int) and start>right and isinstance(end,int):
            menu = list(range(max(1,old_tier-width),min(7,old_tier+width)+1))
        elif v == a:
            menu = list(range(1,5))
        else:
            menu = list(range(max(1,old_tier-width),min(7,old_tier+width)+1))
        if isinstance(start,int) and isinstance(end,int):
            duration = end-start
        else:
            duration = model.NewIntVar(1,len(nodes)+1,f'd{v}')
            model.Add(duration==end-start)
        choices = {}
        for t in menu:
            if len(menu)==1:
                iv = model.NewIntervalVar(start,duration,end,f'i{v}_{t}')
                costs.append(t*len(consumers))
            else:
                present = model.NewBoolVar(f'x{v}_{t}')
                choices[t] = present
                iv = model.NewOptionalIntervalVar(start,duration,end,present,f'i{v}_{t}')
                costs.append(t*len(consumers)*present)
            intervals[t].append(iv)
        if choices:
            model.AddExactlyOne(list(choices.values()))
        tiers[v] = choices
    for tier,iv in intervals.items():
        model.AddCumulative(iv,[1]*len(iv),2*tier-1)
    model.Add(ends[a]-pos[a]<span)
    witnesses = []
    for v in nodes:
        if v==a or old_addr[v]==1 or 1 not in tiers[v]:
            continue
        p = begin[v]
        e = ends[v]
        plausible_start = p if isinstance(p,int) else left
        plausible_end = e if isinstance(e,int) else len(nodes)+1
        for cut in cuts:
            c = pos[cut]
            lo,hi = (c,c) if isinstance(c,int) else (left,right)
            if plausible_start>=hi or plausible_end<lo:
                continue
            witness = model.NewBoolVar(f'h{v}_{cut}')
            model.AddImplication(witness,tiers[v][1])
            model.Add(p<c).OnlyEnforceIf(witness)
            model.Add(e>=c).OnlyEnforceIf(witness)
            witnesses.append(witness)
    model.AddBoolOr(witnesses)
    cost = sum(costs)
    model.Add(cost<=cap)
    model.Minimize(cost)
    for i,v in enumerate(ordered,1):
        if not isinstance(pos[v],int):
            model.AddHint(pos[v],i)
    for v, choices in tiers.items():
        t = isqrt(old_addr[v]-1)+1
        for option,lit in choices.items():
            model.AddHint(lit,int(t==option))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds=seconds
    solver.parameters.num_search_workers=1
    solver.parameters.random_seed=355
    status=solver.Solve(model)
    print('result',solver.StatusName(status),solver.BestObjectiveBound(),solver.NumBranches(),flush=True)
    if status not in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        return
    order = sorted(ordered,key=lambda v:solver.Value(pos[v]))
    p = valid([nodes[v] for v in order],outputs)
    new_tiers = []
    for v in [*range(32),*order]:
        if tiers[v]:
            new_tiers.append(next(t for t in tiers[v] if solver.Value(tiers[v][t])))
        else:
            new_tiers.append(isqrt(old_addr[v]-1)+1)
    nV,birth,end,read,*_ = ea.extract_liveness_and_cliques(p)
    loc=ea.color_tiers_fast(nV,birth,end,read,new_tiers)
    ir=ea.emit_ir_from_ssa(p,loc)
    score=ea.verify_and_score_ir(ir)
    assert score==solver.ObjectiveValue()
    hit=[(v,cut) for v in nodes if v!=a and old_addr[v]!=1 and loc[order.index(v)+32]==1
         for cut in cuts if solver.Value(pos[v])<solver.Value(pos[cut])<=solver.Value(ends[v])]
    assert hit
    detail=dict(seed=str(path),replicas=case[:3],score=score,span=span,
                merged=(solver.Value(pos[a]),solver.Value(ends[a]),loc[order.index(a)+32]),
                exact=status==cp_model.OPTIMAL,hits=hit,order=order,cap=cap,left=left,right=right)
    print(detail,flush=True)
    (WORK/f'{label}.ir').write_text(ir)
    (WORK/f'{label}.txt').write_text(repr(detail)+'\n')


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('path',type=Path)
    parser.add_argument('root',type=int)
    parser.add_argument('--radius',type=int,default=2)
    parser.add_argument('--width',type=int,default=2)
    parser.add_argument('--cap',type=int,default=665)
    parser.add_argument('--seconds',type=int,default=40)
    parser.add_argument('--label',default='window')
    args=parser.parse_args()
    solve(**vars(args))
