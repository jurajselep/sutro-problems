"""Solve one boundary with monotone slot indicators and exact full-trace tier capacities."""
from collections import defaultdict
import argparse

from ortools.sat.python import cp_model
from seam import WORK, alloc, base, ops, panels, release, tags, uses

def solve(seam, anchor, radius, limit, cutoff, target, prefix):
    order = list(map(int,(WORK/f"{anchor}.order").read_text().split())) if anchor else list(range(len(ops)))
    baseline = {i: p+1 for p,i in enumerate(order)}
    left,right = panels[seam:seam+2]
    lo = panels[seam-1][-1]+1 if seam else 0
    hi = right[-1]+1
    while hi < len(ops) and ops[hi].code != "mul":
        hi += 1
    assert set(order[lo:hi]) == set(range(lo,hi))
    model=cp_model.CpModel()
    position = {}
    slots=defaultdict(list)
    for i in range(lo,hi):
        p=baseline[i]
        first,last=max(lo+1,p-radius),min(hi,p+radius)
        position[i]=model.new_int_var(first,last,f"position_{i}")
        model.add_hint(position[i],p)
        flags=[]
        for t in range(first,last+1):
            lit=model.new_bool_var(f"slot_{i}_{t}")
            model.add(position[i]==t).only_enforce_if(lit)
            flags.append(lit)
            slots[t].append(lit)
        model.add_exactly_one(flags)
    for items in slots.values():
        model.add_exactly_one(items)
    get=lambda i:position.get(i,i+1)
    for i in range(lo,hi):
        for src in ops[i].srcs:
            if src >= 32:
                model.add(get(src-32)<get(i))
    # A-B-A or B-A-B occurs exactly when a product from either panel is
    # strictly inside the range of the other panel's products.
    interior=[]
    for strand,other in ((left,right),(right,left)):
        first=model.new_int_var(lo+1,hi,"first_product")
        last=model.new_int_var(lo+1,hi,"last_product")
        model.add_min_equality(first,[get(i) for i in strand])
        model.add_max_equality(last,[get(i) for i in strand])
        for i in other:
            lit=model.new_bool_var(f"cross_{i}")
            model.add(first<get(i)).only_enforce_if(lit)
            model.add(get(i)<last).only_enforce_if(lit)
            interior.append(lit)
    model.add_bool_or(interior)
    alternatives=[]
    for tag, steps in uses.items():
        if target and tag != target:
            continue
        last=max(steps)
        if lo<=last<hi:
            early=model.new_bool_var(f"release_{tag}")
            for i in set(steps):
                model.add(get(i)<=last).only_enforce_if(early)
            alternatives.append(early)
    model.add_bool_or(alternatives)

    consumers=defaultdict(set)
    _, bc, ec, reads, _, _ = alloc.extract_liveness_and_cliques(base)
    actual=alloc.parse_ir_to_ssa((WORK / (f"{anchor}.ir" if anchor else "control.ir")).read_text())[1]
    actual={v:alloc.addr_cost(actual[v if v<32 else baseline[v-32]+31]) for v in range(len(bc))}
    allw = [[] for _ in range(7)]
    choices=[]
    cost=[]
    for v in range(len(bc)):
        birth=0 if v<32 else get(v-32)
        for i,op in enumerate(ops):
            if v in op.srcs:
                consumers[v].add(i)
        if v in base.outputs or not any(i in position for i in consumers[v]):
            end=ec[v]
        else:
            end=model.new_int_var(1,len(ops)+1,f"end_{v}")
            model.add_max_equality(end,[get(i) for i in sorted(consumers[v])])
            model.add_hint(end,max(baseline[i] for i in consumers[v]))
        duration=end-birth
        if not isinstance(duration,int):
            duration=model.new_int_var(1,len(ops)+1,f"duration_{v}")
            model.add(duration==end-birth)
        options=[model.new_bool_var(f"tier_{v}_{t}") for t in range(1,8)]
        model.add_exactly_one(options)
        choices.append(options)
        for tier,lit in enumerate(options,1):
            interval=model.new_optional_interval_var(birth,duration,end,lit,f"live_{v}_{tier}")
            allw[tier-1].append(interval)
            model.add_hint(lit,tier==actual[v])
            cost.append(reads[v]*tier*lit)
    for tier,items in enumerate(allw,1):
        model.add_cumulative(items,[1]*len(items),2*tier-1)
    model.add(sum(cost)<=cutoff)
    solver=cp_model.CpSolver()
    solver.parameters.max_time_in_seconds=limit
    solver.parameters.num_workers=1
    solver.parameters.random_seed=214
    status=solver.solve(model)
    print("STATUS", seam, anchor, radius, cutoff, target, solver.status_name(status),
          round(solver.wall_time,2), solver.num_branches,flush=True)
    if status not in (cp_model.FEASIBLE,cp_model.OPTIMAL):
        return
    full=tuple(sorted(range(len(ops)),key=lambda i: solver.value(get(i))))
    early=release(full)
    assert early and (not target or target in [tag for tag,_,_ in early])
    trace=alloc.canonicalize_ssa(alloc.SSAProgram([ops[i] for i in full],base.outputs))
    tiers=[next(t for t,l in enumerate(choices[v],1) if solver.value(l))
           for v in [*range(32),*(i+32 for i in full)]]
    n,b,e,r,_,_=alloc.extract_liveness_and_cliques(trace)
    place=alloc.color_tiers_fast(n,b,e,r,tiers)
    ir=alloc.emit_ir_from_ssa(trace,place)
    score=alloc.verify_and_score_ir(ir)
    assert score==solver.value(sum(cost))
    ir_name=f"{prefix}_{seam}_{radius}_{score}"
    (WORK/f"{ir_name}.ir").write_text(ir)
    (WORK/f"{ir_name}.order").write_text(" ".join(map(str,full))+"\n")
    print("WITNESS",ir_name,score,early,flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("prefix")
    p.add_argument("seam",type=int)
    p.add_argument("radius",nargs="+",type=int)
    p.add_argument("--anchor")
    p.add_argument("--seconds",type=float,default=15)
    p.add_argument("--cutoff",type=int,default=664)
    p.add_argument("--target",nargs=3)
    args=p.parse_args()
    target=tuple([args.target[0],*map(int,args.target[1:])]) if args.target else None
    for radius in args.radius:
        solve(args.seam,args.anchor,radius,args.seconds,args.cutoff,target,args.prefix)
