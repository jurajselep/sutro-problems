"""Complete fixed product interleavings under exact per-cut tier capacities."""
import argparse
from collections import defaultdict

from ortools.sat.python import cp_model
from mandatory import must_cliques, shape, users
from seam import WORK, alloc, base, deps, ops, panels, release, uses

def solve(seam, products, cutoff, seconds, prefix):
    lo=panels[seam-1][-1]+1 if seam else 0
    hi=panels[seam+1][-1]+1
    while hi<len(ops) and ops[hi].code!="mul":
        hi+=1
    n,birth,end,reads,_,_=shape
    model=cp_model.CpModel()
    # done[i,t] tells whether i has executed among the first t operations.
    done={(i,t):model.new_bool_var(f"done_{i}_{t}") for i in range(lo,hi) for t in range(lo+1,hi)}
    def ran(i,t):
        return int(i<t) if i<lo or i>=hi or t<=lo or t>=hi else done[i,t]
    for t in range(lo+1,hi):
        model.add(sum(ran(i,t) for i in range(lo,hi))==t-lo)
        for i in range(lo,hi):
            model.add(ran(i,t)>=ran(i,t-1))
            for d in deps[i]:
                if d>=lo:
                    model.add(ran(i,t)<=ran(d,t-1))
        for a,b in zip(products,products[1:]):
            model.add(ran(b,t)<=ran(a,t-1))
    # The slot hi is implicit. Precedence there follows from predecessors
    # being forced into earlier slots by the constraints on their users.
    for i in range(lo,hi):
        for d in deps[i]:
            if d>=lo:
                model.add(ran(d,hi-1)==1)
    for a in products[:-1]:
        model.add(ran(a,hi-1)==1)
    targets=[]
    for tag,steps in uses.items():
        last=max(steps)
        if lo<=last<hi:
            flag=model.new_bool_var(f"early_{tag}")
            for i in set(steps):
                model.add(ran(i,last)==1).only_enforce_if(flag)
            targets.append(flag)
    model.add_bool_or(targets)

    tiers=[[model.new_bool_var(f"tier_{v}_{t}") for t in range(1,8)] for v in range(n)]
    for options in tiers:
        model.add_exactly_one(options)
    objective=sum(reads[v]*t*lit for v in range(n) for t,lit in enumerate(tiers[v],1))
    model.add(objective<=cutoff)
    for clique in must_cliques(lo,hi,products):
        for t in range(7):
            model.add(sum(tiers[v][t] for v in clique)<=2*t+1)
    for cut in range(lo+1,hi):
        slots=[[] for _ in range(7)]
        for v in range(n):
            begins=1 if birth[v]<=lo else ran(v-32,cut)
            if end[v]>hi:
                survives=1
            elif end[v]<=lo:
                continue
            else:
                remaining=[1-ran(i,cut) for i in set(users[v]) if i>=lo]
                if len(remaining)==1:
                    survives=remaining[0]
                else:
                    survives=model.new_bool_var(f"survives_{v}_{cut}")
                    model.add_max_equality(survives,remaining)
            if isinstance(begins,int) and begins==0 or isinstance(survives,int) and survives==0:
                continue
            for t,literal in enumerate(tiers[v]):
                if isinstance(begins,int) and isinstance(survives,int):
                    slots[t].append(literal)
                else:
                    active=model.new_bool_var(f"live_{v}_{cut}_{t}")
                    model.add_min_equality(active,[begins,survives,literal])
                    slots[t].append(active)
        for t in range(7):
            model.add(sum(slots[t])<=2*t+1)
    solver=cp_model.CpSolver()
    solver.parameters.num_workers=1
    solver.parameters.random_seed=214
    solver.parameters.max_time_in_seconds=seconds
    status=solver.solve(model)
    print("QUERY",seam,products,cutoff,solver.status_name(status),round(solver.wall_time,2),flush=True)
    if status not in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        return False
    order=(*range(lo),*sorted(range(lo,hi),key=lambda i: -sum(solver.value(ran(i,t)) for t in range(lo+1,hi))),*range(hi,len(ops)))
    assert tuple(i for i in order[lo:hi] if ops[i].code=="mul")==products
    assert release(order)
    trace=alloc.canonicalize_ssa(alloc.SSAProgram([ops[i] for i in order],base.outputs))
    selected=[next(t for t,lit in enumerate(tiers[v],1) if solver.value(lit))
              for v in [*range(32),*(i+32 for i in order)]]
    n,b,e,r,_,_=alloc.extract_liveness_and_cliques(trace)
    addr=alloc.color_tiers_fast(n,b,e,r,selected)
    ir=alloc.emit_ir_from_ssa(trace,addr)
    score=alloc.verify_and_score_ir(ir)
    assert score==solver.value(objective)
    (WORK/f"{prefix}.ir").write_text(ir)
    (WORK/f"{prefix}.order").write_text(" ".join(map(str,order))+"\n")
    print("WITNESS",seam,score,release(order),flush=True)
    return True

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("prefix")
    p.add_argument("--seam",type=int,required=True)
    p.add_argument("--table",default="ribbon")
    p.add_argument("--cutoff",type=int,default=665)
    p.add_argument("--seconds",type=float,default=9)
    p.add_argument("--limit",type=int,default=12)
    args=p.parse_args()
    count=0
    for line in (WORK/f"{args.table}.tab").read_text().splitlines():
        seam,bound,*products=map(int,line.split())
        if seam!=args.seam or bound>args.cutoff:
            continue
        count+=1
        if solve(seam,tuple(products),args.cutoff,args.seconds,f"{args.prefix}_{count}") and args.cutoff<665:
            break
        if count>=args.limit:
            break
