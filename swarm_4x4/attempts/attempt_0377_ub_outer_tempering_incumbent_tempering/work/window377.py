"""Exact joint order and tier model for one seam of the fused tile."""
import argparse
from collections import defaultdict
from ortools.sat.python import cp_model
from fused377 import *

def optimize(args):
    data = Path(args.source).read_text()
    p, oldaddrs = parse_ir_to_ssa(data)
    n,birth,end,reads,_,_ = extract_liveness_and_cliques(p)
    lo,hi = args.lower,args.upper
    assert 1<=lo<=hi<=len(p.ops)
    old_tier = {v:addr_cost(a) for v,a in oldaddrs.items()}
    incumbent = verify_and_score_ir(data)
    best = incumbent
    model = cp_model.CpModel()
    rank = [0]*32 + [model.NewIntVar(lo,hi,f'pos_{j}') if lo<=j<=hi else j for j in range(1,len(p.ops)+1)]
    moving = [j for j in range(32,n) if lo<=birth[j]<=hi]
    model.AddAllDifferent([rank[j] for j in moving])
    for op in p.ops:
        for s in op.srcs:
            if s in moving or op.dest in moving:
                model.Add(rank[op.dest]>=rank[s]+1)
    users = defaultdict(list)
    for op in p.ops:
        for s in op.srcs:
            users[s].append(op.dest)
    output = set(p.outputs)
    horizon = len(p.ops)+1
    caps = [[] for _ in range(7)]
    costs = []
    choices = {}
    for v in range(n):
        a = rank[v]
        z = end[v]
        if v not in output and any(j in moving for j in users[v]):
            z = model.NewIntVar(1,horizon,f'end_{v}')
            model.AddMaxEquality(z,[rank[x] for x in users[v]])
            model.AddHint(z,end[v])
        if isinstance(a,int) and isinstance(z,int):
            span = z-a
        else:
            span = model.NewIntVar(1,horizon,f'span_{v}')
            model.Add(span==z-a)
            model.AddHint(span,end[v]-birth[v])
        # Restrict recoloring to intervals that touch this window.
        if end[v]<lo or birth[v]>hi:
            t = old_tier[v]
            choices[v] = [int(i==t) for i in range(1,8)]
            if end[v]>birth[v]:
                caps[t-1].append(model.NewIntervalVar(a,span,z,f'fixed_{v}'))
            costs.append(reads[v]*t)
        else:
            xs = [model.NewBoolVar(f't_{v}_{t}') for t in range(1,8)]
            model.AddExactlyOne(xs)
            for t,q in enumerate(xs,1):
                caps[t-1].append(model.NewOptionalIntervalVar(a,span,z,q,f'live_{v}_{t}'))
                model.AddHint(q,int(old_tier[v]==t))
                costs.append(reads[v]*t*q)
            choices[v] = xs
    for t, ivs in enumerate(caps,1):
        model.AddCumulative(ivs,[1]*len(ivs),2*t-1)
    for v in moving:
        model.AddHint(rank[v],birth[v])
    model.Add(sum(costs)<=incumbent)
    model.Minimize(sum(costs))
    Path(args.output).write_text(data)
    class Save(cp_model.CpSolverSolutionCallback):
        def on_solution_callback(self):
            nonlocal best
            score = round(self.ObjectiveValue())
            if score>=best:
                return
            order = sorted(range(32,n),key=lambda v:self.Value(rank[v]))
            out = canonicalize_ssa(SSAProgram([p.ops[v-32] for v in order],p.outputs))
            nn,bb,ee,rr,_,_=extract_liveness_and_cliques(out)
            tt = [next(t for t,q in enumerate(choices[v],1) if self.Value(q)) for v in list(range(32))+order]
            ir = emit_ir_from_ssa(out,color_tiers_fast(nn,bb,ee,rr,tt))
            assert verify_and_score_ir(ir)==score
            best=score
            Path(args.output).write_text(ir)
            print('best',best,flush=True)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = args.seconds
    solver.parameters.num_search_workers = args.threads
    solver.parameters.random_seed = 377
    result = solver.Solve(model,Save())
    print('done',solver.StatusName(result),'best',best,'bound',solver.BestObjectiveBound(),'window',lo,hi,flush=True)
    out,_=parse_ir_to_ssa(Path(args.output).read_text())
    ir,score,exact=measure(out,limit=8)
    if ir and score<=best:
        Path(args.output).write_text(ir)
        print('fixed trace',score,exact,flush=True)

if __name__=='__main__':
    q=argparse.ArgumentParser()
    q.add_argument('source')
    q.add_argument('output')
    q.add_argument('lower',type=int)
    q.add_argument('upper',type=int)
    q.add_argument('--seconds',type=float,default=75)
    q.add_argument('--threads',type=int,default=3)
    optimize(q.parse_args())
