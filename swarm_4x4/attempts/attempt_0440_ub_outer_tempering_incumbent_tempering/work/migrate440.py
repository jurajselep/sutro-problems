"""Exact-tier migration of tile inputs around a fixed arithmetic order."""
import argparse
from ortools.sat.python import cp_model
from splice440 import *
from exact_alloc import color_tiers_fast

def run(args):
    raw=Path(args.input).read_text()
    p,addrs=parse_ir_to_ssa(raw)
    rows,inner,cols,_=tiles[args.tile]
    chosen={4*i+k for i,k in it.product(rows,inner)}|{16+4*k+j for k,j in it.product(inner,cols)}
    owners={i:i for i in chosen}
    steps=[]
    oldslots=defaultdict(set)
    for o in p.ops:
        if o.code=='copy' and o.srcs[0] in owners:
            owner=owners[o.srcs[0]]
            owners[o.dest]=owner
            oldslots[owner].add(len(steps))
        else:
            steps.append(SSAOp(o.code,o.dest,tuple(owners.get(v,v) for v in o.srcs)))
    p=canonicalize_ssa(SSAProgram(steps,p.outputs))
    n,birth,end,reads,_,_=extract_liveness_and_cliques(p)
    uses=defaultdict(set)
    for i,o in enumerate(p.ops):
        for v in set(o.srcs)&chosen:
            uses[v].add(i)
    score=verify_and_score_ir(raw)
    m=cp_model.CpModel()
    tiers=range(1,8)
    slots={v:sorted({i for s in uses[v]|oldslots[v]
                      for i in range(max(0,s-args.radius),s+1)
                      if i<end[v]}) for v in chosen}
    # Different phases at a gap represent before the copy and after it.
    # The source dies when the destination is written, so same-tier overlap
    # never occurs. Restrict to one migration at each gap.
    cap=defaultdict(list)
    copy_at=defaultdict(list)
    objective=[]
    segments={}
    tiers_of={}
    for v in range(n):
        if v in chosen:
            bounds=[birth[v]]+slots[v]+[end[v]]
        else:
            bounds=[birth[v],end[v]]
        sel=[]
        for j,(left,right) in enumerate(zip(bounds,bounds[1:])):
            one=[m.NewBoolVar(f't{v}_{j}_{t}') for t in tiers]
            m.AddExactlyOne(one)
            sel.append(one)
            if v not in chosen:
                for g in range(left,right):
                    for phase in (0,1):
                        for t,z in zip(tiers,one):
                            cap[g,phase,t].append(z)
                for t,z in zip(tiers,one):
                    objective.append(t*reads[v]*z)
                continue
            for t,z in zip(tiers,one):
                for g in range(left,right):
                    cap[g,1,t].append(z)
                for g in range(left+(j>0),right+(j<len(bounds)-2)):
                    cap[g,0,t].append(z)
                objective.append(t*sum(left<=u<right for u in uses[v])*z)
        if v not in chosen:
            tiers_of[v]=sel[0]
            continue
        segments[v]=sel
        for j,slot in enumerate(slots[v]):
            change=m.NewBoolVar(f'copy{v}_{slot}')
            copy_at[slot].append(change)
            for t,a,b in zip(tiers,sel[j],sel[j+1]):
                m.Add(a==b).OnlyEnforceIf(change.Not())
                m.Add(a+b<=1).OnlyEnforceIf(change)
                read=m.NewBoolVar(f'copyread{v}_{slot}_{t}')
                m.AddMultiplicationEquality(read,[a,change])
                objective.append(t*read)
    for (g,phase,t),load in cap.items():
        if len(load)>2*t-1:
            m.Add(sum(load)<=2*t-1)
    for switches in copy_at.values():
        if len(switches)>1:
            m.AddAtMostOne(switches)
    print('slots',[(v,len(slots[v])) for v in sorted(chosen)],'baseline',score,flush=True)
    m.Minimize(sum(objective))
    m.Add(sum(objective)<score)
    class Result(cp_model.CpSolverSolutionCallback):
        def on_solution_callback(self):
            tier={v:next(t for t,z in zip(tiers,zs) if self.Value(z)) for v,zs in tiers_of.items()}
            assignment={v:[next(t for t,z in zip(tiers,zs) if self.Value(z)) for zs in seq]
                        for v,seq in segments.items()}
            state={v:v for v in chosen}
            tier.update({v:ts[0] for v,ts in assignment.items()})
            relays=defaultdict(list)
            for v in chosen:
                for slot,a,b in zip(slots[v],assignment[v],assignment[v][1:]):
                    if a!=b:
                        relays[slot].append((v,b))
            out=[]
            for i,o in enumerate(p.ops):
                for v,t in relays[i]:
                    r=n+len(out)
                    out.append(SSAOp('copy',r,(state[v],)))
                    tier[r]=t
                    state[v]=r
                out.append(SSAOp(o.code,o.dest,tuple(state.get(s,s) for s in o.srcs)))
            q=canonicalize_ssa(SSAProgram(out,p.outputs))
            qt=[tier[v] for v in list(range(32))+[o.dest for o in out]]
            nn,bb,ee,rr,_,_=extract_liveness_and_cliques(q)
            assert len(qt)==nn
            ir=emit_ir_from_ssa(q,color_tiers_fast(nn,bb,ee,rr,qt))
            cost=verify_and_score_ir(ir)
            assert cost==round(self.ObjectiveValue()),(cost,self.ObjectiveValue())
            print('witness',cost,'moves',sum(map(len,relays.values())),flush=True)
            Path(args.output).write_text(ir)
    solver=cp_model.CpSolver()
    solver.parameters.max_time_in_seconds=args.seconds
    solver.parameters.num_search_workers=3
    solver.parameters.random_seed=440
    result=solver.Solve(m,Result())
    print('done',solver.StatusName(result),solver.BestObjectiveBound(),flush=True)

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('tile',type=int)
    a.add_argument('input')
    a.add_argument('output')
    a.add_argument('--seconds',type=float,default=90)
    a.add_argument('--radius',type=int,default=2)
    run(a.parse_args())
