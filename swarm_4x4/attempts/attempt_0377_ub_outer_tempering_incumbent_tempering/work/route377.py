"""Jointly optimize replica routes, copy removal, and tiers at fixed arithmetic order."""
import argparse
from collections import defaultdict
from ortools.sat.python import cp_model
from packet377 import *

def solve(args):
    source = Path(args.source).read_text()
    prog, addresses = parse_ir_to_ssa(source)
    _, _, _, aliases = model(prog,tiles[args.tile])
    N = len(prog.ops)
    score = verify_and_score_ir(source)
    incumbent = score
    best_file = Path(args.output)
    best_file.write_text(source)
    m = cp_model.CpModel()
    horizon = N+1
    tiers = 7
    ids = range(32+N)
    homes = defaultdict(list)
    for v,origin in aliases.items():
        homes[origin].append(v)
    selection = {}
    present = {}
    event = defaultdict(list)
    objective = []
    read_as = defaultdict(list)
    for v in sorted(aliases):
        if v>=32:
            present[v] = m.NewBoolVar(f'copy_{v}')
            m.AddHint(present[v],1)
    birth = [0]*32 + list(range(1,N+1))
    x = [[m.NewBoolVar(f'x_{v}_{t}') for t in range(1,tiers+1)] for v in ids]
    tval = [m.NewIntVar(0,tiers,f'tier_{v}') for v in ids]
    for v in ids:
        m.Add(sum(x[v])==present.get(v,1))
        m.Add(tval[v] == sum(t*p for t,p in enumerate(x[v],1)))
        for t,p in enumerate(x[v],1):
            m.AddHint(p,int(addr_cost(addresses[v])==t))
    for op in prog.ops:
        at = birth[op.dest]
        for operand,orig in enumerate(op.srcs):
            if orig not in aliases:
                event[orig].append(at)
                objective.append(tval[orig])
                continue
            routes = []
            for v in homes[aliases[orig]]:
                if v>=op.dest:
                    continue
                q = m.NewBoolVar(f'read_{op.dest}_{operand}_{v}')
                if v in present:
                    m.AddImplication(q,present[v])
                m.AddHint(q,int(v==orig))
                routes.append(q)
                selection[op.dest,operand,v] = q
                event[v].append(at*q)
                read_as[v].append(q)
                price = m.NewIntVar(0,tiers,f'price_{op.dest}_{operand}_{v}')
                m.Add(price==tval[v]).OnlyEnforceIf(q)
                m.Add(price==0).OnlyEnforceIf(q.Not())
                objective.append(price)
            m.Add(sum(routes)==present.get(op.dest,1))
    for v in prog.outputs:
        event[v].append(horizon)
        objective.append(tval[v])
    for v in aliases:
        # Eliminate unused copies and guarantee that home inputs are represented.
        m.Add(sum(read_as[v])>=present.get(v,1))
    intervals = [[] for _ in range(tiers)]
    for v in ids:
        end = m.NewIntVar(birth[v],horizon,f'end_{v}')
        m.AddMaxEquality(end,[birth[v]]+event[v])
        size = m.NewIntVar(0,horizon-birth[v],f'size_{v}')
        m.Add(size==end-birth[v])
        for t in range(tiers):
            intervals[t].append(m.NewOptionalIntervalVar(birth[v],size,end,x[v][t],f'live_{v}_{t}'))
    for t,ivals in enumerate(intervals,1):
        m.AddCumulative(ivals,[1]*len(ivals),2*t-1)
    cost = sum(objective)
    m.Add(cost<=score)
    m.Minimize(cost)

    class Save(cp_model.CpSolverSolutionCallback):
        def on_solution_callback(self):
            nonlocal incumbent
            opt = int(self.ObjectiveValue())
            if opt>=incumbent:
                return
            selected = {(d,k):s for (d,k,s),b in selection.items() if self.Value(b)}
            seq = [SSAOp(o.code,o.dest,tuple(selected.get((o.dest,k),v) for k,v in enumerate(o.srcs))) for o in prog.ops if o.dest not in present or self.Value(present[o.dest])]
            out = canonicalize_ssa(SSAProgram(seq,prog.outputs))
            perm = list(range(32))+[o.dest for o in seq]
            n,births,ends,reads,_,_ = extract_liveness_and_cliques(out)
            tier_values = [self.Value(tval[v]) for v in perm]
            assert len(tier_values)==n and all(v>0 for v in tier_values)
            ir = emit_ir_from_ssa(out,color_tiers_fast(n,births,ends,reads,tier_values))
            assert verify_and_score_ir(ir)==opt
            incumbent = opt
            best_file.write_text(ir)
            print('best',opt,'copies',sum(o.code=='copy' for o in seq),flush=True)

    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds=args.seconds
    s.parameters.num_search_workers=args.threads
    s.parameters.random_seed=args.seed
    status = s.Solve(m,Save())
    print('done',s.StatusName(status),'best',incumbent,'bound',s.BestObjectiveBound(),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('tile',type=int)
    p.add_argument('source')
    p.add_argument('output')
    p.add_argument('--seed',type=int,default=377)
    p.add_argument('--seconds',type=float,default=110)
    p.add_argument('--threads',type=int,default=5)
    solve(p.parse_args())
