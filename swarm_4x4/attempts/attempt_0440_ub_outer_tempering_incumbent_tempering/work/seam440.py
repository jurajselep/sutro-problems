"""Joint seam model. The solver selects a signed decoder reassociation,
retimes exterior products and copies, and assigns exact per-tier capacity.
"""
import argparse
from collections import defaultdict
from ortools.sat.python import cp_model
from splice440 import *

LINEAR = ('add','sub')

def signed(op, side):
    return -1 if op.code=='sub' and side==1 else 1

def classify_parts(p, idx=1):
    forms = {v:frozenset((v,)) for v in range(32)}
    tile = set()
    exterior = set()
    copies = set()
    rows,inner,cols,_ = tiles[idx]
    a = {4*i+k for i,k in it.product(rows,inner)}
    b = {16+4*k+j for k,j in it.product(inner,cols)}
    for o in p.ops:
        if o.code=='copy' and o.srcs[0] in forms:
            copies.add(o.dest)
        if o.code=='mul':
            x,y = (forms[v] for v in o.srcs)
            if (x<=a and y<=b) or (y<=a and x<=b):
                tile.add(o.dest)
            else:
                exterior.add(o.dest)
        elif any(s in tile for s in o.srcs):
            tile.add(o.dest)
        elif all(s in forms for s in o.srcs):
            forms[o.dest] = frozenset.union(*(forms[s] for s in o.srcs))
    return tile, exterior, copies

def alternatives(p, idx=1):
    bydest = {o.dest:o for o in p.ops}
    users = defaultdict(list)
    for o in p.ops:
        for v in o.srcs:
            users[v].append(o.dest)
    tile, exterior, copies = classify_parts(p, idx)
    for outer in p.ops:
        if outer.code not in LINEAR or outer.dest not in tile:
            continue
        for side, v in enumerate(outer.srcs):
            if v not in bydest or len(users[v])!=1 or v in p.outputs:
                continue
            inner = bydest[v]
            if inner.code not in LINEAR:
                continue
            leaves = inner.srcs+(outer.srcs[1-side],)
            if len(set(leaves))!=3 or not (set(leaves)&exterior and set(leaves)&tile):
                continue
            signs = tuple(signed(outer,side)*signed(inner,j) for j in range(2))+(signed(outer,1-side),)
            options = [(inner,outer)]
            for i,j in it.combinations(range(3),2):
                k=3-i-j
                x,y,z=(leaves[q] for q in (i,j,k))
                sx,sy,sz=(signs[q] for q in (i,j,k))
                orientations = [(sx,'add',(x,y))] if sx==sy else [(sx,'sub',(x,y)),(sy,'sub',(y,x))]
                for sign, code, sources in orientations:
                    if sign==sz==-1:
                        continue
                    first = SSAOp(code,v,sources)
                    second = SSAOp('add' if sign==sz else 'sub',outer.dest,
                                   (v,z) if sign==1 else (z,v))
                    if (first,second) not in options:
                        options.append((first,second))
            yield options,exterior,copies

def optimize(p, oldaddrs, choices, exterior, copies, score, seconds, width, seed, out, pin):
    output = set(p.outputs)
    n = 32+len(p.ops)
    bydest = {o.dest:o for o in p.ops}
    arm,root = choices[0]
    pivot = {arm.dest,root.dest}
    leaves = set(s for branch in choices for o in branch for s in o.srcs)-pivot
    ext = leaves & exterior
    staging = {s for v in ext for s in bydest[v].srcs if s in copies}
    # Include every user of a staging copy in the retiming neighborhood.
    groups = {o.dest for o in p.ops if set(o.srcs)&staging}
    focused = pivot | leaves | staging | groups
    def near(v):
        return min(abs(v-z) for z in focused)
    # Disconnected position bands keep unrelated operations pinned, even
    # when a copy was created far before its last consumer.
    free = {v for v in range(32,n) if near(v)<=width}
    m = cp_model.CpModel()
    ranks = {v:0 for v in range(32)}
    for v in range(32,n):
        if v in free:
            reach = sorted(k-31 for k in free if abs(v-k)<=2*width+3 or (v in pivot|ext|staging and k in focused))
            ranks[v] = m.NewIntVarFromDomain(cp_model.Domain.FromValues(reach),f'p{v}')
            m.AddHint(ranks[v],v-31)
        else:
            ranks[v] = v-31
    m.AddAllDifferent([ranks[v] for v in sorted(free)])
    selected = [m.NewBoolVar(f'arm{i}') for i in range(len(choices))]
    m.AddExactlyOne(selected)
    for i,s in enumerate(selected):
        m.AddHint(s,int(i==0))
    users = defaultdict(list)
    rc = defaultdict(list)
    for o in p.ops:
        if o.dest in pivot:
            continue
        for s in o.srcs:
            users[s].append(ranks[o.dest])
            rc[s].append(1)
            if o.dest in free or s in free:
                m.Add(ranks[o.dest]>ranks[s])
    for t,branch in zip(selected,choices):
        for o in branch:
            for s in o.srcs:
                m.Add(ranks[o.dest]>ranks[s]).OnlyEnforceIf(t)
                end = m.NewIntVar(0,len(p.ops),f'use_{s}_{o.dest}_{t.Index()}')
                m.Add(end==ranks[o.dest]).OnlyEnforceIf(t)
                m.Add(end==0).OnlyEnforceIf(t.Not())
                users[s].append(end)
                rc[s].append(t)
    occ = [[] for _ in range(7)]
    costs = []
    color = {}
    exit_rank = len(p.ops)+1
    for v in range(n):
        a = ranks[v]
        if v in output:
            end = exit_rank
            rc[v].append(1)
        elif all(isinstance(x,int) for x in users[v]):
            end = max(users[v])
        else:
            end = m.NewIntVar(1,exit_rank,f'e{v}')
            m.AddMaxEquality(end,users[v])
        if isinstance(a,int) and isinstance(end,int):
            span = end-a
        else:
            span = m.NewIntVar(1,exit_rank,f'life{v}')
            m.Add(span==end-a)
        orig = addr_cost(oldaddrs[v])
        fixed_color = pin and v not in free and all(isinstance(u,int) for u in users[v]) and not any(v-31 <= w-31 < end if v>=32 else w-31 < end for w in free)
        for t in range(1,8):
            z = m.NewBoolVar(f't{v}_{t}')
            color[v,t] = z
            m.AddHint(z,int(orig==t))
            if fixed_color:
                m.Add(z==int(orig==t))
            occ[t-1].append(m.NewOptionalIntervalVar(a,span,end,z,f'i{v}_{t}'))
            static = sum(x for x in rc[v] if isinstance(x,int))
            if static:
                costs.append(t*static*z)
            dynamic = [x for x in rc[v] if not isinstance(x,int)]
            if dynamic:
                for trigger in set(dynamic):
                    both = m.NewBoolVar(f'r{v}_{t}_{trigger.Index()}')
                    m.AddMultiplicationEquality(both,[trigger,z])
                    costs.append(t*dynamic.count(trigger)*both)
        m.AddExactlyOne(color[v,t] for t in range(1,8))
    for t,ivs in enumerate(occ,1):
        m.AddCumulative(ivs,[1]*len(ivs),2*t-1)
    value=sum(costs)
    m.Add(value<=score-int(not pin))
    m.Minimize(value)
    print('seam',sorted(pivot), 'ext',sorted(ext),'copies',sorted(staging),
          'arms',len(choices),'free',len(free),flush=True)

    class Save(cp_model.CpSolverSolutionCallback):
        def on_solution_callback(self):
            branch = next(i for i,z in enumerate(selected) if self.Value(z))
            defs = bydest | {o.dest:o for o in choices[branch]}
            order = sorted(range(32,n),key=lambda v:self.Value(ranks[v]))
            witness = canonicalize_ssa(SSAProgram([defs[v] for v in order],p.outputs))
            nn,bb,ee,rr,_,_=extract_liveness_and_cliques(witness)
            tiers=[next(t for t in range(1,8) if self.Value(color[v,t])) for v in list(range(32))+order]
            from exact_alloc import color_tiers_fast
            ir = emit_ir_from_ssa(witness,color_tiers_fast(nn,bb,ee,rr,tiers))
            result = verify_and_score_ir(ir)
            assert result == round(self.ObjectiveValue())
            if result>=score:
                return
            print('witness',result,'branch',branch,flush=True)
            out.write_text(ir)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_search_workers = 3
    solver.parameters.random_seed = seed
    stat = solver.Solve(m,Save())
    print('done',solver.StatusName(stat),solver.ObjectiveValue(),solver.BestObjectiveBound(),flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('source')
    ap.add_argument('prefix')
    ap.add_argument('--width',type=int,default=2)
    ap.add_argument('--seconds',type=float,default=22)
    ap.add_argument('--seam',type=int)
    ap.add_argument("--tile",type=int,default=1)
    ap.add_argument("--pin",action="store_true")
    args=ap.parse_args()
    ir=Path(args.source).read_text()
    p,addrs=parse_ir_to_ssa(ir)
    for i,(arms,ext,copies) in enumerate(alternatives(p,args.tile)):
        if args.seam is None or i==args.seam:
            optimize(p,addrs,arms,ext,copies,verify_and_score_ir(ir),args.seconds,args.width,440+i,Path(f'{args.prefix}_{i}.ir'), args.pin)
