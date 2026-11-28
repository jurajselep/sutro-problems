"""Generate tiered copy-tree columns by subset dynamic programming."""
import argparse
from collections import Counter, defaultdict
import ctypes
import json
from pathlib import Path
import random
import time

from pilot import ea, W
from numpy.ctypeslib import ndpointer
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import coo_matrix, csr_matrix, vstack

TIERS = 8
SCALE = 1024
CAP = np.arange(1, 2*TIERS, 2)
PRICE = ctypes.CDLL(str(W/"route_dp.so")).price_route
int_array = ndpointer(dtype=np.int32, flags="C_CONTIGUOUS")
PRICE.argtypes = [ctypes.c_int]*4 + [int_array]*5


def route_data(pg, phys, dense, quadratic):
    root = {i:i for i in range(32)}
    starts = {i:0 for i in range(32)}
    uses, old_nodes, fixed_slots = defaultdict(list), defaultdict(list), defaultdict(list)
    arithmetic, pool = {}, set()
    tick = 0
    for op in pg.ops:
        if dense == "all" or (dense == "arith" and op.code != "copy"):
            tick += 1
            pool.add(tick)
        tick += 1
        starts[op.dest] = tick
        if op.code == "copy":
            r = root[op.srcs[0]]
            root[op.dest] = r
            old_nodes[r].append((op.dest,op.srcs[0]))
            fixed_slots[r].append(tick)
        else:
            root[op.dest] = op.dest
            arithmetic[tick] = op
            for src in op.srcs:
                uses[root[src]].append((tick, src))
    tick += 1
    pool.add(tick)
    tick += 1
    for src in pg.outputs:
        uses[root[src]].append((tick, src))
    horizon = tick + 1
    groups = list(uses)
    data = []
    for r in groups:
        times, original = zip(*uses[r])
        assert len(set(times)) == len(times)
        demands = np.zeros(horizon, np.int32)
        demands[list(times)] = 1 << np.arange(len(times))
        allowed = np.zeros(horizon, np.int32)
        if r < 32 or quadratic:
            allowed[list(t for t in pool if starts[r] < t < times[-1])] = 1
        allowed[fixed_slots[r]] = 1
        nodes = [r] + [d for d,_ in old_nodes[r]]
        lookup = {v:i for i,v in enumerate(nodes)}
        parent = [-1] + [lookup[s] for _,s in old_nodes[r]]
        children = defaultdict(list)
        for v,p in zip(nodes[1:],parent[1:]):
            children[nodes[p]].append(starts[v])
        baseline = []
        for i,v in enumerate(nodes):
            mask = sum(1<<j for j,s in enumerate(original) if s==v)
            reads = children[v] + [times[j] for j in range(len(times)) if mask & (1<<j)]
            baseline.append((starts[v],max(reads),ea.addr_cost(phys[v]),parent[i],len(reads),mask))
        data.append((r, starts[r], times, demands, allowed, tuple(baseline)))
    return data, arithmetic, root, horizon


def solve(args, pg=None, phys=None, prices_out=None, stats=None):
    start = time.monotonic()
    deadline = start + args.seconds
    if pg is None:
        pg, phys = ea.parse_ir_to_ssa(Path(args.input).read_text())
    data, arithmetic, root, horizon = route_data(pg,phys,args.slots,args.quadratic)
    n = len(data)
    pool = []
    seen = set()
    count = Counter()
    def log(**record):
        if not getattr(args,"quiet",False):
            print(json.dumps(dict(seconds=round(time.monotonic()-start,3), **record)),flush=True)
    def add(g, col):
        if (g,col) in seen:
            count["repeated_columns"]+=1
            return
        seen.add((g,col))
        pool.append((g,col))
        count["distinct_columns"]+=1
    for g,(_,birth,times,_,_,old) in enumerate(data):
        add(g, old)
        for tier in range(1, TIERS+1):
            add(g, ((birth,times[-1],tier,-1,len(times),(1<<len(times))-1),))
    count["setup_columns"] = len(pool)
    rhs = np.r_[np.ones(n), np.zeros(TIERS*horizon)]
    rhs[n::horizon] = CAP
    slack = np.arange(TIERS*horizon)
    shifted = slack[slack % horizon != horizon-1]
    m = len(rhs)
    slack_matrix = coo_matrix(
        (np.r_[np.ones(len(slack)),-np.ones(len(shifted))],
         (n+np.r_[slack,shifted+1], np.r_[slack,shifted])),
        shape=(m,len(slack)))
    from scipy.sparse import hstack
    entries_r, entries_c, entries_v, costs = [], [], [], []
    def matrix():
        for j in range(len(costs),len(pool)):
            g,col = pool[j]
            entries_r.append(g)
            entries_c.append(j)
            entries_v.append(1)
            cost = 0
            for a,b,t,_,reads,_ in col:
                offset = n+(t-1)*horizon
                entries_r.extend((offset+a, offset+b))
                entries_c.extend((j,j))
                entries_v.extend((1,-1))
                cost += t*reads
            costs.append(cost)
        main = coo_matrix((entries_v,(entries_r,entries_c)),shape=(m,len(pool)))
        return hstack((main,slack_matrix),format="csc"), np.r_[costs,np.zeros(len(slack))]
    log(phase="setup",horizon=horizon,groups=n,columns=len(pool),slots=args.slots,quadratic=args.quadratic)
    out = np.zeros((horizon*16,6),np.int32)
    length = np.zeros(1,np.int32)
    zero = np.zeros((horizon,TIERS),np.int32)
    unresolved = True
    alternative = getattr(args,"alternative",False)
    target = 664 if alternative else 663
    certified = None
    iteration=0
    while time.monotonic()<deadline-args.mip:
        a,c=matrix()
        lp=linprog(c,A_eq=a,b_eq=rhs,bounds=(0,None),method="highs-ds")
        assert lp.success, lp.message
        dual=lp.eqlin.marginals
        grid=np.rint(SCALE*dual[n:].reshape(TIERS,horizon)).astype(np.int32)
        grid=np.minimum.accumulate(np.minimum(grid[:,::-1],0),axis=1)[:,::-1]
        prices=zero.copy()
        prices[:-1]=np.diff(grid,axis=1).T
        prices[-1]=-grid[:,-1]
        if prices_out is not None:
            prices_out[:] = [grid.copy()]
        alpha = []
        before = len(pool)
        for g,(_,birth,times,demand,allowed,old) in enumerate(data):
            val = PRICE(horizon,birth,len(times),SCALE,demand,allowed,prices,out,length)
            col = tuple(map(tuple,out[:int(length[0])].tolist()))
            def cost(plan):
                return sum(t*k*SCALE + int(grid[t-1,b])-int(grid[t-1,a])
                           for a,b,t,_,k,_ in plan)
            assert cost(col) == val
            alpha.append(min(val,cost(old)))
            if val < round(SCALE*dual[g]):
                add(g,col)
        bound = sum(alpha)+int(CAP @ grid[:,0])
        log(iteration=iteration, restricted=round(lp.fun,6), lower=bound/SCALE,
            added=len(pool)-before, **count)
        iteration += 1
        if stats is not None:
            stats.update(bound=bound/SCALE, restricted=float(lp.fun), iterations=iteration, **count)
        if bound > 663*SCALE:
            if alternative and bound == 664*SCALE:
                certified = alpha
            else:
                unresolved = False
            break
        if len(pool)==before:
            break
    if not unresolved:
        return
    if alternative and certified is not None:
        rng = np.random.default_rng(661)
        count_before = len(pool)
        for g,(_,birth,times,demand,allowed,old) in enumerate(data):
            if not np.any(allowed):
                continue
            for _ in range(args.samples):
                perturbed = prices + rng.integers(-12,13,size=prices.shape,dtype=np.int32)
                PRICE(horizon,birth,len(times),SCALE,demand,allowed,perturbed,out,length)
                col=tuple(map(tuple,out[:int(length[0])].tolist()))
                original_cost=sum(t*k*SCALE + int(grid[t-1,b])-int(grid[t-1,a])
                                  for a,b,t,_,k,_ in col)
                if original_cost==certified[g]:
                    add(g,col)
        log(phase="neutral_column_sampling",added=len(pool)-count_before,**count)
    def topology(col):
        children=defaultdict(list)
        for i,(_,_,_,parent,_,_) in enumerate(col):
            children[parent].append(i)
        def descend(i):
            return col[i][5],tuple(sorted(descend(c) for c in children[i]))
        return descend(0)
    a,c=matrix()
    rows = [a,csr_matrix(c.reshape(1,-1))]
    lo, hi = np.r_[rhs,-np.inf], np.r_[rhs,target]
    if alternative:
        originals = [topology(entry[-1]) for entry in data]
        different = [
            int((not getattr(args,"quadratic_change",False) or data[g][0]>=32)
                and topology(col)!=originals[g])
            for g,col in pool
        ]
        rows.append(csr_matrix(np.r_[different,np.zeros(len(slack))].reshape(1,-1)))
        lo, hi = np.r_[lo,1], np.r_[hi,np.inf]
        log(phase="topology_constraint",different_columns=sum(different))
    a=vstack(rows,format="csc")
    res=milp(c,integrality=np.r_[np.ones(len(pool)),np.zeros(len(slack))],
             bounds=Bounds(0,np.inf),constraints=LinearConstraint(a,lo,hi),
             options={"mip_rel_gap":0,"time_limit":max(1,deadline-time.monotonic())})
    log(phase="restricted_integer",status=int(res.status),message=res.message,**count)
    if stats is not None:
        stats.update(mip_status=int(res.status))
    if res.x is None:
        return
    selected = {g:col for j,(g,col) in enumerate(pool) if res.x[j]>.5}
    proposed = render(pg,data,arithmetic,root,selected)
    mapping,cost,exact=ea.solve_tier_exact(proposed,max_tier=8,time_limit=6)
    log(phase="exact_coloring",cost=cost,exact=exact,relaxed_integer_cost=res.fun,
        copy_count=sum(op.code=="copy" for op in proposed.ops))
    if stats is not None:
        stats.update(cost=cost, exact=exact)
    if mapping:
        ir=ea.emit_ir_from_ssa(proposed,mapping)
        assert ea.verify_and_score_ir(ir)==cost
        (W/f"{args.tag}-best.ir").write_text(ir)


def render(pg,data,arithmetic,root,selected):
    replicas=defaultdict(list)
    ports={}
    next_id=max(root)+1
    for g,(r,_,times,_,_,_) in enumerate(data):
        ids=[r]
        for start,_,_,parent,_,mask in selected[g]:
            if parent != -1:
                ids.append(next_id)
                replicas[start].append(ea.SSAOp("copy",next_id,(ids[parent],)))
                next_id += 1
            for bit,t in enumerate(times):
                if mask & (1<<bit):
                    ports[t,r]=ids[-1]
    out=[]
    for t in sorted(set(replicas)|set(arithmetic)):
        out.extend(replicas[t])
        if t in arithmetic:
            op=arithmetic[t]
            out.append(ea.SSAOp(op.code,op.dest,tuple(ports[t,root[s]] for s in op.srcs)))
    final=max(t for t,_ in ports)
    return ea.canonicalize_ssa(ea.SSAProgram(out,tuple(ports[final,root[s]] for s in pg.outputs)))


if __name__=="__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument("--slots",choices=("all","arith"),default="all")
    cli.add_argument("--quadratic",action="store_true")
    cli.add_argument("--seconds",type=int,default=95)
    cli.add_argument("--mip",type=int,default=12)
    cli.add_argument("--input",default=str(W/"control.ir"))
    cli.add_argument("--tag",default="joint")
    cli.add_argument("--alternative",action="store_true")
    cli.add_argument("--samples",type=int,default=80)
    cli.add_argument("--quadratic-change",action="store_true")
    solve(cli.parse_args())
