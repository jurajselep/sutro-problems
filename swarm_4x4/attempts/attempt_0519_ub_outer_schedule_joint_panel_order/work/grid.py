"""Joint tree/time columns with priced, exact tier-capacity cuts."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import combinations, pairwise
from pathlib import Path
import time

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from ortools.sat.python import cp_model

from pilotlib import ea

WORK = Path(__file__).resolve().parent
TIERS = np.arange(1, 9)
CAP = 2*TIERS - 1
SCALE = 10**6


class Grid:
    def __init__(self, ir, outputs, radius, extra, vector=False):
        self.pg, self.phys = ea.parse_ir_to_ssa(ir)
        sem = ea.decompile_semantics(self.pg)
        self.outputs = outputs
        self.anchor = {c: [] for c in outputs}
        self.leaves = {c: {} for c in outputs}
        self.fixed = {}
        self.slots = []
        gaps = []
        fixed = []
        for op in self.pg.ops:
            tag, c, mask = sem[op.dest]
            if op.code == 'add' and c in outputs:
                gaps.append((len(fixed), c, op))
            else:
                fixed.append(op)
        by_gap = defaultdict(list)
        for g,c,op in gaps:
            by_gap[g].append((c,op))
        eligible = {g+d for g in by_gap for d in range(-max(radius),max(radius)+1)}
        fixed_idx = 0
        time = 0
        for g in range(len(fixed)+1):
            rows = by_gap[g]
            if extra and g in eligible:
                rows = [(None,None)]*extra + rows + [(None,None)]*extra
            for c,op in rows:
                time += 1
                self.slots.append((time,g))
                if op is not None:
                    a,b = sorted(sem[v][2] for v in op.srcs)
                    self.anchor[c].append((time,g,a,b))
            if g < len(fixed):
                time += 1
                op = fixed[fixed_idx]
                fixed_idx += 1
                self.fixed[time] = op
                tag,c,mask = sem[op.dest]
                if tag == 'C' and c in outputs:
                    self.leaves[c][mask] = (time,op.dest)
        self.end = time+1
        self.fixed_cuts = np.cumsum([int(t in self.fixed) for t in range(self.end+1)])
        self.keys = []
        self.index = {}
        self.plans = {}
        self.background = []
        b = {v:0 for v in range(32)}
        d = {}
        w = Counter()
        for t,op in self.fixed.items():
            b[op.dest] = t
            for v in op.srcs:
                d[v] = t
                w[v] += 1
        for c,v in enumerate(self.pg.outputs):
            if c not in outputs:
                d[v] = self.end
                w[v] += 1
        self.background = [self.interval(b[v],d[v],w[v]) for v in sorted(d)]
        for c in outputs:
            if vector:
                self.make_plans_vector(c,radius)
            else:
                self.make_plans(c,radius)

    def interval(self,b,d,w=1):
        key = b,d,w
        if key not in self.index:
            self.index[key] = len(self.keys)
            self.keys.append(key)
        return self.index[key]

    def make_plans(self,c,radius):
        anchor = self.anchor[c]
        positions = [[t for t,g in self.slots if abs(g-a[1])<=r] for a,r in zip(anchor,radius)]
        rows = []
        intervals = []
        live_area = []
        base = None
        leaves = {mask:pair[0] for mask,pair in self.leaves[c].items()}

        def visit(births, consumed, path):
            nonlocal base
            depth = len(path)
            if depth == 3:
                row = tuple(i for step in path for i in step)
                if row == tuple(i for t,g,a,b in anchor for i in (t,a,b)):
                    base = len(rows)
                rows.append(row)
                intervals.append((*consumed,self.interval(path[-1][0],self.end)))
                live_area.append(sum(self.fixed_cuts[self.keys[k][1]-1]-self.fixed_cuts[self.keys[k][0]-1]
                                     for k in consumed))
                return
            for a,b in combinations(sorted(births),2):
                first = max(births[a],births[b],path[-1][0] if path else 0)
                for t in positions[depth]:
                    if t <= first:
                        continue
                    pending = dict(births)
                    del pending[a],pending[b]
                    pending[a|b] = t
                    visit(pending, (*consumed,self.interval(births[a],t),
                                    self.interval(births[b],t)), (*path,(t,a,b)))

        visit(leaves,(),())
        assert base is not None
        self.plans[c] = (np.array(rows,dtype=np.int32),
                         np.array(intervals,dtype=np.int32),
                         np.array(live_area,dtype=np.int32),base)

    def make_plans_vector(self,c,radius):
        """Enumerate three-step merges in batches by chronological tree shape."""
        anchor = self.anchor[c]
        positions = [np.array([t for t,g in self.slots if abs(g-a[1])<=r],dtype=np.int32)
                     for a,r in zip(anchor,radius)]
        times = np.meshgrid(*positions,indexing='ij',sparse=True)
        ordered = (times[0]<times[1]) & (times[1]<times[2])
        origins = {mask:time for mask,(time,_) in self.leaves[c].items()}
        interval_ids = np.full((self.end+1,self.end+1),-1,dtype=np.int32)
        for k,(b,d,w) in enumerate(self.keys):
            if w==1:
                interval_ids[b,d] = k
        tree_rows,tree_intervals = [],[]

        def visit(births, pairs, consumers, valid):
            depth = len(pairs)
            if depth == 3:
                if not valid.any():
                    return
                ts = [p[i] for p,i in zip(positions,np.nonzero(valid))]
                rows = np.empty((len(ts[0]),9),dtype=np.int32)
                rows[:,::3] = np.array(ts).T
                rows[:,1::3] = [a for a,_ in pairs]
                rows[:,2::3] = [b for _,b in pairs]
                iv = np.empty((len(ts[0]),7),dtype=np.int32)
                for j,(b,d) in enumerate((*consumers,(-3,self.end))):
                    born = ts[-b-1] if b<0 else b
                    dies = ts[-d-1] if d<0 else d
                    missing = interval_ids[born,dies] < 0
                    if np.any(missing):
                        bs, ds = np.broadcast_arrays(born,dies)
                        for lo,hi in set(zip(bs[missing],ds[missing])):
                            interval_ids[lo,hi] = self.interval(int(lo),int(hi))
                    iv[:,j] = interval_ids[born,dies]
                tree_rows.append(rows)
                tree_intervals.append(iv)
                return
            for a,b in combinations(sorted(births),2):
                next_births = births.copy()
                ba,bb = next_births.pop(a),next_births.pop(b)
                next_births[a|b] = -(depth+1)
                available = valid & (times[depth]>max(0,ba,bb))
                if available.any():
                    visit(next_births,(*pairs,(a,b)),(*consumers,(ba,-depth-1),(bb,-depth-1)),available)

        visit(origins,(),(),ordered)
        rows = np.concatenate(tree_rows)
        iv = np.concatenate(tree_intervals)
        target = tuple(i for t,g,a,b in anchor for i in (t,a,b))
        original = int(np.flatnonzero(np.all(rows==target,axis=1))[0])
        keys = np.array(self.keys)
        areas = self.fixed_cuts[keys[:,1]-1]-self.fixed_cuts[keys[:,0]-1]
        self.plans[c] = rows,iv,areas[iv[:,:6]].sum(axis=1),original

    def emit(self, chosen):
        ops = dict(self.fixed)
        for c,p in chosen.items():
            rows,_,_,_ = self.plans[c]
            values = {m:v for m,(_,v) in self.leaves[c].items()}
            for k,(t,a,b) in enumerate(rows[p].reshape(3,3)):
                assert t not in ops
                dest = self.pg.outputs[c] if k==2 else 1000+3*c+k
                ops[t] = ea.SSAOp('add',dest,(values[a],values[b]))
                values[a|b] = dest
        return ea.canonicalize_ssa(ea.SSAProgram([op for _,op in sorted(ops.items())],self.pg.outputs))


def solve_lp(grid,pool):
    """Restricted column master, with interval multiplicity conservation."""
    chosen = [(c,p) for c in grid.outputs for p in sorted(pool[c])]
    keyids = sorted(set(grid.background) |
                    {int(k) for c,p in chosen for k in grid.plans[c][1][p]})
    lookup = {k:i for i,k in enumerate(keyids)}
    n_choice = len(chosen)
    n_var = n_choice + len(TIERS)*len(keyids)
    n_cap = grid.end*len(TIERS)
    n_rows = len(grid.outputs)+len(keyids)
    n_outputs = len(grid.outputs)
    eqr, eqc, eqv = [],[],[]
    ur, uc = [],[]
    for col,(c,p) in enumerate(chosen):
        rows,intervals,_,_ = grid.plans[c]
        eqr.append(grid.outputs.index(c))
        eqc.append(col)
        eqv.append(1)
        for k in intervals[p]:
            eqr.append(n_outputs+lookup[k])
            eqc.append(col)
            eqv.append(-1)
        for t in rows[p,::3]:
            ur.append(n_cap+t)
            uc.append(col)
    costs = np.zeros(n_var)
    for i,k in enumerate(keyids):
        b,d,w = grid.keys[k]
        for j,tier in enumerate(TIERS):
            col = n_choice + i*len(TIERS)+j
            costs[col] = w*tier
            eqr.append(n_outputs+i)
            eqc.append(col)
            eqv.append(1)
            ur.extend(range(b*len(TIERS)+j,d*len(TIERS)+j,len(TIERS)))
            uc.extend([col]*(d-b))
    background = Counter(grid.background)
    r = linprog(costs,
                A_ub=coo_matrix((np.ones(len(ur)),(ur,uc)),shape=(n_cap+grid.end,n_var)).tocsc(),
                b_ub=np.r_[np.tile(CAP,grid.end),np.ones(grid.end)],
                A_eq=coo_matrix((eqv,(eqr,eqc)),shape=(n_rows,n_var)).tocsc(),
                b_eq=[1]*n_outputs+[background[k] for k in keyids],
                method='highs')
    assert r.success,r.message
    dual = np.maximum(0,np.rint(-r.ineqlin.marginals*SCALE)).astype(np.int64)
    return r.fun,dual[:n_cap].reshape(grid.end,len(TIERS)),dual[n_cap:]


def price(grid, prices, slot_price, overflow=False):
    data = np.array(grid.keys,dtype=np.int64)
    b,d,w = data.T
    prefix = np.vstack([np.zeros(len(TIERS),dtype=np.int64),prices.cumsum(axis=0)])
    tier_price = SCALE*w[:,None]*TIERS + prefix[d]-prefix[b]
    minimum = tier_price.min(axis=1)
    if overflow:
        # Tier nine at unlimited capacity underprices any address above tier eight.
        minimum = np.minimum(minimum,SCALE*w*(TIERS[-1]+1))
    plan_price = {c:minimum[intervals].sum(axis=1)+slot_price[rows[:,::3]].sum(axis=1)
                  for c,(rows,intervals,_,_) in grid.plans.items()}
    # Adding nonnegative prices and subtracting capacity charges gives a bound
    # even if the LP was solved with only a subset of the tree/time columns.
    base = int(minimum[grid.background].sum() - np.sum(prices*CAP) - slot_price.sum())
    bound = base+sum(int(v.min()) for v in plan_price.values())
    return bound,plan_price,tier_price-minimum[:,None],prices,slot_price


def exact(grid, dual, cutoff, seconds, require_changed, require_balance, workers, pool=None):
    bound,plan_price,penalty,prices,slot_price = dual
    slack = cutoff*SCALE-bound
    if slack < 0:
        return 'PRICE_EXCLUDED', None
    model = cp_model.CpModel()
    per_slot = defaultdict(list)
    intervals = defaultdict(list)
    allowed = {}
    plan_vars = {}
    objective = []
    actual_cost = []
    pressure = []
    departure = []
    new_balance = []
    for c,(rows,placement,areas,original) in grid.plans.items():
        deltas = plan_price[c]-plan_price[c].min()
        allowed[c] = [p for p in sorted(pool[c]) if deltas[p]<=slack] if pool is not None else np.flatnonzero(deltas <= slack)
        local = []
        original_pairs = set(map(tuple,rows[original].reshape(3,3)[:,1:]))
        anchor_balanced = any(a.bit_count()==b.bit_count()==2 for a,b in original_pairs)
        for p in allowed[c]:
            var = model.new_bool_var(f'p{c}_{p}')
            local.append(var)
            pressure.append(int(areas[p])*var)
            plan_vars[c,int(p)] = var
            if deltas[p]:
                objective.append(int(deltas[p])*var)
            for t in rows[p,::3]:
                per_slot[int(t)].append(var)
            for k in placement[p]:
                intervals[int(k)].append(var)
            pairs = set(map(tuple,rows[p].reshape(3,3)[:,1:]))
            if pairs != original_pairs:
                departure.append(var)
            if require_balance and not anchor_balanced and any(a.bit_count()==b.bit_count()==2 for a,b in pairs):
                new_balance.append(var)
        model.add_exactly_one(local)
    if require_changed:
        model.add_bool_or(departure)
    if require_balance:
        model.add_bool_or(new_balance)
    for t,_ in grid.slots:
        variables = per_slot[t]
        if slot_price[t] > slack:
            model.add_exactly_one(variables)
        elif len(variables)>1:
            model.add_at_most_one(variables)
    # Move unused slots to the end of each gap without changing the operation
    # order or feasibility. All slots in a gap have identical band membership.
    for (t1,g1),(t2,g2) in pairwise(grid.slots):
        if g1==g2:
            model.add(sum(per_slot[t1]) >= sum(per_slot[t2]))
    background = Counter(grid.background)
    active = defaultdict(list)
    n_tiers = len(TIERS)
    for k in sorted(set(intervals)|set(background)):
        b,d,w = grid.keys[k]
        demand = background[k]
        local = []
        for j in range(n_tiers):
            if penalty[k,j] > slack:
                continue
            var = model.new_int_var(0,min(len(intervals[k])+demand,int(CAP[j])),f'x{k}_{j}')
            local.append(var)
            actual_cost.append(int(w*TIERS[j])*var)
            for g in range(b,d):
                active[g,j].append(var)
            if penalty[k,j]:
                objective.append(int(penalty[k,j])*var)
        model.add(sum(local)==sum(intervals[k])+demand)
    for g,j in np.ndindex(prices.shape):
        variables = active[g,j]
        cap = int(CAP[j])
        model.add(sum(variables)<=cap)
        if prices[g,j]:
            model.add(sum(variables)>=cap-slack//int(prices[g,j]))
    # Reduced cost is a necessary filter. Actual cost also accounts for any
    # priced capacity or slot that the chosen schedule leaves unused.
    model.add(sum(objective)<=slack)
    model.add(sum(actual_cost)<=cutoff)
    if cutoff >= 665:
        model.minimize(sum(pressure))
    print('integer model',sum(map(len,allowed.values())),len(intervals), 'slack',slack/SCALE,flush=True)
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = seconds
    solver.parameters.num_search_workers = workers
    solver.parameters.random_seed = 519
    result = solver.solve(model)
    label = solver.status_name(result)
    if result not in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        return label,None
    return label,{c:p for (c,p),v in plan_vars.items() if solver.value(v)}


def run(args):
    started = time.monotonic()
    radii = tuple(args.radii or [args.radius]*3)
    grid = Grid(Path(args.anchor).read_text(),tuple(args.panel),radii,args.extra,args.vector)
    print('panel',args.panel,'timeline',grid.end,'plans',
          [len(grid.plans[c][0]) for c in grid.outputs], 'interval classes',len(grid.keys),flush=True)
    pool = {c:{original,*np.argsort(areas,kind='stable')[:args.batch]}
            for c,(_,_,areas,original) in grid.plans.items()}
    bank = []
    for r in range(args.rounds):
        lp, prices, slot_price = solve_lp(grid,pool)
        dual = price(grid,prices,slot_price)
        bank.append(dual)
        if dual[0] > args.cutoff*SCALE:
            extended = price(grid,prices,slot_price,overflow=True)[0]
            print('all-tier bound',extended/SCALE,flush=True)
        bound, plan_price, _, _, _ = dual
        print('price',r,'restricted',round(lp,6),'bound',bound/SCALE,'columns',
              sum(map(len,pool.values())),'elapsed',round(time.monotonic()-started,2),flush=True)
        if bound>args.cutoff*SCALE or bound>=round(lp*SCALE):
            break
        for c,v in plan_price.items():
            p=pool[c]
            for idx in np.argsort(v,kind='stable'):
                if int(idx) not in p:
                    p.add(int(idx))
                    if len(p)>args.batch*(r+2)+1:
                        break
    dual=max(bank,key=lambda d:d[0])
    if args.integer_pool:
        _, plan_price, _, _, _ = dual
        for c,v in plan_price.items():
            pool[c].update(map(int,np.argsort(v,kind='stable')[:args.integer_pool]))
    label,chosen = exact(grid,dual,args.cutoff,args.seconds,args.changed,args.balanced,args.workers,
                         pool if args.integer_pool else None)
    if args.integer_pool:
        label = 'RESTRICTED_'+label
    print('result',label,'elapsed',round(time.monotonic()-started,2),flush=True)
    if not chosen:
        return
    out = grid.emit(chosen)
    placement, cost, proven = ea.solve_tier_exact(out,max_tier=8,time_limit=8)
    assert placement and cost<=args.cutoff
    ir = ea.emit_ir_from_ssa(out,placement)
    assert ea.verify_and_score_ir(ir)==cost
    print('witness',cost,proven,chosen,flush=True)
    Path(args.output).write_text(ir)


if __name__ == '__main__':
    p=ArgumentParser()
    p.add_argument('--anchor', default='work/control.ir')
    p.add_argument('--panel', type=int,nargs='+',default=[0,2,3,4])
    p.add_argument('--radius', type=int,default=1)
    p.add_argument('--radii', type=int,nargs=3)
    p.add_argument('--vector', action='store_true')
    p.add_argument('--balanced', action='store_true')
    p.add_argument('--extra', type=int,default=1)
    p.add_argument('--batch', type=int,default=20)
    p.add_argument('--rounds', type=int,default=14)
    p.add_argument('--seconds', type=float,default=20)
    p.add_argument('--cutoff', type=int,default=664)
    p.add_argument('--integer-pool', type=int, default=0)
    p.add_argument('--workers', type=int,default=2)
    p.add_argument('--changed', action='store_true')
    p.add_argument('--output',default='work/grid.ir')
    run(p.parse_args())
