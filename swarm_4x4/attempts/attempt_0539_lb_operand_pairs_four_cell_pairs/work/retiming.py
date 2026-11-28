"""Fixed stationary trace, with both copies and all six target reads movable/reroutable."""
import argparse
from collections import defaultdict
import json
from math import isqrt
from pathlib import Path
import warnings
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from scipy.sparse import coo_matrix

ROOT = Path(__file__).resolve().parent
TARGET = 7
SCALE = 10**6
lines = (ROOT.parent / 'candidate/best_4x4.ir').read_text().splitlines()
inputs = list(map(int, lines[0].split(',')))
memory = dict(zip(inputs, range(32), strict=True))
values = [(addr, i) for i, addr in enumerate(inputs)]
ops = []
copies = []
for line in lines[1:-1]:
    op, args = line.split()
    dst, *src = map(int, args.split(','))
    sources = [memory[a] for a in src]
    direction = values[sources[0]][1] if op == 'copy' else None
    value = len(values)
    values.append((dst, direction))
    memory[dst] = value
    if direction == TARGET:
        copies.append((len(ops), value))
    else:
        ops.append((op, value, sources))
outputs = [memory[int(a)] for a in lines[-1].split(',')]
targets = [TARGET, *(v for _, v in copies)]
original = tuple(g for g, _ in copies)
N = len(ops) + 1
T = 1 + isqrt(len(values) + 3)
birth = {i: 0 for i in range(32) if i != TARGET}
reads = defaultdict(list)
demands = []
for g, (op, v, srcs) in enumerate(ops):
    birth[v] = 3*(g+1)
    for p, s in enumerate(srcs):
        if s in targets:
            assert op == 'mul'
            demands.append((3*g+2, v, p))
        else:
            reads[s].append(3*g+2)
for v in outputs:
    reads[v].append(3*N-1)
end = {v: max(b, *reads[v])+1 if reads[v] else b+1 for v,b in birth.items()}
# Require the destination of a stationary dead write at its immediate post-write cut.
assert all(reads.values())

def fixed_model(a, b, mode, zero_at=None, slow_at=()):
    copy_times = [3*a, 3*b + int(a == b)]
    born = [0, copy_times[0]+1, copy_times[1]+1]
    times = [*copy_times, *(t for t,_,_ in demands)]
    # One point per stationary segment, plus both sides of actual copy writes.
    cuts = sorted({*(3*g+2 for g in range(N)), *copy_times, *(t+1 for t in copy_times)})
    costs, occupancies, equalities, inequalities = [], [], [], []

    def variable(cost, occupancy=()):
        i = len(costs)
        costs.append(cost)
        occupancies.append(occupancy)
        return i

    stationary = {}
    for v, first in birth.items():
        opts = [variable(len(reads[v])*tier, (first,end[v],tier))
                for tier in range(1,T+1)]
        stationary[v] = opts
        equalities.append(opts)
    options = []
    for j, first in enumerate(born):
        opts = [(tier, last, variable(0, (first,last,tier)))
                for tier in range(1,T+1)
                for last in sorted({first+1, *(t+1 for t in times if t>=first)})]
        options.append(opts)
        equalities.append([i for _,_,i in opts])

    routes = []
    for k,t in enumerate(times):
        options_at_read = []
        for j, first in enumerate(born):
            if first > t:
                continue
            for tier in range(1,T+1):
                r = variable(tier)
                options_at_read.append((j,tier,r))
                support = [i for tt,last,i in options[j] if tt==tier and t<last]
                inequalities.append(({r:1, **{i:-1 for i in support}}, 0))
        equalities.append([r for _,_,r in options_at_read])
        routes.append(options_at_read)
        if k >= 2 and k-2 in slow_at:
            inequalities.append(({r:1 for _,tier,r in options_at_read if tier<=2}, 0))
        if mode == 'zero' and k >= 2 and (zero_at is None or k-2 in zero_at):
            slow = {r:1 for _,tier,r in options_at_read if tier>2}
            for j,first in enumerate(born):
                if first <= t:
                    inequalities.append(({**slow, **{i:1 for tt,_,i in options[j] if tt<=2}}, 1))

    capacity = {(t,tier): {} for t in cuts for tier in range(1,T+1)}
    for i, occ in enumerate(occupancies):
        if occ:
            first,last,tier = occ
            for t in cuts:
                if first <= t < last:
                    capacity[t,tier][i] = 1
    capkeys = list(capacity)
    capacities = [(capacity[t,tier],2*tier-1) for t,tier in capkeys]
    return costs, equalities, [*capacities,*inequalities], capkeys, (stationary, options, routes, born, copy_times)

def sparse(rows, n):
    ix, jx, data = [], [], []
    for j,row in enumerate(rows):
        for i,c in row.items():
            ix.append(j); jx.append(i); data.append(c)
    return coo_matrix((data,(ix,jx)), shape=(len(rows),n)).tocsc()

def lp(model):
    costs, eq, ub, keys, _ = model
    A = sparse([row for row,_ in ub],len(costs))
    E = sparse([{i:1 for i in row} for row in eq],len(costs))
    with warnings.catch_warnings():
        warnings.simplefilter('ignore')
        return linprog(costs,A_ub=A,b_ub=[u for _,u in ub],A_eq=E,b_eq=np.ones(len(eq)),
                       bounds=(0,1),method='highs',options={'threads':1})

def price(model, result):
    keys = model[3]
    return [(cut,tier,int(p)) for (cut,tier),p in zip(keys,
              np.maximum(0,np.rint(-result.ineqlin.marginals[:len(keys)]*SCALE))) if p]

def mip(model, seconds):
    costs, eq, ub, _, _ = model
    A = sparse([row for row,_ in ub]+[{i:1 for i in row} for row in eq],len(costs))
    with warnings.catch_warnings():
        warnings.simplefilter('ignore')
        return milp(costs, integrality=np.ones(len(costs)), bounds=Bounds(0,1),
                    constraints=LinearConstraint(A,[-np.inf]*len(ub)+[1]*len(eq),
                    [u for _,u in ub]+[1]*len(eq)),
                    options={'threads':1,'time_limit':seconds,'mip_rel_gap':0})

def realize(model, assignment):
    stationary, options, routes, born, copy_times = model[-1]
    intervals = {v:(birth[v],end[v],next(t for t,i in enumerate(opts,1) if assignment[i]>.5))
                 for v,opts in stationary.items()}
    for v,first,opts in zip(targets,born,options):
        tier,last = next((tier,last) for tier,last,i in opts if assignment[i]>.5)
        intervals[v] = first,last,tier
    address_ends = {}
    addresses = {}
    for v,(first,last,tier) in sorted(intervals.items(),key=lambda item:item[1]):
        addr = next(a for a in range((tier-1)**2+1,tier*tier+1) if address_ends.get(a,0)<=first)
        addresses[v] = addr
        address_ends[addr] = last
    route = [targets[next(j for j,_,i in opts if assignment[i]>.5)] for opts in routes]
    scheduled = [(3*g+2,op,v,list(src)) for g,(op,v,src) in enumerate(ops)]
    for (_,v,p),source in zip(demands,route[2:]):
        scheduled[next(i for i,x in enumerate(scheduled) if x[2]==v)][3][p] = source
    scheduled.extend((time,'copy',v,[s]) for time,v,s in zip(copy_times,targets[1:],route[:2]))
    return '\n'.join([','.join(str(addresses[i]) for i in range(32)),
                     *(op+' '+','.join(str(addresses[i]) for i in [v,*src])
                       for _,op,v,src in sorted(scheduled)),
                     ','.join(str(addresses[v]) for v in outputs)])+'\n'

def main():
    p = argparse.ArgumentParser()
    p.add_argument('mode',choices=['any','zero'])
    p.add_argument('--pair',type=int,nargs=2,default=original)
    p.add_argument('--price')
    p.add_argument('--mip',type=float)
    p.add_argument('--zero-at',type=int,nargs='+',choices=range(4))
    a = p.parse_args()
    model = fixed_model(*a.pair,a.mode,a.zero_at)
    result = lp(model)
    print(a.pair,a.mode,'LP',result.status,result.fun,flush=True)
    if a.price and result.status == 0:
        with open(a.price,'a') as f:
            print(json.dumps(price(model,result)),file=f)
    if a.mip:
        exact = mip(model,a.mip)
        print(a.pair,a.mode,'MIP',exact.status,exact.fun,exact.mip_dual_bound,flush=True)
        if exact.x is not None:
            from matmul import score_4x4
            ir = realize(model,exact.x)
            assert score_4x4(ir)==round(exact.fun)
            suffix = '' if a.zero_at is None else '-at-' + '-'.join(map(str,a.zero_at))
            (ROOT / f'witness-{a.pair[0]}-{a.pair[1]}-{a.mode}{suffix}.ir').write_text(ir)

if __name__ == '__main__':
    main()
