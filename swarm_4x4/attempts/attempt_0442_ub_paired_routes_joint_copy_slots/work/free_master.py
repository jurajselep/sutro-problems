"""Reprice crossing finalists without a finite slot or live-replica bound."""
import argparse
from collections import Counter
import ctypes
import time

import numpy as np
from scipy.optimize._highspy._core import _Highs, HighsStatus, HighsModelStatus

from boundary import FREE, FREE_CAP
from crossings import guides
from search_scipy import N, W, ea, ptr
from zoom import extract

CUTS = 226
TIERS = 8
SCALE = 1 << 20
FREE.price_masks.argtypes = [ptr(np.float64)]+[ptr(np.int32)]*3+[ptr(np.float64),ptr(np.int32)]
FREE.price_masks.restype = None


def arrays(trace, order):
    begin = np.zeros(N,np.int32)
    end = np.zeros(N,np.int32)
    reads = np.zeros((N,CUTS),np.int32)
    lookup = {v:r for r,v in trace.keys.items()}
    for i,op in enumerate(order):
        cut = 2*i+1
        for operand in trace.ops[op][1]:
            root = lookup[operand]
            reads[root,cut] += 1
            end[root] = cut
        lookup[op] = N-len(order)+i
        begin[lookup[op]] = cut+1
    for value in trace.out:
        root = lookup[value]
        end[root] = CUTS-1
        reads[root,-1] += 1
    return begin,end,reads


def gap_cost(before, after):
    missing = after & ~before
    count = missing.bit_count()
    if count==0:
        return 0
    base = (before & -before).bit_length()
    cheapest_new = (missing & -missing).bit_length()
    return base + min((count-1)*min(base,cheapest_new),count)


def optimize(trace,order,warm,cap,iterations):
    begin,end,reads = arrays(trace,order)
    capacities = np.tile(FREE_CAP,CUTS)
    hi = np.r_[np.ones(N),capacities]
    lo = np.r_[np.ones(N),np.full(len(capacities),-np.inf)]
    solver = _Highs()
    for option,value in (('output_flag',False),('threads',1),('presolve','off'),('solver','simplex')):
        solver.setOptionValue(option,value)
    assert solver.addRows(len(hi),lo,hi,0,[],[],[]) == HighsStatus.kOk
    seen = [set() for _ in range(N)]
    starts,indices,weights = [],[],[]

    def add(root,route):
        route = tuple(int(x) for x in route)
        if route in seen[root]:
            return
        seen[root].add(route)
        starts.append(len(indices))
        indices.append(root)
        cost = 0
        previous = 0
        for k,mask in enumerate(route,int(begin[root])):
            if previous and mask & ~previous:
                assert k%2
                cost += gap_cost(previous,mask)
            cost += ((mask & -mask).bit_length())*int(reads[root,k])
            while mask:
                bit = mask & -mask
                indices.append(N+k*TIERS+bit.bit_length()-1)
                mask ^= bit
            previous = route[k-int(begin[root])]
        weights.append(cost)

    for r in range(N):
        for t in range(TIERS):
            add(r,[1<<t]*(end[r]+1-begin[r]))
    minima = np.empty(N,np.float64)
    paths = np.empty((N,CUTS),np.int32)
    prices = np.ascontiguousarray(warm.ravel())
    FREE.price_masks(prices,begin,end,reads,minima,paths)
    for r in range(N):
        add(r,paths[r,begin[r]:end[r]+1])
    exact_minima = np.empty(N,np.int64)
    best = -np.inf
    result = None
    for i in range(1,iterations+1):
        nc = len(weights)
        if not nc:
            break
        assert solver.addCols(nc,weights,np.zeros(nc),np.full(nc,np.inf),
                              len(indices),starts,indices,np.ones(len(indices))) == HighsStatus.kOk
        starts.clear()
        indices.clear()
        weights.clear()
        assert solver.run() == HighsStatus.kOk
        assert solver.getModelStatus() == HighsModelStatus.kOptimal
        marginal = np.array(solver.getSolution().row_dual)
        prices = np.maximum(0.,-marginal[N:])
        FREE.price_masks(prices,begin,end,reads,minima,paths)
        bound = float(minima.sum() - prices@capacities)
        if bound>best:
            best = bound
            result = np.rint(prices*SCALE).astype(np.int64)
        if best>cap+1e-6 or solver.getObjectiveValue()-bound<1e-7:
            break
        for r in np.flatnonzero(minima<marginal[:N]-1e-7):
            add(r,paths[r,begin[r]:end[r]+1])
    FREE.price_integer(result,begin,end,reads,exact_minima,SCALE)
    exact = int(exact_minima.sum()-result@capacities)
    return exact,i,solver.getObjectiveValue(),result


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--seconds',type=int,default=90)
    ap.add_argument('--top',type=int,default=2)
    args = ap.parse_args()
    guides_list = list(guides())
    counts = Counter()
    start = time.monotonic()
    for mode,options,name in [('early','','early664'),('late','','late664'),
                              ('late','far','far664'),('all','paired','coupled664')]:
        for trace,order,crossings in extract(W/f'{name}.log',mode,guides_list,options,args.top):
            if time.monotonic()-start>args.seconds:
                break
            counts['priced']+=1
            best = max(guides_list,key=lambda g:g.bound(order,trace.ops,trace))
            exact,it,lp,prices = optimize(trace,order,best.transport(order)/best.scale,664,40)
            if exact>664*SCALE:
                counts['excluded']+=1
            else:
                counts['unresolved']+=1
            tag = f'free_{name}_{counts["priced"]}'
            np.savez(W/f'{tag}.npz',prices=prices,scale=SCALE,bound=exact)
            (W/f'{tag}.ir').write_text(trace.emit(order,trace.ops))
            print(tag,exact,SCALE,round(exact/SCALE,8),it,round(lp,8),crossings,flush=True)
    print('summary',dict(counts),round(time.monotonic()-start,3),flush=True)


if __name__=='__main__':
    main()
