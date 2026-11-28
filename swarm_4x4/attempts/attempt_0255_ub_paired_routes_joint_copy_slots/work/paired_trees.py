"""Rotate both same-row reductions after the swapped-panel fork seed."""
from itertools import product
import time

import numpy as np

from boundary import FreePrices
from budget_master import SCALE, enumerate_routes, solve
from search_scipy import W, Model, dyadic_bound, search
from semantic_scout import Trace, shape


def rotations(trace, output):
    ops, order = trace.ops, trace.order
    for outer in order:
        if outer[1] != output or ops[outer][0] != 'add':
            continue
        for inner,z in (ops[outer][1],ops[outer][1][::-1]):
            if ops[inner][0] != 'add':
                continue
            for x,y in (ops[inner][1],ops[inner][1][::-1]):
                changed = ('C',output,y[2]|z[2])
                assert changed not in ops
                yield (outer,inner,x,y,z,changed)


def apply(order, ops, rotation, latest):
    outer,inner,x,y,z,changed = rotation
    result = [k for k in order if k != inner]
    earliest = max(result.index(y),result.index(z))+1
    position = result.index(outer) if latest else earliest
    assert earliest <= position
    result.insert(position,changed)
    altered = ops.copy()
    del altered[inner]
    altered[changed] = 'add',(y,z)
    altered[outer] = 'add',(x,changed)
    return result,altered


def main():
    start = time.monotonic()
    control = Trace(W/'control.ir')
    swapped = Trace(W/'tie_pairs_000_budget_665.ir')
    old = np.load(next(W.parent.parent.glob('attempt_0060*/work/all_masks_certificate.npz')))
    current = np.load(W/'free_gap_calibrated.npz')
    prices = [FreePrices(control.order,np.pad(old['prices'].reshape(-1,7),((0,0),(0,1))),
                         int(old['scale'])),
              FreePrices(swapped.order,current['prices'],int(current['scale']))]
    kept,seen = [],set()
    for row in range(3):
        opts = [list(rotations(swapped,4*row+c)) for c in (1,2)]
        for a,b,p,q in product(*opts,(False, True),(False,True)):
            middle,ops = apply(swapped.order,swapped.ops,a,p)
            order,ops = apply(middle,ops,b,q)
            assert swapped.legal(order,ops)
            key = tuple(order)
            if key in seen:
                continue
            seen.add(key)
            bound = max(p.bound(order,ops,swapped) for p in prices)
            if bound <= 664:
                kept.append((bound,row,order,ops))
    print('paired trees screen',len(seen),len(kept),min((x[0] for x in kept),default=None),
          round(time.monotonic()-start,3),flush=True)
    checked = 0
    for bound,row,order,ops in sorted(kept, key=lambda x: x[:2]):
        if time.monotonic()-start >= 88:
            break
        label = f'paired_trees_{checked:03}'
        checked += 1
        path = W/f'{label}_seed.ir'
        path.write_text(swapped.emit(order,ops))
        extra = shape(path)
        model = Model(path,extra)
        warm = max((p.warm(model,order) for p in prices),
                   key=lambda x: dyadic_bound(model,x,3)[0])
        print('paired trees trial',label,row,bound,flush=True)
        value,_,score = search(path,extra,3,32,label,warm=warm,cutoff=664)
        if score <= 664:
            break
        if value <= 664:
            store = W/f'{label}_dual.npy'
            num,ready,trunc = enumerate_routes(model,np.load(store) if store.exists() else warm,
                                                3,664,6000)
            print('paired trees integral',label,num/SCALE,len(model.columns),trunc,flush=True)
            if ready and solve(model,664,6,label):
                break
    print('paired trees finalists processed',checked,flush=True)


if __name__ == '__main__':
    main()
