"""Search panel-boundary orders with cached integer shortest-path distances."""
import argparse
from heapq import heappush, heapreplace
import ctypes
import itertools
import random
import time

import numpy as np

from boundary import FREE, FREE_CAP, FreePrices, candidates
from budget_master import SCALE, enumerate_routes, solve
from search_scipy import W, Model, dyadic_bound, ptr, search
from semantic_scout import Trace, gaps, shape

WINDOW = ctypes.CDLL(str(W/'window_pricer.so'))
WINDOW.window_create.argtypes = [ptr(np.int64)] + [ptr(np.int32)]*3 + [
    ctypes.c_int, ctypes.c_int, ctypes.c_int64]
WINDOW.window_create.restype = ctypes.c_void_p
WINDOW.window_delete.argtypes = [ctypes.c_void_p]
WINDOW.window_delete.restype = None
WINDOW.window_price.argtypes = [ctypes.c_void_p] + WINDOW.window_create.argtypes + [
    ptr(np.int64)]
WINDOW.window_price.restype = None


class TraceArrays:
    def __init__(self, trace):
        self.trace = trace
        self.root = {key: i for i,key in trace.keys.items()}
        self.root.update({key: i+32 for i,key in enumerate(trace.order)})

    def pack(self, order):
        birth = np.zeros(144,np.int32)
        last = np.zeros_like(birth)
        reads = np.zeros((144,226),np.int32)
        for i,k in enumerate(order):
            cut = 2*i+1
            birth[self.root[k]] = cut+1
            for operand in self.trace.ops[k][1]:
                r = self.root[operand]
                reads[r,cut] += 1
                last[r] = cut
        for out in self.trace.out:
            r = self.root[out]
            last[r] = 225
            reads[r,225] += 1
        return birth,last,reads


class WindowPrices(FreePrices):
    def __init__(self, prices, order, reference, left, right):
        super().__init__(order, prices['prices'], int(prices['scale']))
        self.sides = (left,right,self.scale)
        self.cache = WINDOW.window_create(self.transport(reference.trace.order),
                                          *reference.pack(reference.trace.order),*self.sides)

    def close(self):
        WINDOW.window_delete(self.cache)

    def bound_window(self, order, packed, audit=False):
        occupancy = self.transport(order)
        mins = np.empty(144,np.int64)
        WINDOW.window_price(self.cache,occupancy,*packed,*self.sides,mins)
        if audit:
            reference = np.empty_like(mins)
            FREE.price_integer(occupancy,*packed,reference,self.scale)
            assert np.array_equal(mins,reference), np.flatnonzero(mins != reference)
        return (int(mins.sum())-int((occupancy @ FREE_CAP).sum())) / self.scale


def fit_swapped(order):
    path = W/'pairs_000_seed.ir'
    swapped = Trace(path)
    model = Model(path,shape(path))
    dual = np.load(W/'tie_pairs_000_dual.npy')[:model.cuts*7].reshape(-1,7)
    fees = []
    for cuts in gaps(model,swapped.order).values():
        fees.extend((dual[cuts[0]],dual[cuts[-1]]))
    prices = np.rint(np.pad(np.array(fees),((0,0),(0,1)))*SCALE).astype(np.int64)
    assert set(order) == set(swapped.order)
    return {'prices':prices,'scale':SCALE},swapped.order


def orders(trace, mode, rng, limit):
    order = trace.order
    lo,hi = 75,103
    products = [k for k in order[lo:hi] if k[2] == 8]
    blocks = {head: [k for k in order[lo:hi] if k[1] == head[1]] for head in products}
    if mode == 'pairs':
        yield from (order for order,_ in candidates(trace,rng,'pairs',0))
    elif mode == 'chains':
        perm = list(itertools.permutations(products))
        rng.shuffle(perm)
        for heads in perm[:limit]:
            yield order[:lo]+[k for h in heads for k in blocks[h]]+order[hi:]
    elif mode == 'cross':
        # Pair same-row groups across adjacent panels without forcing a
        # particular order within either four-output panel.
        for pair in itertools.permutations(range(4)):
            for reverse in range(16):
                heads = []
                for i,r in enumerate(pair):
                    siblings = [h for h in products if h[1]//4 == r]
                    if reverse & (1<<i):
                        siblings.reverse()
                    heads.extend(siblings)
                yield order[:lo]+[k for h in heads for k in blocks[h]]+order[hi:]
    else:
        # Shuffle a compact boundary window, preserving both local streams.
        for n in (4,5,6,7):
            for m in (4,5,6,7):
                left,right = order[89-n:89],order[89:89+m]
                for places in itertools.combinations(range(n+m),n):
                    pick = set(places)
                    a,b = iter(left),iter(right)
                    mixed = [next(a if i in pick else b) for i in range(n+m)]
                    yield order[:89-n]+mixed+order[89+m:]


def main():
    cli = argparse.ArgumentParser()
    cli.add_argument('mode',choices=['pairs','chains','cross','compact'])
    cli.add_argument('--count',type=int,default=3500)
    cli.add_argument('--seconds',type=float,default=90)
    cli.add_argument('--finalists',type=int,default=40)
    cli.add_argument('--audit',type=int,default=32)
    cli.add_argument('--resume',action='store_true')
    cli.add_argument('--calibrated',action='store_true')
    cli.add_argument('--label',default='cached')
    args = cli.parse_args()
    start = time.monotonic()
    control = Trace(W/'control.ir')
    late = Trace(W/'late_seed.ir')
    reference = TraceArrays(control)
    original = np.load(next(W.parent.parent.glob('attempt_0060*/work/all_masks_certificate.npz')))
    old = {'prices':np.pad(original['prices'].reshape(-1,7),((0,0),(0,1))),
           'scale':original['scale']}
    swapped = (np.load(W/'free_gap_calibrated.npz'),Trace(W/'pairs_000_seed.ir').order)         if args.calibrated else fit_swapped(control.order)
    configs = [(old,control.order),(np.load(W/'late_prices.npz'),late.order),swapped]
    prices = [WindowPrices(p,order,reference,150,207) for p,order in configs]
    seen = {tuple(control.order)}
    promoted = []
    retained = 0
    min_bound = float('inf')
    rng = random.Random(255)
    existing = set()
    if args.resume:
        for prefix in (args.mode,f'cached_{args.mode}',f'finish_{args.mode}'):
            for path in W.glob(f'{prefix}_*_seed.ir'):
                match = path.stem.removesuffix('_seed')
                if (W/f'{match}_dual.npy').exists():
                    existing.add(tuple(Trace(path).order))
    accepted = 0
    for order in orders(control,args.mode,rng,args.count):
        signature = tuple(order)
        if signature in seen:
            continue
        if time.monotonic()-start > args.seconds/2:
            break
        seen.add(signature)
        assert order[:75] == control.order[:75] and order[103:] == control.order[103:]
        packed = reference.pack(order)
        number = len(seen)-1
        audit = number <= args.audit
        bound = max(price.bound_window(order,packed,audit) for price in prices)
        min_bound = min(bound,min_bound)
        if bound <= 664:
            retained += 1
            if signature not in existing:
                accepted += 1
                item = (-bound, -number, order)
                if len(promoted) < args.finalists:
                    heappush(promoted,item)
                elif item > promoted[0]:
                    heapreplace(promoted,item)
        if number%500 == 0:
            print('cached progress',args.mode,number,retained,accepted,
                  round(time.monotonic()-start,3),flush=True)
    print('cached screen',args.mode,len(seen)-1,retained,accepted,min_bound,
          'audits',min(args.audit,len(seen)-1)*len(prices),
          'elapsed',round(time.monotonic()-start,3),flush=True)
    checked = 0
    for rank,(negative,_,order) in enumerate(sorted(promoted,reverse=True)):
        if time.monotonic()-start > args.seconds:
            break
        label = f'{args.label}_{args.mode}_{rank:03}'
        seed = W/f'{label}_seed.ir'
        seed.write_text(control.emit(order,control.ops))
        extra = shape(seed)
        model = Model(seed,extra)
        warm = max((p.warm(model,order) for p in prices),key=lambda w: dyadic_bound(model,w,3)[0])
        print('cached trial',label,-negative,flush=True)
        checked += 1
        bound,_,score = search(seed,extra,3,36,label,warm=warm,cutoff=664)
        if score <= 664:
            break
        if bound <= 664:
            saved = W/f'{label}_dual.npy'
            dual = np.load(saved) if saved.exists() else warm
            num,ready,trunc = enumerate_routes(model,dual,3,664,4000)
            print('cached integral menu',label,num,SCALE,len(model.columns),trunc,flush=True)
            if ready and solve(model,664,6,label):
                break
    print('cached finalists processed',args.mode,checked,flush=True)
    for price in prices:
        price.close()


if __name__ == '__main__':
    main()
