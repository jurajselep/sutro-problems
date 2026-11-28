"""Joint B[3,1]/B[3,2] product stagger and replica-route selection."""
import argparse
import ctypes
import itertools
import random
import time

import numpy as np

from budget_master import SCALE, enumerate_routes, solve
from search_scipy import Model, W, dyadic_bound, ptr, search
from semantic_scout import Trace, gaps, shape

FREE = ctypes.CDLL(str(W / 'free_gaps.so'))
FREE.price_integer.argtypes = [ptr(np.int64)] + [ptr(np.int32)] * 3 + [
    ptr(np.int64), ctypes.c_int64]
FREE.price_integer.restype = None
FREE_CAP = np.arange(1, 16, 2)


class FreePrices:
    def __init__(self, order, prices, scale):
        self.by_key = {key: prices[2*i+1:2*i+3] for i, key in enumerate(order)}
        self.initial, self.final = prices[0], prices[-1]
        self.scale = scale

    def transport(self, order):
        fees = np.zeros((226, 8), np.int64)
        fees[0], fees[-1] = self.initial, self.final
        for i, k in enumerate(order):
            if k in self.by_key:
                fees[2*i+1:2*i+3] = self.by_key[k]
        return fees

    def bound(self, order, ops, trace):
        birth = np.zeros(144, np.int32)
        last = np.zeros_like(birth)
        reads = np.zeros((144, 226), np.int32)
        roots = {key: i for i, key in trace.keys.items()}
        for i, key in enumerate(order):
            cuts = 2*i+1
            for s in ops[key][1]:
                rid = roots[s]
                reads[rid, cuts] += 1
                last[rid] = cuts
            roots[key] = 32+i
            birth[32+i] = cuts+1
        for key in trace.out:
            rid = roots[key]
            last[rid] = 225
            reads[rid, 225] += 1
        assert np.all(last >= birth)
        fees = self.transport(order)
        minima = np.empty(144, np.int64)
        FREE.price_integer(fees, birth, last, reads, minima, self.scale)
        return int(minima.sum() - (fees @ FREE_CAP).sum()) / self.scale

    def warm(self, m, order):
        fee = self.transport(order)/self.scale
        full = np.zeros(len(m.cap))
        for i, cuts in enumerate(gaps(m, order).values()):
            full[cuts[0]*7:(cuts[0]+1)*7] += fee[2*i,:7]
            full[cuts[-1]*7:(cuts[-1]+1)*7] += fee[2*i+1,:7]
        return full


def candidates(trace, rng, mode, count):
    order = trace.order
    ops = trace.ops
    start = next(i for i,k in enumerate(order) if k[1]%4 == 2 and k[2] == 8)
    finish = 1+max(i for i,k in enumerate(order) if k[1]%4 == 1 and k[2] == 15)
    first = [k for k in order[start:finish] if k[1]%4 == 2 and k[2] == 8]
    second = [k for k in order[start:finish] if k[1]%4 == 1 and k[2] == 8]
    assert len(first) == len(second) == 4
    products = first + second
    blocks = {k:[v for v in order[start:finish] if v[1] == k[1]] for k in products}
    assert sum(map(len, blocks.values())) == finish-start

    if mode == 'pairs':
        # Independently move a product from each panel. Its reduction stays
        # in place, so only dependency-safe interleavings survive.
        for a,b in itertools.product(first, second):
            rest = [k for k in order if k != a and k != b]
            for u in range(start, finish-1):
                for v in range(start, finish-1):
                    if u == v:
                        continue
                    pair = iter(sorted(((u,a),(v,b))))
                    proposed = list(rest)
                    for i,k in pair:
                        proposed.insert(i,k)
                    if trace.legal(proposed, ops):
                        yield proposed, ops

        for slots in itertools.combinations(range(8),4):
            a,b = iter(first), iter(second)
            flow = [next(a if i in slots else b) for i in range(8)]
            yield order[:start]+[v for k in flow for v in blocks[k]]+order[finish:], ops
    elif mode == 'split':
        # Allow a product to cross without forcing all of its additions
        # across. Sample merges of two independently ordered panel streams.
        streams = [[k for k in order[start:finish] if k[1]%4 == col]
                   for col in (2,1)]
        for _ in range(count):
            left, right = streams
            pinned_left = rng.randrange(0,len(left)-2)
            pinned_right = rng.randrange(0,len(right)-2)
            a = left[pinned_left:]
            b = right[:len(right)-pinned_right]
            positions = set(rng.sample(range(len(a)+len(b)),len(a)))
            ar, br = iter(a), iter(b)
            mixed = [next(ar if i in positions else br) for i in range(len(a)+len(b))]
            proposed = order[:start]+left[:pinned_left]+mixed+right[len(b):]+order[finish:]
            if trace.legal(proposed, ops):
                yield proposed, ops
    else:
        for _ in range(count):
            flow = list(products)
            for _ in range(rng.choice([1,2,3])):
                i,j = rng.sample(range(8),2)
                flow.insert(j,flow.pop(i))
            proposed = order[:start]+[v for k in flow for v in blocks[k]]+order[finish:]
            if rng.random() < .75:
                proposed, changed = trace.rotate_reduction(proposed, ops, rng)
            else:
                changed = ops
            if trace.legal(proposed, changed):
                yield proposed, changed


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('mode', choices=['pairs','trees','split'])
    parser.add_argument('--count', type=int, default=1200)
    parser.add_argument('--finalists', type=int, default=30)
    parser.add_argument('--seed', type=int, default=255)
    parser.add_argument('--resume', action='store_true')
    parser.add_argument('--cutoff', type=int, default=664)
    parser.add_argument('--time', type=float, default=130)
    args = parser.parse_args()
    control = Trace(W/'control.ir')
    late = Trace(W/'late_seed.ir')
    primary = np.load(W/'late_prices.npz')
    secondary = np.load(next(W.parent.parent.glob('attempt_0060*/work/all_masks_certificate.npz')))
    prices = [
        FreePrices(late.order, primary['prices'], int(primary['scale'])),
        FreePrices(control.order, np.pad(secondary['prices'].reshape(-1,7),((0,0),(0,1))),
                   int(secondary['scale'])),
    ]
    print('control unrestricted gaps', [p.bound(control.order,control.ops,control) for p in prices],
          flush=True)
    print('late unrestricted gaps', [p.bound(late.order,late.ops,late) for p in prices],
          flush=True)
    start = time.monotonic()
    rng = random.Random(args.seed)
    seen = {tuple(control.order)}
    kept = []
    for order, ops in candidates(control, rng, args.mode, args.count):
        signature = tuple(order)
        if signature in seen:
            continue
        seen.add(signature)
        score = max(p.bound(order,ops,control) for p in prices)
        if score <= 665:
            kept.append((score, order, ops))
        if len(seen)%200 == 0:
            print('screen progress',len(seen)-1,len(kept),round(time.monotonic()-start,2),
                  flush=True)
    kept.sort(key=lambda item: item[0])
    print('screen result',args.mode,len(seen)-1,len(kept),
          sum(s <= 664 for s,_,_ in kept), kept[0][0] if kept else None,
          round(time.monotonic()-start,2),flush=True)
    finalists = [(i,row) for i,row in enumerate(kept) if row[0] <= args.cutoff]
    finished = 0
    for i,(bound,order,ops) in finalists:
        if finished >= args.finalists or time.monotonic()-start > args.time:
            break
        label = f'{args.mode}_{i:03}'
        seed = W/f'{label}_seed.ir'
        if args.resume and (W/f'{label}_dual.npy').exists():
            continue
        finished += 1
        seed.write_text(control.emit(order,ops))
        extra = shape(seed)
        model = Model(seed, extra)
        warm = max([p.warm(model,order) for p in prices],
                   key=lambda w: dyadic_bound(model,w,3)[0])
        print('trial',label,'unrestricted bound',bound,flush=True)
        result = search(seed,extra,3,48,label,warm=warm,cutoff=664)
        if result[0] <= 664:
            path = W/f'{label}_dual.npy'
            dual = np.load(path) if path.exists() else warm
            num, ready, trunc = enumerate_routes(model,dual,3,664,6000)
            print('integral menu',label,num,SCALE,len(model.columns),trunc,flush=True)
            if ready and solve(model,664,7,label):
                break
    print('finalists processed',args.mode,finished,flush=True)


if __name__ == '__main__':
    main()
