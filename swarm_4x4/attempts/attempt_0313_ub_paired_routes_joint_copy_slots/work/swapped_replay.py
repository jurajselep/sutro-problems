"""Replay the capacity-price lower bound with free intermediate gaps and an overflow tier."""
import ctypes
from pathlib import Path
import sys

import numpy as np

from search_scipy import A, N, W, Model, ptr
from semantic_scout import Trace, gaps, shape

path = Path(sys.argv[1])
replay = Path(next((arg.split("=",1)[1] for arg in sys.argv[2:] if arg.startswith("--prices=")), W/"free_gap_calibrated.npz"))
target = int(next((arg.split("=",1)[1] for arg in sys.argv[2:] if arg.startswith("--target=")), 664))
model = Model(path, shape(path))
trace = Trace(path)
boundaries = np.array([k for layer in gaps(model, trace.order).values()
                       for k in (layer[0], layer[-1])])
assert len(boundaries) == 226 and np.all(np.diff(boundaries) > 0)
cut = {int(k): i for i, k in enumerate(boundaries)}
birth = np.array([cut[k] for k in model.birth], np.int32)
last = np.array([cut[k] for k in model.last], np.int32)
reads = np.ascontiguousarray(model.reads[:, boundaries], dtype=np.int32)
assert reads.sum() == model.reads.sum()

if "--replay-calibrated" in sys.argv:
    certificate = np.load(replay)
    prices = certificate["prices"]
else:
    certificate = np.load(next(A.glob("attempt_0060*/work/all_masks_certificate.npz")))
    prices = np.pad(certificate["prices"].reshape(-1, 7), ((0, 0), (0, 1)))
scale = int(certificate["scale"])
prices = np.ascontiguousarray(prices, dtype=np.int64)
assert np.all(prices >= 0) and np.all(prices[:, -1] == 0)
native = ctypes.CDLL(str(W/"free_gaps.so"))
native.price_integer.argtypes = [ptr(np.int64)] + [ptr(np.int32)]*3 + [
    ptr(np.int64), ctypes.c_int64,
]
native.price_integer.restype = None
minima = np.empty(N, dtype=np.int64)
native.price_integer(prices,birth,last,reads,minima,scale)
num = int(minima.sum() - (prices @ np.arange(1, 16, 2)).sum())
print(path, f"{num}/{scale}", num/scale, "unlimited copy slots and address range")
if "--crosscheck" in sys.argv:
    masks = range(1,256)
    cheap = np.array([(m & -m).bit_length() for m in masks], dtype=np.int64)
    present = np.array([[bool(m & (1<<t)) for t in range(8)] for m in masks])
    storage = prices @ present.T
    inf = 10**14
    assert prices.sum()+100000*scale < inf

    def gap_cost(before, after):
        missing = after & ~before
        if not missing:
            return 0
        count = missing.bit_count()
        source = (before & -before).bit_length()
        cheapest_new = (missing & -missing).bit_length()
        return min(source+(count-1)*min(source,cheapest_new),source+count)

    move = scale*np.array([[gap_cost(a,b) for b in masks] for a in masks], np.int64)
    drop = np.array([[inf if b & ~a else 0 for b in masks] for a in masks], np.int64)
    for r in range(N):
        first, finish = birth[r], last[r]
        cost = storage[first].copy()
        cost[present.sum(axis=1) > 1] = inf
        for k in range(first+1, finish+1):
            transitions = move if k%2 else drop
            cost = (cost[:,None]+transitions).min(axis=0)
            cost += storage[k]+scale*reads[r,k]*cheap
        assert minima[r] == cost.min(), r
    print("Independent direct transition replay agrees for all", N, "values")

if "--calibrate" in sys.argv:
    from scipy.optimize._highspy._core import _Highs, HighsStatus, HighsModelStatus

    native.price_masks.argtypes = [
        ptr(np.float64), ptr(np.int32), ptr(np.int32), ptr(np.int32),
        ptr(np.float64), ptr(np.int32),
    ]
    native.price_masks.restype = None
    cap = np.tile(np.arange(1, 14, 2), len(boundaries))
    lp = _Highs()
    lp.setOptionValue("output_flag", False)
    lp.setOptionValue("threads", 1)
    lp.setOptionValue("presolve", "off")
    lp.setOptionValue("solver", "simplex")
    row_low = np.r_[np.ones(N), np.full(len(cap), -np.inf)]
    row_high = np.r_[np.ones(N), cap]
    assert lp.addRows(len(row_high), row_low, row_high, 0, [], [], []) == HighsStatus.kOk
    seen = [set() for _ in range(N)]

    def lowest(mask):
        return (mask & -mask).bit_length()

    def add(states):
        starts, costs, indices = [], [], []
        for r, route in states:
            route = bytes(route)
            if route in seen[r]:
                continue
            seen[r].add(route)
            starts.append(len(indices))
            indices.append(r)
            previous = cost = 0
            for k, mask in enumerate(route, int(birth[r])):
                bits = mask & 127
                while bits:
                    bit = bits & -bits
                    indices.append(N+7*k+lowest(bit)-1)
                    bits ^= bit
                if previous:
                    new = mask & ~previous
                    if new:
                        assert k%2
                        n = new.bit_count()
                        cheap = lowest(previous)
                        cost += min(cheap+(n-1)*min(cheap,lowest(new)),cheap+n)
                cost += int(reads[r,k])*lowest(mask)
                previous = mask
            costs.append(cost)
        if costs:
            n = len(costs)
            assert lp.addCols(n,costs,np.zeros(n),np.full(n,np.inf),len(indices),starts,
                              indices,np.ones(len(indices))) == HighsStatus.kOk
        return len(costs)

    def extend(matrix):
        return np.pad(matrix.reshape(-1,7), ((0,0),(0,1)))

    add((r, bytes([1<<t]) * (last[r]-birth[r]+1))
        for r in range(N) for t in range(8))
    add((r, model.baseline[r,boundaries][birth[r]:last[r]+1]) for r in range(N))
    prices_float = prices.astype(np.float64)/scale
    values = np.empty(N)
    paths = np.zeros((N,len(boundaries)), np.int32)

    for i in range(80):
        native.price_masks(prices_float,birth,last,reads,values,paths)
        if i:
            rounded = np.rint(prices_float*scale).astype(np.int64)
            native.price_integer(rounded,birth,last,reads,minima,scale)
            num = int(minima.sum() - (rounded[:,:7].ravel() @ cap))
            if i%5 == 0 or num > target*scale:
                print("calibrate gap",i,f"{num}/{scale}",lp.getObjectiveValue(),flush=True)
            if num > target*scale:
                np.savez_compressed(replay,prices=rounded,scale=scale)
                break
        incoming = (
            (r, paths[r,birth[r]:last[r]+1].astype(np.uint8))
            for r in range(N) if i == 0 or values[r] < dual[r]-1e-7
        )
        if not add(incoming):
            break
        assert lp.run() == HighsStatus.kOk and lp.getModelStatus() == HighsModelStatus.kOptimal
        dual = np.asarray(lp.getSolution().row_dual)
        prices_float = extend(np.maximum(0,-dual[N:]))
