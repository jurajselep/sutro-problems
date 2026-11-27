"""Solver-free integer replay using explicit source-to-target mask transition costs."""
import numpy as np
import full_histories as problem
from histories import W, tier

def check(path):
    certificate = np.load(path)
    p = certificate["prices"]
    scale = int(certificate["scale"])
    assert p.shape == problem.cap.shape and p.min() >= 0
    masks = range(1,128)
    first = np.array([tier(s) for s in masks], dtype=np.int64)
    indicator = np.array([[int(bool(s & (1<<t))) for t in range(7)] for s in masks])
    areas = p.reshape(-1,7) @ indicator.T
    inf = 10**15
    assert p.sum()+100000*scale < inf

    def copy_cost(a,b):
        missing = b & ~a
        if not missing:
            return 0
        n = missing.bit_count()
        # Copy directly to the cheapest required tier first, or create a temporary tier-1 replica.
        return min(tier(a)+(n-1)*min(tier(a),tier(missing)), tier(a)+n)

    gap = scale * np.array([[copy_cost(a,b) for b in masks] for a in masks],dtype=np.int64)
    operation = np.array([[inf if b & ~a else 0 for b in masks] for a in masks],dtype=np.int64)
    nonsingleton = indicator.sum(axis=1) > 1
    minima = []
    for r in range(problem.R):
        begin,end = int(problem.begin[r]),int(problem.end[r])
        cost = areas[begin].copy()
        cost[nonsingleton] = inf
        for k in range(begin+1,end+1):
            transitions = gap if k%2 else operation
            cost = (cost[:,None]+transitions).min(axis=0) + areas[k] + scale*problem.reads[r,k]*first
        minima.append(int(cost.min()))
    numerator = sum(minima)-int(p @ problem.cap)
    print(f"Independent integer replay: {numerator}/{scale}")
    assert numerator > 664*scale

if __name__=="__main__":
    check(W/"all_masks_certificate.npz")
