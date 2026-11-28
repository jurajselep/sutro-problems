"""Test near-complete panel interchanges with one product left behind."""
import argparse
import random
from itertools import permutations

from panel import identity, ops, products, scan
from stripe import weave

def near_swaps(seams, rng):
    ps = list(products)
    for seam in seams:
        l, r = ps[4*seam:4*seam+4], ps[4*seam+4:4*seam+8]
        lo, hi = l[0]-1, r[-1]+1
        while hi < len(ops) and ops[hi].code == "add":
            hi += 1
        window = set(identity[lo:hi])
        gates = set(l+r)
        # Demand staging for both panels: hold any unrelated capture until
        # a consumer is next, while keeping incumbent priorities for reductions.
        prep = {i for i in window if ops[i].code == "copy"}
        keys = []
        for left in permutations(l):
            for right in permutations(r):
                choices = [left[:1]+right+left[1:], right[:3]+left+right[3:]]
                for desired in choices:
                    for mode in ("late", "stable"):
                        keys.append((desired, mode))
        # Cover every seam with comparable effort.
        rng.shuffle(keys)
        for desired, mode in keys:
            yield (seam, desired, mode), identity[:lo] + weave(window, gates, prep, list(desired), mode) + identity[hi:]

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("name")
    ap.add_argument("--seams", nargs="+", type=int, default=range(15))
    ap.add_argument("--limit", type=int, default=1000)
    args = ap.parse_args()
    rng = random.Random(408)
    trials = list(near_swaps(args.seams, rng))
    rng.shuffle(trials)
    scan(trials[:args.limit], args.name)
