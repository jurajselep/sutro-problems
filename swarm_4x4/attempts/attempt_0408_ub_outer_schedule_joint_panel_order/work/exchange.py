"""Exchange row stripes on opposite sides of one cut with minimal filling."""
import argparse
import random
from itertools import combinations

from panel import identity, ops, parents, products, scan

def closure(front, window):
    front = front.copy()
    for i in sorted(window, reverse=True):
        if i in front:
            front.update(parents[i] & window)
    return front

def orders(seams, maximum):
    product_ids = list(products)
    for seam in seams:
        left = product_ids[4*seam:4*seam+4]
        right = product_ids[4*seam+4:4*seam+8]
        # Include the staging/reduction slack just before the first right-hand product.
        for cut in range(left[-1], right[0]+1):
            for n in range(1, maximum+1):
                for retire in combinations(left, n):
                    for promote in combinations(right, n):
                        lo = min(retire)
                        hi = max(promote)+1
                        while hi < len(ops) and ops[hi].code == "add":
                            hi += 1
                        window = set(identity[lo:hi])
                        front = closure(set(identity[lo:cut])-set(retire) | set(promote), window)
                        for policy in ("locked", "balanced", "finish"):
                            expect = window & set(left+right)
                            f = front.copy()
                            if policy != "locked":
                                # Compensate for the promoted staging by deferring
                                # independent reductions, retaining incumbent order.
                                for i in sorted(f, reverse=True):
                                    if len(f) <= cut-lo:
                                        break
                                    if i not in expect and not any(i in parents[j] for j in f):
                                        f.remove(i)
                            if policy == "finish":
                                for i in sorted(window-f):
                                    if ops[i].code == "add" and parents[i] & window <= f:
                                        f.add(i)
                            observed = [i in left for i in sorted(f)+sorted(window-f) if i in expect]
                            if not (set(promote) <= f and not f.intersection(retire)):
                                continue
                            if not any(observed[j] and not observed[i] for i in range(len(observed))
                                       for j in range(i+1, len(observed))):
                                continue
                            order = identity[:lo] + tuple(sorted(f)) + tuple(sorted(window-f)) + identity[hi:]
                            yield (seam, cut, retire, promote, policy), order

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("name")
    ap.add_argument("--seams", type=int, nargs="+", default=range(15))
    ap.add_argument("--maximum", type=int, default=2)
    ap.add_argument("--limit", type=int)
    args = ap.parse_args()
    candidates = list(orders(args.seams, args.maximum))
    random.Random(408).shuffle(candidates)
    scan(candidates[:args.limit], args.name)
