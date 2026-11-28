"""Enumerate stable row stripes at one adjacent column-panel seam."""
from itertools import combinations
import argparse
import random

from panel import identity, ops, parents, products, scan

def stripe_orders(seams, modes):
    all_products = tuple(products)
    for seam in seams:
        left = all_products[4*seam:4*seam+4]
        right = all_products[4*seam+4:4*seam+8]
        lo, hi = left[0]-1, right[-1]+1
        while hi < len(ops) and ops[hi].code == "add":
            hi += 1
        window = set(identity[lo:hi])
        gates = set(left+right)
        prep = {i for i in window if ops[i].code == "copy" and any(i in parents[p] for p in right)}
        left_rows = [products[i][0] for i in left]
        right_rows = [products[i][0] for i in right]
        right_patterns = {right, tuple(sorted(right, key=lambda i: left_rows.index(products[i][0])))}
        left_patterns = {left, tuple(sorted(left, key=lambda i: right_rows.index(products[i][0])))}
        for slots in combinations(range(8), 4):
            side = [i in slots for i in range(8)]
            if sum(a != b for a,b in zip(side,side[1:])) < 2:
                continue
            for lseq in sorted(left_patterns):
                for rseq in sorted(right_patterns):
                    for mode in modes:
                        lseq_it, rseq_it = iter(lseq), iter(rseq)
                        desired = [next(lseq_it if l else rseq_it) for l in side]
                        order = weave(window, gates, prep, desired, mode)
                        yield (seam, desired, mode), identity[:lo] + order + identity[hi:]

def weave(window, gates, prep, desired, mode):
    done = set()
    pending = set(window)
    order = []
    for nxt in desired + [max(window)+1]:
        while pending:
            ready = [i for i in pending if (parents[i] & window) <= done
                     and (i == nxt or i not in gates)]
            assert ready
            if mode == "eager":
                chosen = min(ready, key=lambda i: (i in gates, i))
            elif mode == "late":
                chosen = min(ready, key=lambda i: (i in prep and i not in parents[nxt]
                                                     if nxt in gates else False, i))
            elif mode == "lean":
                chosen = min(ready, key=lambda i: (i != nxt and
                            (i not in parents[nxt] if nxt in gates else False), i))
            else:
                chosen = min(ready)
            pending.remove(chosen)
            done.add(chosen)
            order.append(chosen)
            if chosen == nxt:
                break
    assert not pending
    return tuple(order)

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("name")
    parser.add_argument("--seams", nargs="+", type=int, default=range(15))
    parser.add_argument("--modes", nargs="+", default=["stable", "late", "lean", "eager"])
    parser.add_argument("--limit", type=int)
    args = parser.parse_args()
    trials = list(stripe_orders(args.seams, args.modes))
    random.Random(408).shuffle(trials)
    scan(trials[:args.limit], args.name)
