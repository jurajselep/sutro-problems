"""Test one mixed traversal across one of the three inner-index seams."""
from itertools import combinations
import random
from panel531 import identity, ops, products, deps, releases, scan

def weave(lo, hi, wanted, policy):
    todo = set(range(lo, hi))
    order = []
    waiting = iter(wanted)
    product = next(waiting, None)
    # A staging operation required by the next product, including chained copies.
    ancestors = {}
    for i in range(lo, hi):
        parents = deps[i] & set(range(lo, i))
        ancestors[i] = parents.union(*(ancestors[d] for d in parents))
    while todo:
        ready = [i for i in todo if not deps[i] & todo and (i not in products or i == product)]
        def key(i):
            if policy == 0:
                return i
            if policy == 1 and ops[i].code == "add":
                return -1, i
            if product is not None and i in ancestors[product]:
                return (0, i)
            return (1 + (i == product and policy == 1), i)
        step = min(ready, key=key)
        todo.remove(step)
        order.append(step)
        if step == product:
            product = next(waiting, None)
    return identity[:lo] + tuple(order) + identity[hi:]

def trials():
    rng = random.Random(531)
    pool = []
    for seam in (19, 50, 80):
        for before in (4, 7, 11, 16):
            for after in (5, 8, 13, 17):
                lo, hi = seam - before, seam + after
                left = [i for i in products if lo <= i < seam]
                right = [i for i in products if seam <= i < hi]
                for axis in (0, 1):
                    for size in (1, 2):
                        for lane in combinations(range(4), size):
                            a = [i for i in left if products[i][axis] in lane]
                            b = [i for i in right if products[i][axis] in lane]
                            if not a or not b or len(a) == len(left):
                                continue
                            # Finish the chosen lanes on both sides before returning
                            # to unfinished lanes in the old inner-index panel.
                            wanted = a + b + [i for i in left + right if i not in a + b]
                            for policy in (0, 1, 2):
                                order = weave(lo, hi, wanted, policy)
                                if releases(order):
                                    pool.append(((seam, lo, hi, axis, lane, policy), order))
    rng.shuffle(pool)
    return pool

if __name__ == "__main__":
    scan("stairs", trials(), .35)
