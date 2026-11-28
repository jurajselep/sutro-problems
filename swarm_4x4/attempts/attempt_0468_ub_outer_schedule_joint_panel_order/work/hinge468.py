"""Interchange adjacent column panels, with a row turn at the new join."""
from random import Random

from panel468 import deps, identity, ops, product, scan

def retime(lo, hi, skeleton, mode):
    slots = sorted(skeleton)
    inverted = dict(zip(skeleton, slots))
    window = set(range(lo,hi))
    prerequisites = {i: deps[i] & window for i in window}
    for a,b in zip(skeleton,skeleton[1:]):
        prerequisites[b].add(a)
    # Bubble a delayed multiply's descendants toward the new slot when
    # preserving local fold order. Copies retain their dispatch priorities.
    rank = dict(inverted)
    for i in range(lo,hi):
        if i in rank:
            continue
        parents = prerequisites[i]
        if mode == 'carry' and ops[i].code == 'add':
            rank[i] = max((rank[j] for j in parents),default=i)+.1
        else:
            rank[i] = i
    pending = set(range(lo,hi))
    order = []
    while pending:
        ready = [i for i in pending if not prerequisites[i] & pending]
        if not ready:
            return None
        nxt = min(ready, key=lambda i: (rank[i],i))
        order.append(nxt)
        pending.remove(nxt)
    return identity[:lo] + tuple(order) + identity[hi:]

def generate():
    ps = list(product)
    for seam in range(15):
        left = ps[4*seam:4*seam+4]
        right = ps[4*seam+4:4*seam+8]
        lo = left[0]
        while lo > 0 and lo-1 not in product:
            lo -= 1
        hi = ps[4*seam+8] if seam < 14 else len(ops)
        row_left = {product[i][0]:i for i in left}
        row_right = {product[i][0]:i for i in right}
        for row in range(4):
            # The new leading panel drains a B input. A single shared row
            # continues directly across the new join, releasing its last A use
            # when these are the closing column panels at its inner index.
            a,b = row_left[row],row_right[row]
            r = [i for i in right if i != b]
            l = [i for i in left if i != a]
            layouts = [(*r,b,a,*l), (*r,b,*l,a), (b,*r,a,*l),
                       (*r,b,a,*reversed(l)), (*reversed(r),b,a,*l)]
            for layout, skeleton in enumerate(layouts):
                for mode in ('preserve','carry'):
                    result = retime(lo,hi,skeleton,mode)
                    if result:
                        yield (seam,row,layout,mode),result

if __name__ == '__main__':
    trials = list(generate())
    Random(468).shuffle(trials)
    scan('hinge', trials)
