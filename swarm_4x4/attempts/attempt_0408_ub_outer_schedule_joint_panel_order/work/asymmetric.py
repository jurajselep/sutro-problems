"""Rotate row-selected ribbons at one asymmetric 4x8 or 8x4 panel seam."""
import argparse
import random
from itertools import combinations

from panel import identity, ops, products, scan
from stripe import weave

def trials():
    ps = list(products)
    for seam in range(1,15):
        for step_l, step_r in ((8,4),(4,8)):
            q = 4*seam
            if q-step_l < 0 or q+step_r > len(ps):
                continue
            left, right = ps[q-step_l:q], ps[q:q+step_r]
            # Focus on true mixed-index panels: at least one side contains
            # two columns with different positions in the incumbent traversal.
            if len({products[i][1:] for i in left+right}) < 3:
                continue
            lo, hi = max(0,left[0]-1), right[-1]+1
            while hi < len(ops) and ops[hi].code == "add":
                hi += 1
            window = set(identity[lo:hi])
            gates = set(left+right)
            prep = {i for i in window if ops[i].code == "copy"}
            for n in (1,2,3):
                for rows_tuple in combinations(range(4),n):
                    rows = set(rows_tuple)
                    for mask in (1,2,3):
                        a = [i for i in left if (products[i][0] in rows) == bool(mask&1)]
                        b = [i for i in right if (products[i][0] in rows) == bool(mask&2)]
                        l_rest = [i for i in left if i not in a]
                        r_rest = [i for i in right if i not in b]
                        for layout in ("single", "restart"):
                            if layout == "single":
                                desired = l_rest + b + a + r_rest
                            else:
                                desired = a + r_rest + l_rest + b
                            for mode in ("stable","late"):
                                inner = weave(window,gates,prep,desired,mode)
                                order = identity[:lo]+inner+identity[hi:]
                                yield (seam,step_l,step_r,rows_tuple,mask,layout,mode),order

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--limit",type=int,default=1000)
    args = ap.parse_args()
    pool = list(trials())
    random.Random(408).shuffle(pool)
    scan(pool[:args.limit],"asymmetric")
