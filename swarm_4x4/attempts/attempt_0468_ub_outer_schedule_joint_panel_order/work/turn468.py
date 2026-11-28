"""Fix a row across adjacent column panels while retiming the boundary."""
import argparse
from random import Random
from types import SimpleNamespace

from panel468 import ops, product
from zipper468 import solve

p = argparse.ArgumentParser()
p.add_argument('--cap',type=int,default=664)
p.add_argument('--seconds',type=int,default=8)
args = p.parse_args()
ps = list(product)
cases = []
for k in range(4):
    p = 4*k+2
    left, right = ps[4*p:4*p+4], ps[4*p+4:4*p+8]
    for row in range(4):
        l = next(i for i in left if product[i][0] == row)
        r = next(i for i in right if product[i][0] == row)
        if r == right[0]:
            continue
        lo, hi = left[0], min(len(ops), right[-1]+2)
        if hi-lo > 24:
            lo = left[-2]
            # The unmovable left prefix precedes the local row turn.
            if l < lo:
                continue
        left_tail = [i for i in left if lo <= i < hi and i != l]
        pairs = [(i,l) for i in left_tail]+[(l,r)]+[(r,i) for i in right if i != r]
        cases.append((k,row,p,lo,hi,pairs))
Random(468).shuffle(cases)
for k,row,p,lo,hi,predecessors in cases:
    name = f'turn-{args.cap}-{k}-{row}'
    print('CASE', name, (lo,hi), 'PANEL',p, 'BEFORE',predecessors, flush=True)
    solve(SimpleNamespace(name=name,lo=lo,hi=hi,panel=p,target=['A'+str(row)+str(k)],
                          before=predecessors,cap=args.cap,seconds=args.seconds,workers=1,nodes=32000,
                          no_mix=True,price_passes=2))
