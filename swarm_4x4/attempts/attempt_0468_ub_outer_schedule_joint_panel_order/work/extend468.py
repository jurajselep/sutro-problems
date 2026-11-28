"""Extend the fold and copy margins while interleaving only one product seam."""
from random import Random
from types import SimpleNamespace

from panel468 import ops, product
from zipper468 import solve

ps = list(product)
seams = [3,7,8,11,12,13,14]
Random(468).shuffle(seams)
for p in seams:
    left, right = ps[4*p:4*p+4], ps[4*p+4:4*p+8]
    lo = max(0,left[-2]-3)
    hi = min(len(ops),lo+23,right[-1]+5)
    active = [i for i in left+right if lo <= i < hi]
    if not any(i in right for i in active):
        continue
    before, after = ([i for i in ps if lo <= i < left[0]],
                     [i for i in ps if right[-1] < i < hi])
    pairs = list(zip(before,before[1:])) + list(zip(after,after[1:]))
    if before:
        pairs += [(before[-1],i) for i in active]
    if after:
        pairs += [(i,after[0]) for i in active]
    print('CASE', p, (lo,hi), 'EXTERIOR PRODUCT PRECEDENCE', pairs, flush=True)
    solve(SimpleNamespace(name=f'extended-{p}',lo=lo,hi=hi,panel=p,target=None,
                          before=pairs,cap=665,seconds=9,workers=1,nodes=34000,
                          no_mix=False,price_passes=2))
