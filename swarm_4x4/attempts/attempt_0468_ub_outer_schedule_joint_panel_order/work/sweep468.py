"""Replay every adjacent panel in a bounded, single-seam window."""
import argparse
from itertools import permutations
import random
from types import SimpleNamespace

from panel468 import product, ops
from zipper468 import solve

p = argparse.ArgumentParser()
p.add_argument('mode', choices=['narrow','wide','row3','late','row3split'])
p.add_argument('--cap',type=int,default=665)
p.add_argument('--seconds',type=int,default=9)
p.add_argument('--price-passes',type=int,default=0)
args = p.parse_args()
ps = list(product)
jobs = []
if args.mode == 'row3split':
    incumbent_tail = [(131,128),(128,132),(132,129)]
    for split in ((125,131),(131,125)):
        jobs.append((119,137,14,['A33'],incumbent_tail+[split],True))
elif args.mode == 'row3':
    for tail in permutations((128,129,132)):
        chain = (131,*tail)
        jobs.append((119,137,14,['A33'],list(zip(chain,chain[1:])),True))
else:
    for seam in range(15):
        left = ps[4*seam:4*seam+4]
        right = ps[4*seam+4:4*seam+8]
        if args.mode == 'narrow':
            lo = left[1]
            hi = min(right[-1]+1, lo+14)
        elif args.mode == 'wide':
            lo = max(0,left[0]-1)
            hi = min(right[-1]+3, lo+19, len(ops))
        else:
            if seam < 10:
                continue
            lo = left[-2]
            hi = min(lo+18,len(ops))
        if hi > right[0]:
            jobs.append((lo,hi,seam,None,[],False))
random.Random(468).shuffle(jobs)
for index,(lo,hi,seam,target,before,no_mix) in enumerate(jobs):
    name = f'{args.mode}-{args.cap}-{index}'
    print('CASE', name, (lo,hi), 'PANEL', seam, 'BEFORE', before, flush=True)
    solve(SimpleNamespace(name=name,lo=lo,hi=hi,panel=seam,target=target,before=before,
                          cap=args.cap,seconds=args.seconds,workers=1,nodes=14000,
                          no_mix=no_mix,price_passes=args.price_passes))
