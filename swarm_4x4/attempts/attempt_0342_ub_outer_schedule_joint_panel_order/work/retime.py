"""Retime one gate in a mixed-boundary trace while keeping the boundary fixed."""
import argparse
from collections import Counter
import itertools
import random
import time

import probe


def candidates(order,window,distance):
    lo,hi = window
    for src in range(lo,hi):
        for dst in range(max(lo,src-distance),min(hi,src+distance+1)):
            if src == dst:
                continue
            reduced = order[:src]+order[src+1:]
            if src > dst and probe.deps[order[src]].intersection(order[dst:src]):
                continue
            if src < dst and any(order[src] in probe.deps[j] for j in order[src+1:dst+1]):
                continue
            yield (src,dst), reduced[:dst]+(order[src],)+reduced[dst:]


def run(args):
    rng = random.Random(342)
    clock = time.monotonic()
    l,r = [set(p) for p in probe.panels[args.seam:args.seam+2]]
    label = f'retime{args.seam}'
    orders = []
    for anchor in args.anchors:
        orders.append(tuple(map(int,(probe.WORK/f'{anchor}.order').read_text().split())))
    if args.seam == 14:
        orders.extend(order for _,order in probe.pilot())
    seen = set()
    counts = Counter()
    best = (float('inf'),0)
    for depth in range(args.depth):
        new = []
        for anchor in orders:
            assert sorted(anchor) == list(probe.identity)
            todo = list(candidates(anchor,args.window,args.distance))
            rng.shuffle(todo)
            for move,order in todo:
                if time.monotonic()-clock > args.seconds:
                    break
                assert order[:args.window[0]] == probe.identity[:args.window[0]]
                assert order[args.window[1]:] == probe.identity[args.window[1]:]
                if order in seen:
                    continue
                seen.add(order)
                side = [i in l for i in order if i in l or i in r]
                if sum(a!=b for a,b in zip(side,side[1:]))<2:
                    continue
                release = probe.release(order)
                if not release:
                    continue
                cost,exact,ir = probe.solve(order,limit=.5,unrestricted=True)
                counts[(cost,exact)] += 1
                if ir is None:
                    continue
                gain=max(old-end for _,old,end in release)
                merit = cost,-gain
                print('probe',depth,move,cost,exact,flush=True)
                if merit < best:
                    best = merit
                    (probe.WORK/f'{label}.ir').write_text(ir)
                    (probe.WORK/f'{label}.order').write_text(' '.join(map(str,order))+'\n')
                    print('BEST',merit,release,order[args.window[0]:args.window[1]],flush=True)
                if cost <= best[0]+1:
                    new.append((merit,order))
            if time.monotonic()-clock > args.seconds:
                break
        if not new or time.monotonic()-clock > args.seconds:
            break
        orders = [o for _,o in sorted(new)[:args.width]]
    print('DONE',sum(counts.values()),best,counts,flush=True)


if __name__ == '__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('seam',type=int)
    ap.add_argument('anchors',nargs='*')
    ap.add_argument('--window',type=int,nargs=2,required=True)
    ap.add_argument('--distance',type=int,default=5)
    ap.add_argument('--seconds',type=float,default=90)
    ap.add_argument('--depth',type=int,default=8)
    ap.add_argument('--width',type=int,default=8)
    run(ap.parse_args())
