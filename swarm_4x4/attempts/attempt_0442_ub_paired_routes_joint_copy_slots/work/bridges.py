"""Interleave two same-row packets so one cheap A replica can serve both products."""
import argparse
from collections import Counter
from itertools import combinations
import random
import time

from crossings import attempt, guides, seams
from search_scipy import A, W
from semantic_scout import Trace


def bridge_orders(trace):
    sequence = trace.order
    for outgoing,incoming,bvalue in seams(trace,64,112,False,False):
        boundary = sequence.index(incoming)
        donor = next((op for op in reversed(sequence[:boundary])
                      if op[1]==outgoing[1] and op[2]==8),None)
        if donor is None:
            continue
        src, dst = donor[1], donor[1]//4*4 + incoming[1]%4
        if src==dst:
            continue
        left = [k for k in sequence if k[1]==src and (k[2]&8)]
        right = [k for k in sequence if k[1]==dst and (k[2]&8)]
        if not right or len(left)<2 or len(right)<2:
            continue
        if left[0] != donor or right[0][2]!=8 or sequence.index(right[0])<boundary:
            continue
        if not all(k in sequence for k in (donor, outgoing)):
            continue
        for p in combinations(range(len(left)+len(right)),len(left)):
            indices = set(p)
            le,ri = iter(left),iter(right)
            merged = [next(le if i in indices else ri) for i in range(len(left)+len(right))]
            # Couple two arithmetic reads of the very same A into one bridge.
            if abs(merged.index(left[0])-merged.index(right[0]))!=1:
                continue
            if merged.index(right[0])>merged.index(outgoing):
                continue
            rest = [k for k in sequence if k not in merged]
            start = min(sequence.index(k) for k in merged)
            around = {donor,outgoing,right[0],right[-1]}
            for shift in range(-2,4):
                i = start+shift
                if not 0<=i<=len(rest):
                    continue
                order = rest[:i] + merged + rest[i:]
                if trace.legal(order,trace.ops):
                    yield order,((outgoing,right[0],bvalue),),around


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--cap',type=int,default=664)
    ap.add_argument('--seconds',type=int,default=130)
    args = ap.parse_args()
    transport = list(guides())
    paths = [W/'control.ir'] + [next(A.glob(f'attempt_{i:04d}_ub_paired_routes*/candidate/best_4x4.ir'))
                               for i in (381,393,406,419,431)]
    counts = Counter()
    seen = set()
    start = time.monotonic()
    rng = random.Random(442)
    for seed in paths:
        trace = Trace(seed)
        menu = list(bridge_orders(trace))
        rng.shuffle(menu)
        queue = []
        for order,crossing,_ in menu:
            if time.monotonic()-start>args.seconds:
                break
            key = tuple((k,trace.ops[k]) for k in order)
            if key in seen:
                continue
            seen.add(key)
            counts['orders']+=1
            bound = max(g.bound(order,trace.ops,trace) for g in transport)
            if bound>args.cap:
                counts['free_excluded']+=1
                continue
            queue.append((abs(bound-args.cap),counts['orders'],order,crossing))
        for _,index,order,crossing in sorted(queue):
            if time.monotonic()-start>args.seconds:
                break
            tag = f'bridge_{args.cap}_{index:04d}'
            counts['priced']+=1
            status,cost = attempt(trace,order,crossing,transport,args.cap,45,tag,
                                  slots=1,fork=False,width=3,extra_all=False)
            counts[status]+=1
            if cost is not None:
                print('summary',dict(counts),flush=True)
                return
    print('summary',dict(counts),round(time.monotonic()-start,3),flush=True)


if __name__=='__main__':
    main()
