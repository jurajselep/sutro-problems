"""Dual-price all prior copy gaps on distinct product/add packet orders."""
from collections import Counter
from pathlib import Path
import argparse
import random
import sys
import time

from packet import ea, input_routes, packets, rebuild
from pin import allocate

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(next(HERE.parents[1].glob('attempt_0106*/work'))))
from price import SCALE, Screen


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('source', type=Path)
    parser.add_argument('label')
    parser.add_argument('--roots', nargs='+', type=int, default=[28,29,30,31])
    parser.add_argument('--radius', type=int, default=8)
    parser.add_argument('--cap', type=int, default=664)
    parser.add_argument('--seconds', type=int, default=120)
    parser.add_argument('--all-served', action='store_true')
    parser.add_argument('--paired', action='store_true')
    args = parser.parse_args()
    start = time.monotonic()
    rng = random.Random(467)
    base,_ = ea.parse_ir_to_ssa(args.source.read_text())
    orders = [(None,base,args.roots)]
    extra = [(move,trace,[root]) for root in args.roots
             for move,trace in packets(base,root,args.radius,args.paired)]
    rng.shuffle(extra)
    orders.extend(extra)
    totals = Counter()
    seen = set()
    orders_seen = set()
    best, rank = args.cap, ()
    for move,program,roots in orders:
        if time.monotonic()-start >= args.seconds:
            break
        key = (tuple(program.ops),tuple(roots))
        if key in orders_seen:
            continue
        orders_seen.add(key)
        screen = Screen(program,8)
        totals['orders'] += 1
        trial_count = 0
        for overlap in (False, True):
            n, ranked = screen.ranked(roots,best,requires_original=args.all_served,
                                       requires_overlap=overlap,late=2)
            totals['projected'] += n
            totals['screen_survivors'] += len(ranked)
            for bound, (root,a,b,part), _ in ranked:
                if bound > best*SCALE or time.monotonic()-start >= args.seconds:
                    break
                reads = [i for i,_ in screen.uses[root]]
                if not min(i for i,k in zip(reads,part) if k==1) < b:
                    continue
                trace = rebuild(program,{root:((a,b),part)})
                key = tuple(trace.ops),trace.outputs
                if key in seen:
                    continue
                seen.add(key)
                trial_count += 1
                addr, score, exact = allocate(trace,(),best)
                if not addr:
                    totals['excluded' if exact else 'unresolved'] += 1
                    continue
                assert score*SCALE >= bound
                totals[score,exact] += 1
                _,cc,us = input_routes(trace)
                homes = [addr[root]] + [addr[trace.ops[idx].dest] for idx in cc[root]]
                tiers = list(map(ea.addr_cost,homes))
                handoffs = []
                for k,(i,_) in zip(part,us[root]):
                    if k!=1 or i+1>=len(trace.ops):
                        continue
                    v = trace.ops[i].dest
                    if v in trace.ops[i+1].srcs:
                        handoffs.append((i,addr[v],addr[trace.ops[i+1].dest]))
                quality = (len(set(part)),len(set(tiers)),bool(move),
                           any(x==y==1 for _,x,y in handoffs),b-a)
                if exact and (score < best or (score == best and quality > rank)):
                    best,rank = score,quality
                    ir = ea.emit_ir_from_ssa(trace,addr)
                    assert ea.verify_and_score_ir(ir)==score
                    (HERE/f'{args.label}.ir').write_text(ir)
                    recipe=(str(args.source),move,root,((a,b),part),score,homes,handoffs)
                    (HERE/f'{args.label}.recipe').write_text(repr(recipe)+'\n')
                    print('witness',recipe,'bound',bound/SCALE,flush=True)
        if totals['orders'] % 25 == 0:
            print('progress',dict(totals),round(time.monotonic()-start,1),flush=True)
    print('summary',len(seen),dict(totals),round(time.monotonic()-start,1),flush=True)


if __name__ == '__main__':
    main()
