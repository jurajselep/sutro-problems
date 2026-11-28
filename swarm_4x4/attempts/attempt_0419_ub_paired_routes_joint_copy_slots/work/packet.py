"""Reorder the merged B panel as product/first-add packets."""
import argparse
from collections import Counter
from itertools import permutations, product
from pathlib import Path
import random
import sys
import time

WORK = Path(__file__).resolve().parent
sys.path.insert(0, str(next(WORK.parents[1].glob('attempt_0355*/work'))))
from exchange import ATTEMPTS, allocate, candidate, ea, make_case


def schedules(case):
    a, b, root, readers, nodes, cuts, span, outs, loc = case
    order = tuple(nodes)
    readers = sorted(readers)
    chains = {}
    for v in readers:
        chain = [v]
        while chain[-1] not in outs:
            uses = [o for o in nodes.values() if chain[-1] in o.srcs]
            if len(uses) != 1 or uses[0].code != 'add':
                return
            chain.append(uses[0].dest)
        chains[v] = chain
    body = {v for chain in chains.values() for v in chain}
    lo, hi = order.index(min(body)), order.index(max(body))
    others = tuple(v for v in order[lo:hi+1] if v not in body)
    if len(others) > 2:
        return
    for perm in permutations(readers):
        for splits in product(*(range(len(chains[v])+1) for v in perm)):
            if any(s==0 for s in splits):
                continue
            front = tuple(x for v,s in zip(perm,splits) for x in chains[v][:s])
            tails = [tuple(chains[v][s:]) for v,s in zip(perm,splits) if s<len(chains[v])]
            for tailperm in permutations(tails):
                panel = front + sum(tailperm, ())
                for j in range(len(panel)+1) if others else (0,):
                    yield order[:lo]+panel[:j]+others+panel[j:]+order[hi+1:]


def run():
    parser = argparse.ArgumentParser()
    parser.add_argument('seeds', nargs='+')
    parser.add_argument('--seconds', type=float, default=30)
    parser.add_argument('--cap', type=int, default=667)
    parser.add_argument('--label', default='packet')
    args = parser.parse_args()
    trials = []
    for key in args.seeds:
        path = next(ATTEMPTS.glob('attempt_'+key+'*/candidate/best_4x4.ir'))
        for case in make_case(path):
            if case[6] <= 22:
                trials += [(path,case,order) for order in schedules(case)]
    rng = random.Random(419)
    rng.shuffle(trials)
    print('orders in menu',len(trials),flush=True)
    best = (args.cap+1,0)
    stats = Counter()
    stop = time.monotonic()+args.seconds
    seen = set()
    for path,case,order in trials:
        if time.monotonic()>stop:
            break
        stats['orders'] += 1
        for p,eligible,raw,shrink,cuts in candidate(case,order):
            key = (tuple(p.ops),p.outputs,eligible)
            if key in seen:
                continue
            seen.add(key)
            loc,cost,exact = allocate(p,cutoff=min(args.cap,best[0]),eligible=eligible,time_limit=.4)
            stats[cost if loc is not None else ('cutoff' if cost < 10**9 else 'unknown')] += 1
            if loc is None or (cost,-shrink)>=best:
                continue
            best = (cost,-shrink)
            ir = ea.emit_ir_from_ssa(p,loc)
            assert ea.verify_and_score_ir(ir)==cost
            v=case[0]
            info = dict(seed=str(path),replicas=case[:3], readers=sorted(case[3]),
                        shrink=shrink, cuts=cuts, hits=[raw[i-32].dest for i in eligible if loc[i]==1],
                        locations={o.dest:loc[i] for i,o in enumerate(raw,32)},
                        exact=exact, cost=cost,order=order)
            (WORK/(args.label+'.ir')).write_text(ir)
            (WORK/(args.label+'.txt')).write_text(repr(info)+'\n')
            print({k:v for k,v in info.items() if k not in ('order','locations')},flush=True)
    print('finish',dict(stats),flush=True)

if __name__=='__main__':
    run()
