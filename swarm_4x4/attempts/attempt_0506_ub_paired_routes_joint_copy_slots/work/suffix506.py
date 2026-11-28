"""Test the release of B[3,0]'s tier-one capture inside the final panel."""
import argparse
from collections import Counter
import json

import numpy as np

from budget_master import enumerate_routes, solve
from crossings import guides
from handoff import lp_prices
from search_scipy import Model, W, dyadic_bound, ea
from semantic_scout import Trace


def build(seed, release, donor, after, fork, slots):
    trace = Trace(seed)
    program, _ = ea.parse_ir_to_ssa(seed.read_text())
    extra = Counter()
    gap = copies = 0
    for i, op in enumerate(program.ops):
        if op.code == 'copy':
            copies += 1
            continue
        extra[i] = max(0, (slots if gap>=91 else 1)-copies)
        gap += 1
        copies = 0
    extra[len(program.ops)] = slots
    model = Model(seed, extra)
    b = next(r for r,k in trace.keys.items() if k==('B',3,0))
    reads = np.flatnonzero(model.reads[b])
    if release:
        first = reads[release-1]
        model.need[b,first] |= 1
        model.ban[b,first+1:reads[after]+1] |= 1
        if fork:
            model.need[b,first:first+2] |= 1<<(fork-1)
        if donor:
            product = [i for i,x in enumerate(model.events) if x is not None and x[0]=='mul' and i in reads]
            use = product[release-1 if donor=='release' else release]
            value = model.events[use][1]
            model.need[value,use+1] |= 1
    return trace,model


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--cap',type=int,default=665)
    p.add_argument('--slots',type=int,default=2)
    p.add_argument('--fork',type=int,default=0)
    p.add_argument('--seconds',type=float,default=4)
    p.add_argument('--limit',type=int,default=2800)
    p.add_argument('--control',action='store_true')
    p.add_argument('--seed',default='control.ir')
    a=p.parse_args()
    cases=[(0,None,0)] if a.control else [(r,d,r+extent) for r in (1,2,3)
            for extent in (0,1) if r+extent<4 for d in (None,'release','next')]
    archives = list(guides())
    for release,donor,after in cases:
        seed=W/a.seed
        tag=f'suffix_{a.cap}_{a.slots}_{a.fork}_{release}_{donor}_{after}'
        trace, model = build(seed,release,donor,after,a.fork,a.slots)
        warm=max((g.warm(model,trace.order) for g in archives),
                 key=lambda p:dyadic_bound(model,p,3)[0])
        dual,bound,it,stage=lp_prices(model,warm,3,a.cap,38)
        print('suffix',tag,bound,it,stage,flush=True)
        if bound>a.cap:
            continue
        warm_start=a.control
        if warm_start:
            model.add_paths(model.baseline)
        _,ready,truncated=enumerate_routes(model,dual,3,a.cap,a.limit,trim=not a.fork)
        print('menu',tag,len(model.columns),truncated,ready,flush=True)
        if ready:
            result=solve(model,a.cap,a.seconds,tag,warm_start=warm_start,diversify=warm_start)
            if result is not None:
                (W/f'{tag}_config.json').write_text(json.dumps(
                    [a.seed,release,donor,after,a.fork,a.slots])+'\n')
                if not a.control:
                    return


if __name__=='__main__':
    main()
