"""Replay integer capacity-price branching after splitting stage availability."""
import argparse
from collections import Counter
import json
import time

from frontier import Allocation, Trace, WORK, build_graph, mask, members, residual_cases, split_stages
from split_shuffles import search


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--select', type=int, nargs='+', default=[0,1,2,3])
    ap.add_argument('--budget', type=float, default=135)
    ap.add_argument('--nodes', type=int, default=210)
    ap.add_argument('--piece-seconds', type=float, default=26)
    ap.add_argument('--only-unborn', action='store_true')
    ap.add_argument('--prefix', default='stage-price')
    args = ap.parse_args()
    trace = Trace((WORK/'control.ir').read_text())
    alloc = Allocation(trace)
    deadline = time.monotonic()+args.budget
    summary = Counter()
    cases = residual_cases()
    for index in args.select:
        gates,p,q,endpoint,cut = cases[index]
        graph = build_graph(trace,mask(gates),p,q,endpoint,cut,18,1)
        groups = split_stages(trace,graph,endpoint,trace.dest[p])
        for group, (depth,stages,part) in enumerate(groups):
            if args.only_unborn and stages:
                continue
            if part is None:
                print(index,depth,stages,'EMPTY',flush=True)
                summary['empty']+=1
                continue
            if time.monotonic()>=deadline:
                summary['unattempted']+=1
                continue
            result,counts,pending = search(trace,alloc,part,p,q,664,args.nodes,
                                           min(deadline,time.monotonic()+args.piece_seconds))
            status = 'WITNESS' if result else ('OPEN' if pending or counts['unresolved'] or counts['relaxed_only'] else 'CLOSED')
            print(index,depth,stages,status,dict(counts),pending,flush=True)
            summary[status] += 1
            if result:
                order,cost,ir,_ = result
                crossed = [i for i in gates if (i<cut)!=(order.index(i)<cut)]
                record = dict(order=order,target=[p,q],region=list(gates),crossed=crossed,
                              cut=cut,separator=list(members(trace.boundary_at(mask(crossed),cut))),
                              span=order.index(q)-order.index(p),score=cost)
                name = WORK/f'{args.prefix}-{index}-{group}'
                name.with_suffix('.ir').write_text(ir)
                name.with_suffix('.json').write_text(json.dumps(record)+'\n')
    print('summary',dict(summary),flush=True)


if __name__ == '__main__':
    main()
