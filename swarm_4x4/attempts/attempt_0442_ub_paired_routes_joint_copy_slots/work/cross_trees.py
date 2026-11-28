"""Reassociate the outgoing or incoming reduction while preserving crossed products."""
from collections import Counter
import argparse
import ast
import time

from crossings import attempt, guides
from search_scipy import W
from semantic_scout import Trace


def rotations(trace, endpoints):
    for outer,(code,children) in trace.ops.items():
        if outer[1] not in endpoints or code!='add':
            continue
        for inner,z in (children,children[::-1]):
            if trace.ops[inner][0]!='add' or len(trace.successors[inner])!=1:
                continue
            pair = trace.ops[inner][1]
            for x,y in (pair,pair[::-1]):
                new = ('C',outer[1],y[2]|z[2])
                if new in trace.ops:
                    continue
                ops = trace.ops.copy()
                ops.pop(inner)
                ops[new] = ('add',(y,z))
                ops[outer] = ('add',(x,new))
                stripped = [k for k in trace.order if k!=inner]
                earliest = max(stripped.index(y),stripped.index(z))+1
                latest = stripped.index(outer)
                for pos in range(earliest, latest+1):
                    order = stripped[:pos]+[new]+stripped[pos:]
                    if trace.legal(order,ops):
                        yield order,ops,inner,new


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--cap',type=int,default=664)
    p.add_argument('--seconds',type=int,default=95)
    args = p.parse_args()
    start = time.monotonic()
    transport = list(guides())
    seen = set()
    counts = Counter()
    candidates = []
    for line in (W/'free.log').read_text().splitlines():
        if line.startswith('free_'):
            space = line.split(maxsplit=6)
            candidates.append((int(space[1]),space[0],ast.literal_eval(space[6])))
    for _,tag,crossings in sorted(candidates):
        if time.monotonic()-start>args.seconds:
            break
        trace = Trace(W/f'{tag}.ir')
        endpoints = {k[1] for x,y,_ in crossings for k in (x,y)}
        for order,ops,old,new in rotations(trace,endpoints):
            if time.monotonic()-start>args.seconds:
                break
            key=tuple((k,ops[k]) for k in order)
            if key in seen:
                continue
            seen.add(key)
            counts['orders']+=1
            bound=max(g.bound(order,ops,trace) for g in transport)
            if bound>args.cap:
                counts['free_excluded']+=1
                continue
            updated = tuple((new if x==old else x,new if y==old else y,v) for x,y,v in crossings)
            dest = f'tree_{args.cap}_{len(seen):04d}'
            old_ops = trace.ops
            trace.ops = ops
            counts['priced']+=1
            status,cost=attempt(trace,order,updated,transport,args.cap,35,dest,
                                slots=1,fork=False,width=3,extra_all=False)
            trace.ops = old_ops
            counts[status]+=1
            if cost is not None:
                print('summary',dict(counts),flush=True)
                return
    print('summary',dict(counts),round(time.monotonic()-start,3),flush=True)


if __name__=='__main__':
    main()
