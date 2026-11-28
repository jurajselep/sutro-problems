"""Retarget the tightest crossing cases by retiming one nearby arithmetic instruction."""
import argparse
from collections import Counter
import random
import time

from crossings import attempt, guides, schedule_cases
from search_scipy import A,W
from semantic_scout import Trace


def extract(file, mode, transport, options, top):
    with file.open() as stream:
        rows = [line.split() for line in stream if line.startswith('price ')]
    ids = {int(row[1].split('_')[-1]) for row in sorted(rows,key=lambda r:float(r[2]))[:top]}
    print('selected',file.name,sorted(ids),flush=True)
    paths = [W/'control.ir'] + [next(A.glob(f'attempt_{i:04d}_ub_paired_routes*/candidate/best_4x4.ir'))
                               for i in (381,393,406,419,431)]
    rng = random.Random(442)
    seen = set()
    for path in paths:
        trace = Trace(path)
        queue = 0
        for order,crossings in schedule_cases(trace,rng,mode,options=='paired',options=='far'):
            key = tuple((k,trace.ops[k]) for k in order)
            if key in seen:
                continue
            seen.add(key)
            case = len(seen)
            bound = max(g.bound(order,trace.ops,trace) for g in transport)
            if bound<=664:
                queue+=1
                if case in ids:
                    ids.remove(case)
                    yield trace,order,crossings
            if not ids:
                return
            if queue >= {'far':70,'paired':40}.get(options,35):
                break


def retime(trace, order, crossings, radius):
    centers = {order.index(k) for x,y,_ in crossings for k in (x,y)}
    lock = {k for x,y,_ in crossings for k in (x,y)}
    yield order
    for i,k in enumerate(order):
        if k in lock or min(abs(i-c) for c in centers)>radius:
            continue
        for j in range(max(0,i-3),min(len(order),i+4)):
            if j==i:
                continue
            changed = list(order)
            changed.insert(j,changed.pop(i))
            if trace.legal(changed,trace.ops):
                yield changed


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--cap',type=int,default=664)
    ap.add_argument('--seconds',type=int,default=135)
    ap.add_argument('--top',type=int,default=3)
    args=ap.parse_args()
    prices = list(guides())
    start = time.monotonic()
    counts = Counter()
    seen = set()
    for mode,options,name in [('early','','early664'),('late','','late664'),
                              ('late','far','far664'),('all','paired','coupled664')]:
        for trace,order,crossings in extract(W/f'{name}.log',mode,prices,options,args.top):
            survivors = []
            for altered in retime(trace,order,crossings,5):
                key = tuple((k,trace.ops[k]) for k in altered)
                if key in seen:
                    continue
                seen.add(key)
                counts['orders']+=1
                raw = max(g.bound(altered,trace.ops,trace) for g in prices)
                if raw>args.cap:
                    counts['free_excluded']+=1
                else:
                    survivors.append((altered!=order,abs(raw-args.cap),len(seen),altered))
            print('neighborhood',name,len(survivors),crossings,flush=True)
            for _,_,case,altered in sorted(survivors):
                if time.monotonic()-start>args.seconds:
                    print('summary',dict(counts),round(time.monotonic()-start,3),flush=True)
                    return
                tag = f'zoom_{args.cap}_{case:04d}'
                counts['priced']+=1
                status,cost = attempt(trace,altered,crossings,prices,args.cap,40,tag,
                                      slots=1,fork=False,width=3,extra_all=False)
                counts[status]+=1
                if cost is not None:
                    print('summary',dict(counts),round(time.monotonic()-start,3),flush=True)
                    return
    print('summary',dict(counts),round(time.monotonic()-start,3),flush=True)


if __name__=='__main__':
    main()
