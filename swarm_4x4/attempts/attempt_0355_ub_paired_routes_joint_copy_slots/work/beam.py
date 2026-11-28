"""Compound legal block moves across both endpoints of the coalesced lifetime."""
import argparse
import ast
from collections import Counter, defaultdict
from pathlib import Path
import random
import time

from exchange import candidate, allocate, make_case, ea, WORK


def mutate(order, hot, rng):
    width = rng.choices((1,2,3,4,5),weights=(8,6,4,2,1))[0]
    focal=order.index(rng.choice(hot))
    start=max(0,min(len(order)-width,focal+rng.randrange(-5,5)))
    moved=order[start:start+width]
    rest=order[:start]+order[start+width:]
    target=max(0,min(len(rest),start+rng.randrange(-8,9)))
    return rest[:target]+moved+rest[target:]


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('paths',type=Path,nargs='+')
    ap.add_argument('--seconds',type=int,default=115)
    ap.add_argument('--seed',type=int,default=355)
    ap.add_argument('--label',default='beam')
    ap.add_argument('--capture',action='store_true')
    ap.add_argument('--hints',nargs='*',type=Path,default=[])
    ap.add_argument('--b-only',action='store_true')
    args=ap.parse_args()
    rng=random.Random(args.seed)
    stop=time.monotonic()+args.seconds
    hints=[ast.literal_eval(path.read_text()) for path in args.hints]
    cases=[]
    seen=set()
    stats=Counter()
    best=(667,0)
    for path in args.paths:
        for case in make_case(path):
            a,b,root,readers,nodes,cuts,_,outputs,_=case
            if args.b_only and root not in range(28,32):
                continue
            initial=tuple(nodes)
            moves=[initial]
            for hint in hints:
                if Path(hint['seed'])!=path or hint['replicas']!=case[:3]:
                    continue
                edit=dict(hint.get('permutation',[]))
                moves.append(hint.get('order',tuple(edit.get(v,v) for v in initial)))
            hot=tuple(sorted(readers|set(cuts)))
            cases.append((path,case,initial,hot,moves))
    pool=defaultdict(dict)
    def price(k,order,capture=False):
        nonlocal best
        path,case,original,hot,_=cases[k]
        if (k,order,capture) in seen:
            return
        seen.add((k,order,capture))
        stats['unique orders']+=1
        for p,eligible,raw,shrink,cuts in candidate(case,order,capture):
            if time.monotonic()>stop:
                break
            loc,score,exact=allocate(p,cutoff=670,eligible=eligible,time_limit=.3)
            stats[score if loc else 'bound or timeout']+=1
            if not loc:
                continue
            pool[k][order]=min(pool[k].get(order, (999,0,0)),
                               (score,-shrink,-sum(x!=y for x,y in zip(order,original))))
            if len(pool[k])>24:
                pool[k].pop(max(pool[k],key=pool[k].get))
            if (score,-shrink)>=best:
                continue
            best=score,-shrink
            ir=ea.emit_ir_from_ssa(p,loc)
            assert ea.verify_and_score_ir(ir)==score
            hits=[(raw[i-32].dest,raw[i-32].code,raw[i-32].srcs) for i in eligible if loc[i]==1]
            detail=dict(seed=str(path),replicas=case[:3],readers=sorted(case[3]),span=case[6],
                        shrink=shrink,cuts=cuts,hits=hits,exact=exact,score=score,order=order)
            print({v:x for v,x in detail.items() if v!='order'},flush=True)
            (WORK/f'{args.label}.ir').write_text(ir)
            (WORK/f'{args.label}.txt').write_text(repr(detail)+'\n')
    for k,(_,_,_,_,hints) in enumerate(cases):
        for order in hints:
            price(k,order,args.capture)
    for trial in range(1000000):
        if not cases or time.monotonic()>stop:
            break
        k=trial%len(cases) if trial%3 else rng.choice(list(pool) or list(range(len(cases))))
        path,case,initial,hot,hints=cases[k]
        seeds=pool[k]
        if seeds and rng.random()<.85:
            ranked=sorted(seeds,key=seeds.get)
            order=rng.choice(ranked[:rng.choice((3,6,24))])
        else:
            order=rng.choice(hints)
        for _ in range(rng.choice((1,1,1,2,2,3))):
            order=mutate(order,hot,rng)
        price(k,order,args.capture and rng.random()<.22)
    print('finish',dict(stats),flush=True)

if __name__=='__main__':
    main()
