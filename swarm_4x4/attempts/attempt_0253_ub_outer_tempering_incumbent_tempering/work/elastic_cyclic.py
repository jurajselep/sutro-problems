"""Search a mixed exterior/tile schedule for cyclic Winograd circuits."""
import argparse
import ast
from collections import Counter, defaultdict
from pathlib import Path
import random
import time
import math
from cyclic import rotated
from probe import base, tiles, prepare, schedule, measure

def graph(tile_id, flips, direction, alt):
    tile=tiles[tile_id]
    old,_,_=prepare(tile,(0,0,0),'winograd')
    new=rotated(tile,flips,direction,alt)
    outputs={base.outputs[4*r+c] for r in tile[0] for c in tile[2]}
    included=set(outputs)
    for op in reversed(old):
        if op.dest in included and op.code in ('add','sub'):
            included.update(op.srcs)
    follow=[op for op in old if op.dest in included and op.code in ('add','sub')]
    keep=[op for op in old if op not in follow]
    new.extend(follow)
    demand={v:float(v) for v in outputs}
    floor={}
    default={}
    for op in reversed(new):
        for v in op.srcs:
            demand[v]=min(demand.get(v,10**5),demand[op.dest]-.15)
    existing={op.dest for op in keep}
    for op in new:
        floor[op.dest]=max(floor.get(v,v+.05 if v in existing else -1000) for v in op.srcs)
        default[op.dest]=max(floor[op.dest],demand[op.dest])
    return keep,new,[floor[op.dest] for op in new],[default[op.dest] for op in new]

def solve(args):
    records={}
    for line in Path('work/cyclic.log').read_text().splitlines():
        if not line.startswith('trial'):
            continue
        rec=line.split()
        key=(int(rec[1]),ast.literal_eval(' '.join(rec[2:5])),int(rec[5]),rec[6]=='True')
        score=int(rec[8])
        val=(score,int(rec[7]))
        records[key]=min(val,records.get(key,val))
    selected=sorted(records,key=lambda k:records[k])[:args.top]
    start=time.monotonic()
    rng=random.Random(args.seed)
    seen=set()
    stat=Counter()
    best=10**5
    jobs=[]
    for k in selected:
        old,new,floor,initial=graph(*k)
        shifts=(-8,0,8,0,0)
        offset=shifts[records[k][1]]
        priorities=[x+offset for x in initial]
        jobs.append([k,old,new,floor,priorities,{}])
    while time.monotonic()-start<args.seconds:
        k,old,new,floor,p,routes=rng.choice(jobs)
        current=10**5
        for turn in range(70):
            if time.monotonic()-start>=args.seconds:
                break
            q=p.copy()
            next_routes=routes.copy()
            for _ in range(rng.choice((1,1,2,3,5))):
                i=rng.randrange(len(q))
                op=new[i]
                if rng.random()<.3:
                    v=rng.choice(op.srcs)
                    if v<32:
                        next_routes[op.dest,v]=rng.randrange(3)
                else:
                    q[i]+=rng.choice((-13,-7,-4,-2,2,4,7,13))
            trial=schedule(old,new,[max(a,b) for a,b in zip(q,floor)],next_routes)
            key=tuple(trial.ops),trial.outputs
            if key in seen:
                continue
            seen.add(key)
            stat['checked']+=1
            ir,cost,exact=measure(trial,cutoff=min(current+4,best+12),limit=.16)
            if not ir:
                continue
            if cost<best:
                best=cost
                Path(args.output).write_text(ir)
                print('best',cost,exact,k,dict(stat),flush=True)
            temp=2.6*(.13**(turn/69))
            if cost<current or rng.random()<math.exp(min(0,(current-cost)/temp)):
                current,p,routes=cost,q,next_routes
                stat['accepted']+=1
                for job in jobs:
                    if job[0]==k and current<=best+3:
                        job[-2:]=[p,routes]
                        break
    print('done',best,dict(stat),flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('output')
    parser.add_argument('--seconds',type=float,default=110)
    parser.add_argument('--seed',type=int,default=25351)
    parser.add_argument('--top',type=int,default=9)
    solve(parser.parse_args())
