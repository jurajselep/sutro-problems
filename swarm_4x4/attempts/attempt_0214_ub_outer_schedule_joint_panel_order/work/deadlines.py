"""Sample full topological completions for low-priced interleavings."""
import argparse
from collections import Counter
import heapq
import random
import time

from seam import WORK, alloc, base, deps, ops, panels, release

def graph(lo,hi,product_order):
    successors={i:[] for i in range(lo,hi)}
    pending={i:set(d for d in deps[i] if d>=lo) for i in range(lo,hi)}
    for a,b in zip(product_order,product_order[1:]):
        pending[b].add(a)
    for i,ds in pending.items():
        for d in ds:
            successors[d].append(i)
    return successors,{i:len(ds) for i,ds in pending.items()}

def complete(lo,hi,products,adjacent,rng):
    forward,degree=adjacent
    degree=degree.copy()
    product_time=dict(zip(products,sorted(products)))
    tie={}
    width=rng.choice((.25,1,2,4,8))
    target={i:product_time.get(i,i)+width*rng.gauss(0,1) for i in range(lo,hi)}
    for i in range(lo,hi):
        if ops[i].code=="copy" and forward[i]:
            consumers=[j for j in forward[i] if j in product_time]
            if consumers:
                target[i]=min(product_time[j] for j in consumers)-rng.choice((.15,.5,1,2,4))
        tie[i]=rng.random()
    ready=[(target[i],tie[i],i) for i in degree if not degree[i]]
    heapq.heapify(ready)
    interior=[]
    while ready:
        _,_,i=heapq.heappop(ready)
        interior.append(i)
        for j in forward[i]:
            degree[j]-=1
            if not degree[j]:
                heapq.heappush(ready,(target[j],tie[j],j))
    assert len(interior)==hi-lo
    return (*range(lo),*interior,*range(hi,len(ops)))

def run(seam,args):
    lo=panels[seam-1][-1]+1
    hi=panels[seam+1][-1]+1
    while hi<len(ops) and ops[hi].code!="mul":
        hi+=1
    choices=[]
    for line in (WORK/"ribbon.tab").read_text().splitlines():
        b,bound,*products=map(int,line.split())
        if b==seam and bound<=args.bound:
            choices.append((tuple(products),graph(lo,hi,products)))
    assert choices
    stats=Counter()
    seen=set()
    best=(10**9,0)
    rng=random.Random(214)
    deadline=time.monotonic()+args.seconds
    for i in range(100000):
        if time.monotonic()>=deadline:
            break
        products,edges=choices[i%len(choices)]
        full=complete(lo,hi,products,edges,rng)
        early=release(full)
        if full in seen or not early:
            continue
        seen.add(full)
        trace=alloc.canonicalize_ssa(alloc.SSAProgram([ops[i] for i in full],base.outputs))
        address,cost,exact=alloc.solve_tier_exact(trace,max_tier=7,time_limit=.5)
        stats["optimal" if exact else "unresolved"]+=1
        if address:
            ir=alloc.emit_ir_from_ssa(trace,address)
            assert alloc.verify_and_score_ir(ir)==cost
            stats[cost]+=1
            ranking=(cost,-max(old-new for _,old,new in early))
            if ranking<best:
                best=ranking
                (WORK/f"deadlines{seam}.ir").write_text(ir)
                (WORK/f"deadlines{seam}.order").write_text(" ".join(map(str,full))+"\n")
                print("BEST",cost,early,products,exact,flush=True)
                if cost<665: break
        if len(seen)%250==0:
            print("progress",len(seen),best,stats[665],flush=True)
    print("DONE",len(seen),best,dict(stats),flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("seam",type=int)
    p.add_argument("--bound",type=int,default=665)
    p.add_argument("--seconds",type=float,default=85)
    a=p.parse_args()
    run(a.seam,a)
