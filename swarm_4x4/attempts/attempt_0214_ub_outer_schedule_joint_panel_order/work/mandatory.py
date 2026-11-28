"""Price liveness cliques shared by every completion of a fixed product traversal."""
import argparse
from collections import Counter, defaultdict
from itertools import combinations
import random
import time

from seam import WORK, alloc, base, deps, ops, panels

shape=alloc.extract_liveness_and_cliques(base)
n, births, ends, reads, _, peak=shape
users=defaultdict(list)
for i, op in enumerate(ops):
    for src in op.srcs:
        users[src].append(i)

def must_cliques(lo,hi,products):
    parents={i:set(d for d in deps[i] if d>=lo) for i in range(lo,hi)}
    for a,b in zip(products,products[1:]):
        parents[b].add(a)
    memo={}
    active=set()
    def reach(i):
        if i in memo:
            return memo[i]
        assert i not in active
        active.add(i)
        values=0
        for d in parents[i]:
            values |= 1<<(d-lo) | reach(d)
        active.remove(i)
        memo[i]=values
        return values
    backward=[reach(i) for i in range(lo,hi)]
    forward=[0]*(hi-lo)
    for i, ancestors in enumerate(backward):
        while ancestors:
            bit=ancestors&-ancestors
            forward[bit.bit_length()-1] |= 1<<i
            ancestors-=bit
    masks=[]
    for g in [*range(1,lo+1),*range(hi+1,len(ops)+2)]:
        masks.append(sum(1<<v for v,(b,e) in enumerate(zip(births,ends)) if b<g<=e))
    user_marks=[sum(1<<(i-lo) for i in set(users[v]) if lo<=i<hi) for v in range(n)]
    for i,(past,future) in enumerate(zip(backward,forward)):
        bit=1<<i
        for executed,remaining in ((past,future|bit),(past|bit,future)):
            masks.append(sum(1<<v for v in range(n)
                         if (births[v]<=lo or lo<births[v]<=hi and executed>>(births[v]-lo-1)&1)
                        and (ends[v]>hi or user_marks[v]&remaining)))
    maximal=[]
    for mask in sorted(set(masks),key=int.bit_count,reverse=True):
        if not any(mask&x==mask for x in maximal):
            maximal.append(mask)
    return [[v for v in range(n) if mask>>v&1] for mask in maximal]

def runs(seams, seconds, prefix):
    cap=(peak+2)//2
    alloc.TIER_CAPS_8=tuple(2*t-1 for t in range(1,cap+1))
    deadline=time.monotonic()+seconds
    stats=Counter()
    results=[]
    for seam in seams:
        left,right=panels[seam:seam+2]
        lo=panels[seam-1][-1]+1 if seam else 0
        hi=right[-1]+1
        while hi<len(ops) and ops[hi].code!="mul":
            hi+=1
        orders=[]
        for a,b in ((left,right),(right,left)):
            for slots in list(combinations(range(8),4))[1:-1]:
                x,y=iter(a),iter(b)
                order=tuple(next(x if j in slots else y) for j in range(8))
                orders.append(order)
        orders=list(dict.fromkeys(orders))
        random.Random(214).shuffle(orders)
        for order in orders:
            if time.monotonic()>=deadline:
                break
            cliques=must_cliques(lo,hi,order)
            alloc.extract_liveness_and_cliques=lambda _:(n,births,ends,reads,cliques,peak)
            _,bound,exact=alloc.solve_tier_exact(base,max_tier=cap,need_assignment=False,time_limit=.6)
            if exact:
                stats[seam,bound]+=1
                results.append((seam,bound,order))
            else:
                stats[seam,"unresolved"]+=1
        print("SEAM",seam,sorted([(k[1],v) for k,v in stats.items() if k[0]==seam],
                                 key=lambda x:str(x[0])),flush=True)
    (WORK/f"{prefix}.tab").write_text("".join(f"{s} {b} "+" ".join(map(str,o))+"\n"
                                               for s,b,o in sorted(results)))
if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("prefix")
    p.add_argument("seams",nargs="+",type=int)
    p.add_argument("--seconds",type=float,default=90)
    a=p.parse_args()
    runs(a.seams,a.seconds,a.prefix)
