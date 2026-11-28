"""Independent scalar Walsh checks across all masks of each high-set size."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import json
W=Path(__file__).resolve().parent
inv=[0,1,9,14,13,11,7,6,15,2,12,5,10,4,3,8]
fs=range(1,16)
def bit(f,t):return (f&t).bit_count()%2
def mask(xs):return sum(1<<f for f in xs)
vis={t:mask(f for f in fs if bit(f,t)) for t in fs}
fail={t:[mask(f for f in fs if bit(f,t) and not bit(inv[f],l)) for l in range(16)] for t in fs}
def bounds(h,q,L):
    costs=[];caps=0
    for t in fs:
        ms=[m.bit_count() for m in fail[t] if not m&~h]
        if not ms:continue
        number=(32+4*(vis[t]&h).bit_count()-q-2*h.bit_count())//8
        if q==0 and number%2==1 and 8*number+2*h.bit_count()==32+4*(vis[t]&h).bit_count():number-=1
        costs.extend([max(ms)]*number);caps+=number
    return caps,sum(sorted(costs,reverse=True)[:L])
data=[]
for n,q,L in [(3,2,12),(4,0,16),(4,0,22),(6,0,30)]:
    hs=tuple(mask(xs) for xs in combinations(fs,n))
    stats=Counter();passing=[]
    for h in hs:
        count,ub=bounds(h,q,L)
        if count<L:stats['insufficient compatible leaves']+=1;continue
        passing.append((h,ub))
    worst=max((ub for h,ub in passing),default=0)
    stats['can supply enough leaves']=len(passing)
    out=dict(H=n,Q=q,L=L,masks=len(hs),counts=stats,largest_event_total=worst,
             above_100=sum(ub>100 for h,ub in passing),extremizers=[h for h,ub in passing if ub==worst][:10])
    print(out);data.append(out)
(W/'paired.json').write_text(json.dumps(data,indent=2)+'\n')
