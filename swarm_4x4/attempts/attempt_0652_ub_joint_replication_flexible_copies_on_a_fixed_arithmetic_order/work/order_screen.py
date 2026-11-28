"""Score neighboring arithmetic orders with an exact integral lower bound for arbitrary copies."""
from check_unrestricted import *
from functools import lru_cache
from collections import Counter
import random
rng=random.Random(652)
rent=np.load(w/'grid-dual.npz')['rent']
penalty=int((rent*np.arange(1,14,2)).sum())
times=sorted(z.events);defs={dst:args for t,(op,dst,args) in z.events.items()}
base=tuple(z.events[t][1] for t in times);start=time.perf_counter()
blank=np.zeros(T,np.int32)
@lru_cache(None)
def best(b,reads):
    obs=np.bincount(reads,minlength=T).astype(np.int32)
    return f(T,b,reads[-1],obs,can,rent,SCALE,blank)
def bound(order):
    reads=[[] for _ in range(M)];birth=[0]*M
    for t,v in zip(times,order):
        birth[v]=t
        for s in defs[v]:reads[s].append(t)
    for v in z.exits:reads[v].append(T-1)
    total=sum(best(b,tuple(rr)) for b,rr in zip(birth,reads))
    return (total-penalty+SCALE-1)//SCALE
assert bound(base)==initial_score
seen=set();hist=Counter();short={};current=base
for i in range(200000):
    if time.perf_counter()-start>30:break
    if i%64==0:current=base
    a=rng.randrange(len(base)-1);b=min(len(base)-1,a+1+rng.randrange(1 if i%3 else 5))
    x,y=current[a],current[b]
    if any(x in defs[current[t]] for t in range(a+1,b+1)) or any(current[t] in defs[y] for t in range(a,b)):continue
    trial=list(current);trial[a],trial[b]=y,x;trial=tuple(trial)
    current=trial
    if trial in seen:continue
    seen.add(trial);cost=bound(trial);hist[cost]+=1
    if len(short)<32 or cost<max(short.values()):
        short[trial]=cost
        if len(short)>32:del short[max(short,key=short.get)]
elapsed=time.perf_counter()-start
res=dict(unique=len(seen),seconds=elapsed,screens_per_second=len(seen)/elapsed,histogram=sorted(hist.items()),cached_shapes=best.cache_info().currsize,min=min(hist),under=sum(n for c,n in hist.items() if c<664))
(w/'order-screen.json').write_text(json.dumps(res)+'\n')
(w/'order-shortlist.json').write_text(json.dumps(sorted([(c,order) for order,c in short.items()]))+'\n')
print(res)
