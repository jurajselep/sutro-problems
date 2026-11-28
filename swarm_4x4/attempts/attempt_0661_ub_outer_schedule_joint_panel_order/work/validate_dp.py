"""Cross-check native pricing against explicit small copy-tree enumeration."""
from functools import lru_cache
import random
from time import monotonic

from joint import PRICE, TIERS, np

rng=random.Random(661)
started=monotonic()

def explicit(horizon,birth,times,slots,prices,scale):
    @lru_cache(maxsize=None)
    def enumerate_replica(start,tier,remaining):
        # Reserve the present replica up to its last local demand or copy.
        best=10**8
        possible=[t for t in slots if start<t<remaining[-1]]
        for count in range(len(possible)+1):
            from itertools import combinations, product
            for copy_times in combinations(possible,count):
                for destinations in product(range(count+1),repeat=len(remaining)):
                    children=[tuple(t for t,d in zip(remaining,destinations) if d==j+1)
                              for j in range(count)]
                    if any(not child or child[0]<=t for child,t in zip(children,copy_times)):
                        continue
                    own=[t for t,d in zip(remaining,destinations) if d==0]
                    end=max(own+list(copy_times))
                    cost=tier*scale*(len(own)+count)+sum(prices[start:end,tier-1])
                    for t,child in zip(copy_times,children):
                        cost+=min(enumerate_replica(t,ct,child)
                                  for ct in range(1,TIERS+1) if ct!=tier)
                    best=min(cost,best)
        return best
    return min(enumerate_replica(birth,tier,times) for tier in range(1,TIERS+1))

for sample in range(90):
    horizon=rng.randrange(3,9)
    birth=rng.randrange(0,2)
    times=tuple(sorted(rng.sample(range(birth+1,horizon),k=rng.randint(1,min(3,horizon-birth-1)))))
    slots=tuple(t for t in range(birth+1,times[-1]) if t not in times and rng.randrange(2))
    prices=np.array([[rng.randrange(0,25) for _ in range(TIERS)] for _ in range(horizon)],np.int32)
    demand=np.zeros(horizon,np.int32)
    demand[list(times)]=1<<np.arange(len(times))
    allowed=np.zeros(horizon,np.int32)
    allowed[list(slots)]=1
    out=np.zeros((horizon*16,6),np.int32)
    length=np.zeros(1,np.int32)
    scale=11
    found=PRICE(horizon,birth,len(times),scale,demand,allowed,prices,out,length)
    assert found==explicit(horizon,birth,times,slots,prices,scale)
    chosen=out[:length[0]]
    assert found==sum(t*k*scale+sum(prices[a:b,t-1]) for a,b,t,_,k,_ in chosen)
    assert sum(row[-1] for row in chosen)==(1<<len(times))-1
print("90 independent copy-tree prices matched", round(monotonic()-started,3), "seconds")
