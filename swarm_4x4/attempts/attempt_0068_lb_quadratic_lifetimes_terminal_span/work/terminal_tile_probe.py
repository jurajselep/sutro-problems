"""Subset test for reducing the terminal 2x2 tile with one parked C00."""
from itertools import product
from functools import lru_cache
from carry_schedule import USES

def probe(rank):
    # For rank six, park the first k-half and one of the classical terms.
    # For rank two, park a classical term and build the complementary partial in cheap storage.
    usage=USES+tuple(((out,1),) for out,num in enumerate((1,2,2,2)) for _ in range(num))
    masks=[sum(1<<i for i,u in enumerate(usage) if any(o==out for o,_ in u))
           for out in range(4)]
    full=(1<<len(usage))-1
    permanent={1,2,3} if rank==6 else {1,2}
    @lru_cache(None)
    def path(done):
        if done==full:
            return ()
        occupied={o for o,m in enumerate(masks) if done&m and
                  (done&m!=m or o in permanent)}
        if len(occupied)==4:
            return None
        for i,u in enumerate(usage):
            if done>>i&1:
                continue
            nxt=done|1<<i
            surviving={o for o in occupied if nxt&masks[o]!=masks[o] or o in permanent}
            new={o for o,_ in u if not done&masks[o]}
            if len(surviving|new)>4:
                continue
            tail=path(nxt)
            if tail is not None:
                return (i,*tail)
        return None
    return path(0), path.cache_info()

for rank in (2,6):
    print(rank,probe(rank))
