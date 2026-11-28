"""Put the second copy before the first relay product, with an intervening reduction."""
from collections import Counter
from itertools import product
from pathlib import Path
import random
import sys

from relay_probe import ea,input_routes,rebuild,WORK

rng=random.Random(406)
for path in map(Path,sys.argv[1:]):
    p,_=ea.parse_ir_to_ssa(path.read_text())
    _,copies,uses=input_routes(p)
    stats=Counter()
    seen=set()
    for root in (29,30,31):
        first=uses[root][0][0]
        placements=[]
        for start,end in product(range(max(0,first-9),first),range(max(0,first-5),first+1)):
            if start>=end or not any(op.code=='add' for op in p.ops[start:end]):
                continue
            for part in ((1,2,2,2),(1,1,2,2),(2,1,2,2),(1,2,2,0)):
                placements.append((start,end,part))
        rng.shuffle(placements)
        for a,b,part in placements:
            q=rebuild(p,{root:((a,b),part)})
            if q is None or tuple(q.ops) in seen:
                continue
            seen.add(tuple(q.ops))
            addr,cost,exact=ea.solve_tier_exact(q,max_tier=8,cutoff=666,time_limit=1)
            if addr is None:
                stats['cutoff' if cost<10**9 else 'unresolved']+=1
                continue
            stats[cost,exact]+=1
            ir=ea.emit_ir_from_ssa(q,addr)
            assert ea.verify_and_score_ir(ir)==cost
            print('witness',cost,path,root,a,b,part,flush=True)
            (WORK/f'before_read_{cost}.ir').write_text(ir)
    print('summary',path,len(seen),dict(stats),flush=True)
