"""Retiming a previously adjacent chain while changing its reader partition."""
from collections import Counter
from itertools import product
from pathlib import Path
import random
import sys

from search import HERE, describe, ea, input_routes
from probe import rebuild


best = 667
rank = ()
rng = random.Random(340)
for path in map(Path,sys.argv[1:]):
    p,_=ea.parse_ir_to_ssa(path.read_text())
    _,copies,uses=input_routes(p)
    trials=[]
    counts=Counter()
    for r in range(32):
        if len(copies[r])!=2:
            continue
        c1,c2=copies[r]
        if p.ops[c2].srcs!=(p.ops[c1].dest,):
            continue
        reads=[i for i,_ in uses[r]]
        current=tuple((r,p.ops[c1].dest,p.ops[c2].dest).index(p.ops[i].srcs[j]) for i,j in uses[r])
        for part in product(range(3),repeat=4):
            if part==current or part.count(2)<2 or 1 not in part:
                continue
            last1=min(i for i,k in zip(reads,part) if k)
            last2=min(i for i,k in zip(reads,part) if k==2)
            relay=min(i for i,k in zip(reads,part) if k==1)
            for a,b in product({c1,*range(max(0,last1-5),last1+1)},range(max(relay+1,last2-10),last2+1)):
                if a<=last1 and a<b and any(op.code!='copy' for op in p.ops[a:b]):
                    trials.append((r,a,b,part,current))
    seen=set()
    rng.shuffle(trials)
    for r,a,b,part,current in trials:
        q=rebuild(p,{r:((a,b),part)})
        if tuple(q.ops) in seen:
            continue
        seen.add(tuple(q.ops))
        addr,cost,exact=ea.solve_tier_exact(q,max_tier=8,cutoff=best+1,time_limit=1)
        counts[cost,exact,bool(addr)]+=1
        if addr and exact:
            info=describe(q,addr,r)
            ranking=len(set(info[1])),len(set(part)),info[3][1]-info[3][0]
            if cost<best or (cost==best and ranking>rank):
                best,rank=cost,ranking
                ir=ea.emit_ir_from_ssa(q,addr)
                assert ea.verify_and_score_ir(ir)==cost
                (HERE/'retime.ir').write_text(ir)
                print('witness',path,r,a,b,part,current,info,cost,flush=True)
            if best<=664:
                sys.exit()
    print('summary',path,len(seen),sorted(counts.items()),flush=True)
