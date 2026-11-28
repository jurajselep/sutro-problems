"""Exact local search centered at the two copies and their consumers."""
import argparse
from collections import Counter
from pathlib import Path
import random

from search import HERE, ea, describe, input_routes
from probe import rebuild


def alterations(p, root, radius):
    _,copies,uses=input_routes(p)
    c1,c2=copies[root]
    related={c1,c2}
    related.update(pos for pos,_ in uses[root])
    for k in range(c1,min(len(p.ops),c2+radius+2)):
        if p.ops[k].code in ('add','copy'):
            related.add(k)
    for i in sorted(related):
        for j in range(max(0,i-radius),min(len(p.ops),i+radius+1)):
            if i!=j:
                q=rebuild(p,{},move=(i,j))
                if q is not None:
                    yield ('move',i,j),q
    reads=[pos for pos,_ in uses[root]]
    for part in ((1,1,2,2),(1,2,2,2),(0,1,2,2),(1,0,2,2),(1,2,1,2),(1,2,0,2)):
        limit1=min(i for i,k in zip(reads,part) if k)
        limit2=min(i for i,k in zip(reads,part) if k==2)
        served=min(i for i,k in zip(reads,part) if k==1)
        for a in range(max(0,min(c1-radius,limit1)),limit1+1):
            for b in range(max(a+1,served+1,limit2-radius),limit2+1):
                route={root:((a,b),part)}
                yield ('part',a,b,part),rebuild(p,route)
    for r,(c,) in ((r,gaps) for r,gaps in enumerate(copies) if len(gaps)==1 and abs(gaps[0]-c2)<2*radius):
        peer_reads=[pos for pos,_ in uses[r]]
        for offset in range(-radius,radius+1):
            for part in ((1,)*4,(0,1,1,1),(1,0,1,1),(1,1,1,0)):
                g=c+offset
                if g<0 or g>min(i for i,k in zip(peer_reads,part) if k):
                    continue
                yield ('peer',r,g,part),rebuild(p,{r:((g,),part)})


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('path',type=Path)
    ap.add_argument('root',type=int)
    ap.add_argument('label')
    ap.add_argument('--limit',type=int,default=2600)
    ap.add_argument('--rounds',type=int,default=7)
    ap.add_argument('--radius',type=int,default=5)
    args=ap.parse_args()
    rng=random.Random(340)
    base,_=ea.parse_ir_to_ssa(args.path.read_text())
    best=ea.verify_and_score_ir(args.path.read_text())
    beam=[(base,())]
    seen=set()
    for depth in range(args.rounds):
        counts=Counter()
        pool=[]
        for p, history in beam:
            items=list(alterations(p,args.root,args.radius))
            rng.shuffle(items)
            for move,q in items:
                if q is None or tuple(q.ops) in seen:
                    continue
                _, copies, uses = input_routes(q)
                c1,c2=copies[args.root]
                relay=q.ops[c1].dest
                if not any(i<c2 and q.ops[i].srcs[j]==relay for i,j in uses[args.root]):
                    continue
                seen.add(tuple(q.ops))
                addr,cost,exact=ea.solve_tier_exact(q,max_tier=8,time_limit=1.2,cutoff=best+1)
                counts[cost,exact,bool(addr)] += 1
                if exact and addr:
                    ir=ea.emit_ir_from_ssa(q,addr)
                    assert ea.verify_and_score_ir(ir)==cost
                    info=describe(q,addr,args.root)
                    seq=history+(move,)
                    (HERE/f'{args.label}-{depth}-{len(pool)}.ir').write_text(ir)
                    print('witness',cost,seq,info,flush=True)
                    if cost<best:
                        (HERE/f'{args.label}.ir').write_text(ir)
                        return
                    pool.append((q,seq))
                if len(seen)>=args.limit:
                    break
            if len(seen)>=args.limit:
                break
        print('round',depth,len(seen),dict(counts),flush=True)
        if not pool or len(seen)>=args.limit:
            break
        rng.shuffle(pool)
        beam=pool[:8]


if __name__=='__main__':
    main()
