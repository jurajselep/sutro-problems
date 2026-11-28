"""Try moving a live partial out of an occupied relay tier by a single copy."""
import argparse
from collections import Counter
from pathlib import Path
import random
import sys

import numpy as np

from joint_shared_read import ea, input_routes, WORK, Screen, SCALE
sys.path.append(str(next(WORK.parents[1].glob('attempt_0340*/work'))))
from ordered_tiers import allocate


def locations(p):
    reads = [[] for _ in range(32+len(p.ops))]
    for i,op in enumerate(p.ops):
        for j,v in enumerate(op.srcs):
            reads[v].append((i,j))
    for j,v in enumerate(p.outputs):
        reads[v].append((len(p.ops),j))
    return reads


def split(p,v,gap,late):
    new = 32+len(p.ops)
    replace=set(late)
    ops=[]
    for i,op in enumerate(p.ops):
        if i==gap:
            ops.append(ea.SSAOp("copy",new,(v,)))
        src=tuple(new if (i,j) in replace else s for j,s in enumerate(op.srcs))
        ops.append(ea.SSAOp(op.code,op.dest,src))
    out=tuple(new if (len(p.ops),j) in replace else s for j,s in enumerate(p.outputs))
    return ea.canonicalize_ssa(ea.SSAProgram(ops,out))


def price(screen,v,g,read,late,base):
    keep=[i+1 for i,j in read if (i,j) not in late]
    b,e=screen.b[v],screen.e[v]
    tiers=screen.tier
    delta=[]
    for prefix,x in zip(screen.prefixes,base):
        before=prefix[max([g,*keep])]-prefix[b]+SCALE*(len(keep)+1)*tiers
        after=prefix[e]-prefix[g]+SCALE*len(late)*tiers
        delta.append(int(before.min()+after.min()-x[v]))
    return max(a+b for a,b in zip(screen.offsets,delta))


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('label')
    ap.add_argument('paths',type=Path,nargs='+')
    ap.add_argument('--root',type=int,default=30)
    ap.add_argument('--limit',type=int,default=700)
    ap.add_argument('--cap',type=int,default=665)
    ap.add_argument('--wide',action='store_true')
    args=ap.parse_args()
    rng=random.Random(406)
    best,rank=args.cap,()
    for path in args.paths:
        p,homes=ea.parse_ir_to_ssa(path.read_text())
        screen=Screen(p,8)
        read=locations(p)
        _,copies,_=input_routes(p)
        a,b=copies[args.root]
        base=[(pr[screen.e]-pr[screen.b]+SCALE*screen.r[:,None]*screen.tier).min(axis=1)
              for pr in screen.prefixes]
        menu=[]
        stats=Counter()
        for v in range(32,32+len(p.ops)):
            if p.ops[v-32].code!='add':
                continue
            if not any(screen.b[v]<g<screen.e[v] for g in (a,b)) and not args.wide:
                continue
            for g in range(screen.b[v],min(int(screen.e[v]),len(p.ops))):
                late=tuple((i,j) for i,j in read[v] if i>=g)
                if not late:
                    continue
                stats['priced']+=1
                bound=price(screen,v,g,read[v],late,base)
                if bound <= best*SCALE:
                    menu.append((bound,v,g,late))
        rng.shuffle(menu)
        menu.sort(key=lambda x:(x[0],-int(ea.addr_cost(homes[x[1]])==4),
                                min(abs(x[2]-a),abs(x[2]-b))))
        stats['survived']=len(menu)
        for bound,v,g,late in menu[:args.limit]:
            if bound>best*SCALE:
                break
            q=split(p,v,g,late)
            addr,cost,exact=allocate(q,args.root,best,.8)
            stats['allocated']+=1
            if addr is None:
                stats['cutoff' if cost<10**9 else 'unresolved']+=1
                continue
            assert cost*SCALE>=bound
            stats[cost,exact]+=1
            quality=(ea.addr_cost(homes[v])==4,int(q.ops[g].srcs[0] in addr),-abs(g-b))
            if exact and (cost<best or (cost==best and quality>rank)):
                ir=ea.emit_ir_from_ssa(q,addr)
                assert ea.verify_and_score_ir(ir)==cost
                (WORK/f'{args.label}.ir').write_text(ir)
                (WORK/f'{args.label}.recipe').write_text(repr((str(path),args.root,v,g,late,cost))+'\n')
                print('witness',cost,path,v,g,late,homes[v],addr[q.ops[g].srcs[0]],addr[q.ops[g].dest],flush=True)
                best,rank=cost,quality
        print('summary',path,dict(stats),flush=True)

if __name__=='__main__':
    main()
