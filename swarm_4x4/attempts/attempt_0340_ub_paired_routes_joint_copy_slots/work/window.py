"""Price complete dependency-respecting permutations around a relay handoff."""
import argparse
from collections import Counter
from pathlib import Path
import random

import numpy as np

from search import HERE, describe, ea, input_routes
from paired_price import Screen,SCALE


def samples(needs, start, end, rng):
    left=list(range(start,end))
    order=[]
    bits=0
    while left:
        ready=[i for i in left if not needs[i]&~bits]
        op=rng.choice(ready)
        left.remove(op)
        order.append(op)
        bits|=1<<op
    return order


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('path',type=Path)
    ap.add_argument('root',type=int)
    ap.add_argument('label')
    ap.add_argument('--samples',type=int,default=26000)
    ap.add_argument('--limit',type=int,default=3200)
    ap.add_argument('--cap',type=int,default=664)
    args=ap.parse_args()
    p,_=ea.parse_ir_to_ssa(args.path.read_text())
    _,copies,uses=input_routes(p)
    c1,c2=copies[args.root]
    relay=p.ops[c1].dest
    relay_reads=[i for i,j in uses[args.root] if p.ops[i].srcs[j]==relay]
    final_reads=[i for i,j in uses[args.root] if p.ops[i].srcs[j]==p.ops[c2].dest]
    verify=[c1,c2,*relay_reads,*final_reads]
    n=len(p.ops)
    producer={op.dest:i for i,op in enumerate(p.ops)}
    deps=[[producer[v] for v in op.srcs if v in producer] for op in p.ops]
    screen=Screen(p,8)
    pref=np.array(screen.prefixes)
    read_costs=SCALE*screen.r[:,None]*screen.tier
    capacities=2*screen.tier-1
    offsets=(np.diff(pref,axis=1)*capacities).sum(axis=(1,2))
    birth=screen.b
    use_src,use_idx=zip(*[(v,i) for i,op in enumerate(p.ops) for v in op.srcs])
    use_src=np.array(use_src)
    use_idx=np.array(use_idx)
    out=np.array(p.outputs)
    base_order=np.arange(n)
    rng=random.Random(340)
    seen=set()
    survivors=[]
    counts=Counter()
    windows=[]
    for focus in (c1,c2,final_reads[0],final_reads[-1]):
        for length in (8,10,12,15,18):
            for off in range(2,length-1,2):
                start=max(0,focus-off)
                end=min(n,start+length)
                needs={i:sum(1<<j for j in set(deps[i]) if j>=start) for i in range(start,end)}
                windows.append((start,end,needs))
    for i in range(args.samples):
        s,e,needs=rng.choice(windows)
        perm=samples(needs,s,e,rng)
        order=base_order.copy()
        order[s:e]=perm
        if i%4==0:
            more=[w for w in windows if w[1]<=s or w[0]>=e]
            if more:
                a,b,m=rng.choice(more)
                order[a:b]=samples(m,a,b,rng)
        key=order.tobytes()
        if key in seen:
            continue
        seen.add(key)
        inverse=order.argsort()
        if min(inverse[relay_reads])>=inverse[c2]:
            continue
        if any(inverse[verify[k]]==inverse[verify[k+1]] for k in range(len(verify)-1)):
            raise AssertionError('repeated operation')
        born=np.r_[np.zeros(32,dtype=int),inverse[birth[32:]-1]+1]
        end=born.copy()
        np.maximum.at(end,use_src,inverse[use_idx]+1)
        end[out]=n+1
        fees=pref[:,end,:]-pref[:,born,:]+read_costs
        bounds=fees.min(axis=2).sum(axis=1)-offsets
        floor=int(bounds.max())
        counts['legal']+=1
        if floor<=args.cap*SCALE:
            distance=int(np.count_nonzero(order!=base_order))
            survivors.append((floor,distance,order))
    print('generation',dict(counts),'survivors',len(survivors),'minimum sampled bound',
          min((b/SCALE for b,_,_ in survivors),default=None),flush=True)
    rng.shuffle(survivors)
    survivors.sort(key=lambda row:(row[1]//4,row[0]))
    for floor,distance,order in survivors[:args.limit]:
        q=ea.canonicalize_ssa(ea.SSAProgram([p.ops[i] for i in order],p.outputs))
        addr,score,exact=ea.solve_tier_exact(q,max_tier=8,cutoff=args.cap+1,time_limit=1)
        assert score*SCALE>=floor
        if addr and exact:
            ir=ea.emit_ir_from_ssa(q,addr)
            assert ea.verify_and_score_ir(ir)==score
            print('witness',score,describe(q,addr,args.root),'distance',distance,flush=True)
            (HERE/f'{args.label}.ir').write_text(ir)
            return
        counts[score,exact,bool(addr)]+=1
    print('summary',min(len(survivors),args.limit),dict(counts),flush=True)


if __name__=='__main__':
    main()
