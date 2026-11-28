"""Walk the exact 665 plateau with relay-specific compound mutations."""
import argparse
from collections import Counter, deque
from pathlib import Path
import random
import time

import numpy as np

from joint import HERE, SCALE, Screen, analyze, ea, input_routes
from packet_gap import floor


def mutate(base, rng):
    _, copies, uses=input_routes(base)
    chains=[r for r in range(32) if len(copies[r])==2 and
            base.ops[copies[r][1]].srcs==(base.ops[copies[r][0]].dest,)]
    root=rng.choice([r for r in chains if r>=28] or chains)
    copies_r=copies[root]
    use=uses[root]
    nodes=[root]+[base.ops[i].dest for i in copies_r]
    part=tuple(nodes.index(base.ops[i].srcs[j]) for i,j in use)
    old_part=part
    if rng.random()<.65:
        index=rng.randrange(4)
        part=tuple(rng.choice([p for p in range(3) if p!=stage]) if k==index else stage
                   for k,stage in enumerate(part))
        if 1 not in part or 2 not in part:
            part=old_part
    rewrite=dict(zip(use,(nodes[k] for k in part)))
    moved={}
    for stage,old in enumerate(copies_r,1):
        deadline=min(i for (i,_),k in zip(use,part) if k>=stage)
        moved[old]=rng.choice([old, deadline, deadline-1,deadline-2,
                               max(0,old+rng.randint(-5,5))])
    if rng.random()<.57:
        lo,hi=use[0][0]-6,use[-1][0]+3
        if rng.random()<.46:
            peer=rng.choice([i for c in copies for i in c if lo<=i<=hi and i not in copies_r] or copies_r)
        else:
            peer=rng.choice([i for i,_ in use])
        target=max(0,min(len(base.ops)-1,peer+rng.randint(-6,6)))
        moved[peer]=target
    if rng.random()<.21:
        i,j=rng.sample([i for i,_ in use],2)
        moved[i]=j
        moved[j]=i
    landing={}
    mover_order=list(moved)
    rng.shuffle(mover_order)
    for i in mover_order:
        landing.setdefault(moved[i],[]).append(i)
    order=[]
    kept=[]
    for i in range(len(base.ops)):
        order.extend(landing.get(i,()))
        if i not in moved:
            kept.append((i,len(order)))
            order.append(i)
    known=set(range(32))
    ops=[]
    for i in order:
        op=base.ops[i]
        src=tuple(rewrite.get((i,j),v) for j,v in enumerate(op.srcs))
        if not set(src)<=known:
            return
        known.add(op.dest)
        ops.append(ea.SSAOp(op.code,op.dest,src))
    return ea.canonicalize_ssa(ea.SSAProgram(ops,base.outputs)),kept,(root,part,moved,mover_order)


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('sources',type=Path,nargs='+')
    parser.add_argument('--seconds',type=float,default=150)
    args=parser.parse_args()
    start=time.monotonic()
    rng=random.Random(529)
    counts=Counter()
    seeds=deque(maxlen=28)
    seen=set()
    def add(p):
        s=Screen(p,8)
        prices=np.asarray([np.diff(row,axis=0) for row in s.prefixes])
        seeds.append((p,prices))
    for source in args.sources:
        p,_=ea.parse_ir_to_ssa(source.read_text())
        seen.add(tuple(p.ops))
        add(p)
    best_rank=()
    while time.monotonic()-start<args.seconds:
        counts['draws']+=1
        base,prices=seeds[rng.randrange(len(seeds))]
        proposal=mutate(base,rng)
        if proposal is None:
            counts['dependencies']+=1
            continue
        trace,kept,recipe=proposal
        key=tuple(trace.ops)
        if key in seen:
            continue
        seen.add(key)
        old,new=np.asarray(kept).T
        translated=np.zeros_like(prices)
        translated[:,new]=prices[:,old]
        translated[:,-1]=prices[:,-1]
        if floor(trace,translated)>665*SCALE:
            counts['dual_excluded']+=1
            continue
        addresses,score,exact=ea.solve_tier_exact(trace,max_tier=8,cutoff=666,time_limit=.8)
        counts[str(score) if addresses and exact else 'cutoff' if score<10**9 else 'unresolved']+=1
        if not addresses or not exact:
            continue
        r,part,*_=recipe
        info=analyze(trace,addresses,(r,))
        rank=(len(set(part)), len(set(map(ea.addr_cost,info[r][2]))), -max(addresses.values()))
        ir=ea.emit_ir_from_ssa(trace,addresses)
        assert ea.verify_and_score_ir(ir)==score
        add(trace)
        if score<665 or rank>best_rank:
            best_rank=rank
            (HERE/'frontier.ir').write_text(ir)
            (HERE/'frontier.base.ir').write_text(ea.emit_ir_from_ssa(base,ea.solve_tier_exact(base,max_tier=8,time_limit=5)[0]))
            (HERE/'frontier.recipe').write_text(repr((recipe,score,info))+'\n')
            print('witness',recipe,score,info,len(seen),flush=True)
        if score<665:
            break
    print('summary',len(seen),dict(counts),round(time.monotonic()-start,1),flush=True)

if __name__=='__main__':
    main()
