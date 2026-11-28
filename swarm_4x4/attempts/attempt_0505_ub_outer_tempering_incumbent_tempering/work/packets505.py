"""Jointly move tile operations and bind their reads to incumbent staging replicas."""
import argparse
import collections
import math
from tile505 import *

def tile_region(prog, tile):
    rows,inner,cols,_=tile
    at={4*i+k for i,k in it.product(rows,inner)}
    bt={16+4*k+j for k,j in it.product(inner,cols)}
    support={i:{i} for i in range(32)}
    is_tile=set()
    forms=set()
    for o in prog.ops:
        if o.code!='mul' and all(s in support for s in o.srcs):
            support[o.dest]=set.union(*(support[s] for s in o.srcs))
            if len(support[o.dest])>1:
                forms.add(o.dest)
        elif o.code=='mul':
            l,r=(support[s] for s in o.srcs)
            if (l<=at and r<=bt) or (l<=bt and r<=at):
                is_tile.add(o.dest)
        elif any(s in is_tile for s in o.srcs):
            is_tile.add(o.dest)
    return is_tile|forms

def move(prog, tile_ids, rng, nsteps):
    order=list(prog.ops)
    aliases={i:i for i in range(32)}
    for o in order:
        if o.code=='copy' and o.srcs[0] in aliases:
            aliases[o.dest]=aliases[o.srcs[0]]
    pools=collections.defaultdict(list)
    for v,key in aliases.items():
        pools[key].append(v)
    for _ in range(nsteps):
        where={o.dest:i for i,o in enumerate(order)}
        users=collections.defaultdict(list)
        for i,o in enumerate(order):
            for s in o.srcs:
                users[s].append(i)
        tile_steps=[i for i,o in enumerate(order) if o.dest in tile_ids]
        if rng.random()<.75:
            i=rng.choice(tile_steps)
        else:
            # The exterior target shares a staging packet or is immediately
            # adjacent to a tile operation.
            anchor=rng.choice(tile_steps)
            i=rng.randrange(max(0,anchor-8),min(len(order),anchor+9))
        o=order[i]
        srcs=list(o.srcs)
        if rng.random()<.65 and o.code!='copy':
            srcs=[rng.choice(pools[aliases[s]]) if s in aliases and rng.random()<.75 else s for s in srcs]
        low=max((where.get(s,-1)+1 for s in srcs),default=0)
        high=min(users[o.dest],default=len(order))
        if low>high:
            continue
        choices=[low,high,min(high,max(low,i))]
        # A reader can cross a staging birth or demise in the same move.
        for s in srcs:
            choices.extend(j+d for j in users[s] if j!=i for d in (0,1) if low<=j+d<=high)
        for u in users[o.dest]:
            for s in order[u].srcs:
                if s!=o.dest and s in where:
                    j=where[s]+1
                    if low<=j<=high:
                        choices.append(j)
        j=rng.choice(choices) if rng.random()<.8 else rng.randint(low,high)
        order.pop(i)
        order.insert(j-(i<j),SSAOp(o.code,o.dest,tuple(srcs)))
    return SSAProgram(order,prog.outputs)

def main():
    p=argparse.ArgumentParser()
    p.add_argument('start')
    p.add_argument('out')
    p.add_argument('--tile',type=int,default=0)
    p.add_argument('--seconds',type=float,default=120)
    p.add_argument('--trials',type=int)
    p.add_argument('--seed',type=int,default=505)
    args=p.parse_args()
    start=time.monotonic()
    rng=random.Random(args.seed)
    raw=Path(args.start).read_text()
    prog,_=parse_ir_to_ssa(raw)
    tile_ids=tile_region(prog,tiles[args.tile])
    assert tile_ids
    cur=elite=prog
    cost=best=verify_and_score_ir(raw)
    seen=set()
    trials=exact_count=0
    while (trials<args.trials if args.trials is not None else time.monotonic()-start<args.seconds):
        if trials%170==0:
            cur,cost=elite,best
        heat=1.35*(1-(trials%170)/170)+.12
        steps=rng.choices((1,2,3,5),(52,30,13,5))[0]
        test=move(cur,tile_ids,rng,steps)
        material=canonicalize_ssa(test)
        key=tuple(material.ops)
        trials+=1
        if key in seen:
            continue
        seen.add(key)
        ass,val,exact=solve_tier_exact(material,cutoff=cost+6,time_limit=.06)
        if ass is None or not exact:
            continue
        exact_count+=1
        if val < best:
            ir=emit_ir_from_ssa(material,ass)
            assert verify_and_score_ir(ir)==val
            best,elite=val,test
            Path(args.out).write_text(ir)
            print(trials,len(seen),exact_count,val,breakdown(ir),flush=True)
        if val<cost or rng.random()<math.exp((cost-val)/heat):
            cur,cost=test,val
    print('done',trials,len(seen),exact_count,best,flush=True)
if __name__=='__main__':
    main()
