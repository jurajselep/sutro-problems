"""Move producer/consumer packets across a seam and reroute whole replica packets."""
from packets505 import *

def proposal(prog, tile_ids, rng):
    order=list(prog.ops)
    pos={o.dest:i for i,o in enumerate(order)}
    byid={o.dest:o for o in order}
    users=collections.defaultdict(set)
    orig={i:i for i in range(32)}
    groups=collections.defaultdict(list)
    for o in order:
        for s in o.srcs:
            users[s].add(o.dest)
        if o.code=='copy' and o.srcs[0] in orig:
            orig[o.dest]=orig[o.srcs[0]]
    for v,i in orig.items():
        groups[i].append(v)
    root=rng.choice(sorted(tile_ids))
    if rng.random()<.25:
        root=order[max(0,min(len(order)-1,pos[root]+rng.randint(-5,5)))].dest
    group={root}
    if rng.random()<.78:
        frontier=sorted(({s for s in byid[root].srcs if s>=32}|users[root])-group)
        if frontier:
            group.add(rng.choice(frontier))
        if rng.random()<.30:
            near=sorted(({s for v in group for s in byid[v].srcs if s>=32}|set.union(*(users[v] for v in group)))-group)
            if near:
                group.add(rng.choice(near))
    packet=[o for o in order if o.dest in group]
    exterior=[o for o in order if o.dest not in group]
    loc={o.dest:i for i,o in enumerate(exterior)}
    low=max((loc[s]+1 for o in packet for s in o.srcs if s in loc),default=0)
    high=min((loc[v] for o in packet for v in users[o.dest] if v in loc),default=len(exterior))
    if low>high:
        return prog
    k=rng.choice((low,high,rng.randint(low,high),rng.randint(low,high)))
    order=exterior[:k]+packet+exterior[k:]
    pos={o.dest:i for i,o in enumerate(order)}
    if rng.random()<.8:
        eligible=sorted({orig[s] for o in packet for s in o.srcs if s in orig and len(groups[orig[s]])>1})
        if not eligible and rng.random()<.30:
            eligible=[i for i,vs in groups.items() if len(vs)>1]
        rng.shuffle(eligible)
        for i in eligible[:rng.choice((1,1,1,2))]:
            readers=[j for j,o in enumerate(order) if o.code!='copy' and any(orig.get(s)==i for s in o.srcs)]
            if not readers:
                continue
            center=min(range(len(readers)),key=lambda idx:abs(readers[idx]-k))
            left=rng.randrange(center+1) if rng.random()<.5 else center
            right=rng.randrange(center,len(readers)) if rng.random()<.5 else center
            choices=[v for v in groups[i] if pos.get(v,-1)<readers[left]]
            if not choices:
                continue
            v=rng.choice(choices)
            for j in readers[left:right+1]:
                o=order[j]
                order[j]=SSAOp(o.code,o.dest,tuple(v if orig.get(s)==i else s for s in o.srcs))
    return SSAProgram(order,prog.outputs)

def solve(args):
    rng=random.Random(args.seed)
    raw=Path(args.start).read_text()
    prog,_=parse_ir_to_ssa(raw)
    ids=tile_region(prog,tiles[args.tile])
    cur=elite=prog
    cost=best=verify_and_score_ir(raw)
    requests=unique=checked=0
    seen=set()
    now=time.monotonic()
    while time.monotonic()-now<args.seconds:
        if requests%550==0:
            cur,cost=elite,best
        heat=1.7*(1-(requests%550)/550)+.14
        test=proposal(cur,ids,rng)
        if rng.random()<.24:
            test=move(test,ids,rng,1)
        material=canonicalize_ssa(test)
        key=tuple(material.ops)
        requests+=1
        if key in seen:
            continue
        seen.add(key)
        unique+=1
        ass,val,exact=solve_tier_exact(material,cutoff=cost+8,time_limit=.045)
        if not exact or ass is None:
            continue
        checked+=1
        if val<best:
            ir=emit_ir_from_ssa(material,ass)
            assert verify_and_score_ir(ir)==val
            best,elite=val,test
            Path(args.out).write_text(ir)
            print(requests,unique,checked,val,breakdown(ir),flush=True)
        if val<cost or rng.random()<math.exp((cost-val)/heat):
            cur,cost=test,val
    print('done',requests,unique,checked,best,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('start')
    p.add_argument('out')
    p.add_argument('--tile',type=int,default=0)
    p.add_argument('--seconds',type=float,default=120)
    p.add_argument('--seed',type=int,default=505)
    solve(p.parse_args())
