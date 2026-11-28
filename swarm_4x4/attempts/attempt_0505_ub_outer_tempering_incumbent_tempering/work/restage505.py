"""Restage a contiguous reader group, optionally coupling both operands."""
from packets505 import *

def all_routes(prog, hot, rng):
    pos={o.dest:i for i,o in enumerate(prog.ops)}
    opmap={o.dest:o for o in prog.ops}
    replicas=collections.defaultdict(list)
    readers=collections.defaultdict(list)
    origin={i:i for i in range(32)}
    for i in origin:
        replicas[i].append(i)
    for o in prog.ops:
        src=o.srcs[0]
        if o.code=='copy' and src in origin:
            origin[o.dest]=origin[src]
            replicas[origin[src]].append(o.dest)
        else:
            for v in o.srcs:
                if v in origin:
                    readers[origin[v]].append((o.dest,v))
    pairs=[]
    for i,queue in readers.items():
        for lo in range(len(queue)):
            for hi in range(lo+1,len(queue)+1):
                group=queue[lo:hi]
                selected=[o for o,v in group]
                seen={v for o,v in group}
                near=any(v in hot for v in selected)
                if not near and len(seen)<2:
                    continue
                available=[r for r in replicas[i] if pos.get(r,-1)<pos[selected[0]]]
                for r in available:
                    if seen!={r}:
                        pairs.append((i,tuple(selected),r,None,rng.random()))
                    if not near or len(selected)<2:
                        continue
                    for slot in {pos[selected[0]], max(pos.get(r,-1)+1,pos[selected[0]]-3)}:
                        pairs.append((i,tuple(selected),r,slot,rng.random()))
    return pairs,origin

def apply(prog, changes, origin):
    transformed={}
    insertions=collections.defaultdict(list)
    for k,(root,readers,r,slot,_) in enumerate(changes):
        if slot is not None:
            stage=2000+k
            insertions[slot].append(SSAOp('copy',stage,(r,)))
        else:
            stage=r
        for o in readers:
            transformed[o,root]=stage
    out=[]
    for i,o in enumerate(prog.ops):
        out.extend(insertions[i])
        out.append(SSAOp(o.code,o.dest,tuple(transformed.get((o.dest,origin.get(s)),s) for s in o.srcs)))
    return canonicalize_ssa(SSAProgram(out,prog.outputs))

def optimize(args):
    rng=random.Random(args.seed)
    raw=Path(args.start).read_text()
    prog,_=parse_ir_to_ssa(raw)
    best=verify_and_score_ir(raw)
    Path(args.out).write_text(raw)
    start=time.monotonic()
    seen=set()
    trials=solved=0
    while time.monotonic()-start<args.seconds:
        hot=tile_region(prog,tiles[args.tile])
        choices,origin=all_routes(prog,hot,rng)
        singles=[(a,) for a in sorted(choices,key=lambda x:x[-1])]
        coupled=[]
        for a in choices:
            for b in rng.sample(choices,min(len(choices),30)):
                if a[0]!=b[0] and (set(a[1])&set(b[1]) or rng.random()<.08):
                    coupled.append((a,b))
        rng.shuffle(coupled)
        options=singles[:90]+coupled[:500]+singles[90:]+coupled[500:]
        improved=False
        for changes in options:
            if time.monotonic()-start>=args.seconds:
                break
            p=apply(prog,changes,origin)
            key=tuple(p.ops)
            trials+=1
            if key in seen:
                continue
            seen.add(key)
            ass,cost,exact=solve_tier_exact(p,cutoff=best,time_limit=.10)
            if not exact or ass is None:
                continue
            solved+=1
            if cost<best:
                text=emit_ir_from_ssa(p,ass)
                assert verify_and_score_ir(text)==cost
                best,prog=cost,p
                Path(args.out).write_text(text)
                print('best',best,trials,len(seen),changes,breakdown(text),flush=True)
                improved=True
                break
        if not improved:
            break
    print('done',trials,len(seen),solved,best,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('start')
    p.add_argument('out')
    p.add_argument('--tile',type=int,default=0)
    p.add_argument('--seconds',type=float,default=80)
    p.add_argument('--seed',type=int,default=505)
    optimize(p.parse_args())
