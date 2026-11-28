"""Enumerate legal read-boundary placements and compatible replica choices."""
from packets505 import *

def moves(prog,hot,rng):
    order=prog.ops
    pos={o.dest:i for i,o in enumerate(order)}
    readers=collections.defaultdict(list)
    origin={i:i for i in range(32)}
    aliases=collections.defaultdict(list)
    for i in origin:
        aliases[i].append(i)
    for i,o in enumerate(order):
        for s in o.srcs:
            readers[s].append(i)
        if o.code=='copy' and o.srcs[0] in origin:
            source=origin[o.srcs[0]]
            origin[o.dest]=source
            aliases[source].append(o.dest)
    close=set(hot)
    for i,o in enumerate(order):
        if o.dest in hot:
            close.update(op.dest for op in order[max(0,i-2):i+3])
            close.update(v for v in o.srcs if v>=32)
    p=[]
    for i,o in enumerate(order):
        if o.dest not in close:
            continue
        latest=min(readers[o.dest],default=len(order))
        options=[aliases[origin[s]] if s in origin and o.code!='copy' else [s] for s in o.srcs]
        for srcs in it.product(*options):
            earliest=max((pos.get(s,-1)+1 for s in srcs),default=0)
            if earliest>latest:
                continue
            cuts={earliest,latest,min(latest,max(earliest,i))}
            every=latest-earliest<=20 or o.dest in hot
            if every:
                cuts.update(range(earliest,latest+1))
            else:
                for s in srcs:
                    cuts.update(j+d for j in readers[s] for d in (0,1) if earliest<=j+d<=latest)
            for j in sorted(cuts):
                if srcs==o.srcs and j in (i,i+1):
                    continue
                p.append((i,j,srcs,o.dest in hot))
    rng.shuffle(p)
    p.sort(key=lambda x:not x[3])
    for i,j,srcs,_ in p:
        out=list(order)
        o=out.pop(i)
        out.insert(j-(i<j),SSAOp(o.code,o.dest,srcs))
        yield canonicalize_ssa(SSAProgram(out,prog.outputs)),(o.dest,i,j,srcs)

def main(args):
    rng=random.Random(args.seed)
    raw=Path(args.start).read_text()
    prog,_=parse_ir_to_ssa(raw)
    best=verify_and_score_ir(raw)
    Path(args.out).write_text(raw)
    then=time.monotonic()
    seen=set()
    round_no=0
    while time.monotonic()-then<args.seconds:
        round_no+=1
        prior=best
        hot=tile_region(prog,tiles[args.tile])
        for p,how in moves(prog,hot,rng):
            if time.monotonic()-then>=args.seconds:
                break
            key=tuple(p.ops)
            if key in seen:
                continue
            seen.add(key)
            ass,cost,exact=solve_tier_exact(p,cutoff=best,time_limit=.10)
            if not exact or ass is None:
                continue
            raw=emit_ir_from_ssa(p,ass)
            assert verify_and_score_ir(raw)==cost
            best,prog=cost,p
            Path(args.out).write_text(raw)
            print('best',best,'round',round_no,'trials',len(seen),how,breakdown(raw),flush=True)
        if prior==best:
            break
    print('done',round_no,len(seen),best,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('start')
    p.add_argument('out')
    p.add_argument('--tile',type=int,default=0)
    p.add_argument('--seconds',type=float,default=90)
    p.add_argument('--seed',type=int,default=505)
    main(p.parse_args())
