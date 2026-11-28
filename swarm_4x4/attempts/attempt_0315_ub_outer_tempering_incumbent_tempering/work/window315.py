import argparse
import math
from seam315 import profile
from probe315 import *

def windows(prog,hot,protected,addresses,rng):
    pos={o.dest:i for i,o in enumerate(prog.ops)}
    uses={}
    for i,o in enumerate(prog.ops):
        for s in o.srcs:
            uses[s]=i
    cuts=[0.0]*len(prog.ops)
    for v in sorted(hot):
        if v in prog.outputs or v not in uses:
            continue
        start,last=pos[v],uses[v]
        tier=addr_cost(addresses[v])
        for i in range(start,min(last+1,len(cuts))):
            cuts[i]+=(tier-1)/(1+.15*(last-start))
    for rep in range(80):
        center=rng.choices(range(len(cuts)),weights=[.12+x*x for x in cuts],k=1)[0]
        radius=rng.choice((3,4,5,7,10))
        lo=max(0,center-radius)
        hi=min(len(cuts),center+radius+1)
        chunk=prog.ops[lo:hi]
        window={o.dest for o in chunk}
        deps={o.dest:set(o.srcs)&window for o in chunk}
        before=None
        for o in chunk:
            if o.dest in protected:
                if before is not None:
                    deps[o.dest].add(before)
                before=o.dest
        scale=rng.choice((1,2,4,7))
        priority={o.dest:i+rng.uniform(-scale,scale) for i,o in enumerate(chunk)}
        remaining=dict((o.dest,o) for o in chunk)
        order=[]
        while remaining:
            ready=[v for v in remaining if not (deps[v]&remaining.keys())]
            v=min(ready,key=priority.__getitem__)
            order.append(remaining.pop(v))
        if list(chunk)!=order:
            yield canonicalize_ssa(SSAProgram(list(prog.ops[:lo])+order+list(prog.ops[hi:]),prog.outputs))

def main(args):
    ir=Path(args.source).read_text()
    best=verify_and_score_ir(ir)
    rng=random.Random(args.seed)
    Path(args.output).write_text(ir)
    beam=[(best,ir)]
    start=time.monotonic()
    seen=set()
    while time.monotonic()-start<args.seconds:
        curr,src=rng.choice(beam)
        prog,addresses=parse_ir_to_ssa(src)
        _,hot,protected=profile(prog,tiles[args.tile])
        for trial in windows(prog,hot,protected,addresses,rng):
            if time.monotonic()-start>=args.seconds:
                break
            key=tuple(trial.ops)
            if key in seen:
                continue
            seen.add(key)
            candidate,cost,exact=measure(trial,cutoff=min(curr+2,best+3),limit=.25)
            if not candidate:
                continue
            if cost<best:
                best=cost
                Path(args.output).write_text(candidate)
                print('best',best,len(seen),exact,flush=True)
            beam=[e for e in beam if e[0]<=best+2]
            beam.append((cost,candidate))
            if len(beam)>18:
                worst=max(s for s,_ in beam)
                del beam[rng.choice([i for i,(s,_) in enumerate(beam) if s==worst])]
            if cost<curr or rng.random()<.22:
                break
    print('done',best,len(seen),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('tile',type=int)
    p.add_argument('source')
    p.add_argument('output')
    p.add_argument('--seconds',type=int,default=60)
    p.add_argument('--seed',type=int,default=315)
    main(p.parse_args())
