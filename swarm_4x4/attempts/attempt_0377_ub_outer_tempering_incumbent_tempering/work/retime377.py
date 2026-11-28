"""Search fused decoder placement and replica routes at fixed exterior order."""
import argparse
from fused377 import *

def build(tile, flips, kind, choices, offsets, routes):
    old,new,preferred = fuse(tile,flips,kind,choices)
    bydest = {o.dest:o for o in new}
    extpos = {o.dest:o.dest for o in old}
    limits = {}
    def lower(v):
        if v not in bydest:
            return extpos.get(v,-1)+.001
        if v not in limits:
            limits[v] = max(map(lower,bydest[v].srcs))+.001
        return limits[v]
    p = [max(x+d,lower(o.dest)) for o,x,d in zip(new,preferred,offsets)]
    return schedule(old,new,p,routes)

def search(args):
    rng = random.Random(args.seed)
    tile = tiles[args.tile]
    begin = time.monotonic()
    choices = (0,0,1,0)
    flips = (0,0,0)
    kind = 'winograd'
    n = 30
    offsets = [0]*n
    routes = {}
    current = 10**5
    best = 10**5
    seen = set()
    attempts = 0
    checkpoint = None
    assert len(args.prefix)>0
    while time.monotonic()-begin < args.seconds:
        attempts += 1
        if attempts%110 == 0:
            if checkpoint and attempts%220:
                flips,kind,choices,offsets,routes = checkpoint
                current = best
            else:
                flips = tuple(rng.randrange(2) for _ in range(3))
                kind = rng.choice(['winograd','winograd_alt','winograd_transpose','winograd_transpose_alt','strassen','strassen_transpose'])
                choices = tuple(rng.randrange(3) for _ in range(4))
                offsets = [0]*n
                routes = {}
                current = 10**5
        cf,ck,cc,co,cr = flips,kind,list(choices),list(offsets),dict(routes)
        tier = rng.random()
        if current < 10000:
            if tier < .24:
                cc[rng.randrange(4)] = rng.randrange(3)
            elif tier < .88:
                for j in rng.sample(range(n),rng.choice((1,1,1,2,4))):
                    co[j] += rng.choice((-18,-9,-4,-1,1,4,9,18))
            else:
                _, gadget, _ = fuse(tile,cf,ck,cc)
                elem = rng.choice([x for x in gadget if any(s<32 for s in x.srcs)])
                s = rng.choice([s for s in elem.srcs if s<32])
                cr[elem.dest,s] = rng.randrange(3)
        prog = build(tile,cf,ck,cc,co,cr)
        key = tuple(prog.ops)
        if key in seen:
            continue
        seen.add(key)
        t = rng.choice((0,.5,1,2))
        # Random acceptance threshold converted to an integer objective cap.
        cutoff = None if current == 10**5 else current+1+int(t*rng.expovariate(1))
        ir,cost,exact = measure(prog,cutoff=cutoff,limit=.22)
        if ir:
            flips,kind,choices,offsets,routes,current = cf,ck,tuple(cc),co,cr,cost
            if cost < best:
                best = cost
                checkpoint = flips,kind,choices,offsets,routes
                print('best',best,'n',len(seen),'kind',kind,'flips',flips,'choices',choices,'exact',exact,flush=True)
                Path(args.prefix+'.ir').write_text(ir)
                Path(args.prefix+'.params').write_text(repr(checkpoint)+'\n')
    print('done',best,'traces',len(seen),'moves',attempts,flush=True)

if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('tile',type=int)
    p.add_argument('prefix')
    p.add_argument('--seconds',type=int,default=60)
    p.add_argument('--seed',type=int,default=377)
    search(p.parse_args())
