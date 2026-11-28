"""One-tile probes with pressure-guided insertion into an exterior skeleton."""
import argparse
from collections import Counter, defaultdict
import heapq
import random
import time
import sys
from pathlib import Path
sys.path.insert(0, str(next(Path('..').glob('attempt_0084*/work')).resolve()))
from search import *

def splice(old, new, rng, style):
    """Protect the exterior relative order, with explicit replica lifetimes."""
    succ = defaultdict(list)
    deps = {}
    bydest = {o.dest:o for o in old+new}
    previous = {}
    for left,right in zip(old,old[1:]):
        previous[right.dest] = left.dest
    for o in old+new:
        sources = set(s for s in o.srcs if s >= 32)
        if o.dest in previous:
            sources.add(previous[o.dest])
        deps[o.dest] = len(sources)
        for source in sources:
            succ[source].append(o.dest)
    oldids = {o.dest for o in old}
    deadline = {o.dest:o.dest for o in old}
    for o in reversed(new):
        deadline[o.dest] = min((deadline[v] for v in succ[o.dest]), default=o.dest)
    users = Counter(s for o in old+new for s in o.srcs)
    users.update(base.outputs)
    ready = {v for v, count in deps.items() if count==0}
    aliases = {i:[i] for i in range(32)}
    origin = {i:i for i in range(32)}
    out = []
    while ready:
        exterior = min((v for v in ready if v in oldids), default=min(deadline[v] for v in ready))
        def key(v):
            if v in oldids:
                return 0
            o = bydest[v]
            slack = deadline[v]-exterior
            deaths = sum(users[s]==1 for s in o.srcs)
            return style[0] - slack*style[1] + deaths*style[2] + rng.uniform(-style[3],style[3])
        v = max(sorted(ready), key=key)
        ready.remove(v)
        o = bydest[v]
        srcs = []
        for s in o.srcs:
            users[s]-=1
            if v not in oldids and s < 32:
                pool = aliases[s]
                lucky = [x for x in pool if users[x] > 0]
                if lucky:
                    s = lucky[-1]
            srcs.append(s)
        if o.code=='copy' and o.srcs[0] in origin:
            r=origin[o.srcs[0]]
            origin[v]=r
            aliases[r].append(v)
        out.append(SSAOp(o.code,v,tuple(srcs)))
        for w in succ[v]:
            deps[w]-=1
            if not deps[w]:
                ready.add(w)
    assert len(out)==len(bydest)
    return canonicalize_ssa(SSAProgram(out,base.outputs))

def run(args):
    rng=random.Random(440)
    start=time.monotonic()
    best=1800
    seen=set()
    for i in range(args.trials):
        if args.seconds and time.monotonic()-start > args.seconds:
            break
        idx = args.tile if args.tile is not None else i%len(tiles)
        flips = tuple(rng.randrange(2) for _ in range(3)) if i else (1,0,1)
        kind = rng.choice(('winograd','winograd_transpose','strassen','strassen_transpose','winograd_alt')) if i else 'winograd_transpose'
        old,new,_=prepare(tiles[idx],flips,kind)
        style=(rng.uniform(1,15),rng.uniform(.1,1.4),rng.uniform(0,8),rng.uniform(0,10)) if i else (5,.7,3,0)
        prog=splice(old,new,rng,style)
        key=tuple(prog.ops)
        if key in seen:
            continue
        seen.add(key)
        ir,cost,exact=measure(prog,cutoff=best-1,limit=1)
        if ir and cost < best:
            best=cost
            Path(args.output).write_text(ir)
            print('best',i,len(seen),idx,tiles[idx][:3],flips,kind,cost,exact,breakdown(ir),flush=True)
    print('done',len(seen),best,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('output')
    p.add_argument('--tile',type=int)
    p.add_argument('--trials',type=int,default=1)
    p.add_argument('--seconds',type=float)
    run(p.parse_args())
