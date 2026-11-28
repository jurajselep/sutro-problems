"""Exact one- and two-copy bypass sweep for a fixed winning arithmetic trace."""
import argparse
from splice440 import *

def moves(p, rng):
    root = {v:v for v in range(32)}
    staged=defaultdict(list)
    candidates=[]
    for o in p.ops:
        if o.code=='copy' and o.srcs[0] in root:
            origin=root[o.srcs[0]]
            root[o.dest]=origin
            candidates.extend((o.dest,x) for x in [origin]+staged[origin])
            staged[origin].append(o.dest)
    rng.shuffle(candidates)
    for k in (1,2):
        for bindings in it.combinations(candidates,k):
            rep=dict(bindings)
            if len(rep)<k:
                continue
            def follow(s):
                while s in rep:
                    s=rep[s]
                return s
            yield canonicalize_ssa(SSAProgram(
                [SSAOp(o.code,o.dest,tuple(follow(v) for v in o.srcs))
                 for o in p.ops if o.dest not in rep],p.outputs)),bindings

def main(args):
    raw=Path(args.source).read_text()
    best=verify_and_score_ir(raw)
    p,_=parse_ir_to_ssa(raw)
    start=time.monotonic()
    rng=random.Random(440)
    seen=set()
    count=Counter()
    for q,bindings in moves(p,rng):
        if time.monotonic()-start>=args.seconds:
            break
        if tuple(q.ops) in seen:
            continue
        seen.add(tuple(q.ops))
        count[len(bindings)]+=1
        ir,cost,exact=measure(q,cutoff=best,limit=.25)
        if ir and cost<best:
            best=cost
            Path(args.result).write_text(ir)
            print('best',best,bindings,'exact',exact,'traces',dict(count),flush=True)
    print('done',best,dict(count),flush=True)

if __name__=='__main__':
    cli=argparse.ArgumentParser()
    cli.add_argument('source')
    cli.add_argument('result')
    cli.add_argument('--seconds',type=float,default=50)
    main(cli.parse_args())
