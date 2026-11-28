"""One closed tile with independently oriented Winograd form trees."""
from pathlib import Path
import sys
sys.path.insert(0, str(next(Path('..').glob('attempt_0084*/work')).resolve()))
from search import *
import argparse

def make(tile, flips, trans, left, right, decoder):
    old, ops, _ = prepare(tile, flips, 'winograd_transpose' if trans else 'winograd')
    s1,s2,s3,s4,t1,t2,t3,t4 = ops[:8]
    if left:
        ops[1] = SSAOp('sub', s2.dest, (s1.srcs[1], s3.dest))
        ops[1], ops[2] = ops[2], ops[1]
    if right:
        ops[5] = SSAOp('add', t2.dest, (t1.srcs[1], t3.dest))
        ops[5], ops[6] = ops[6], ops[5]
    if decoder:
        # Decode the selected output by adding the held fourth output and
        # removing an off-diagonal term. This changes where the shared
        # quadratic prefixes are last read.
        x,u2,u3,u4,y,z,w = ops[-7:]
        if decoder == 1:
            # The fourth output consumes the original u3. Recover u3
            # after it and route only the lower-left read to the recovery.
            fresh = max(o.dest for o in old+ops)+1
            recovery = SSAOp('sub',fresh,(w.dest,u4.srcs[1]))
            ops[-7:] = [x,u2,u3,u4,w,y,recovery,SSAOp(z.code,z.dest,(fresh,z.srcs[1]))]
        else:
            fresh = max(o.dest for o in old+ops)+1
            ops[-7:] = [x,u2,u3,w,z,SSAOp('sub',fresh,(w.dest,u3.srcs[1])),
                        SSAOp(y.code,y.dest,(fresh,y.srcs[1]))]
    preferred = {v:float(v) for v in tile[3]}
    for op in reversed(ops):
        for src in op.srcs:
            preferred[src] = min(preferred.get(src,1e9), preferred[op.dest] - .1)
    return old,ops,[preferred[o.dest] for o in ops]

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--seconds',type=float,default=0)
    p.add_argument('--trials',type=int)
    p.add_argument('--out',default='work/first.ir')
    p.add_argument('--tile',type=int,default=None)
    p.add_argument('--initial',type=int,default=2000)
    args=p.parse_args()
    start=time.monotonic()
    rng=random.Random(505)
    indices=[args.tile] if args.tile is not None else list(range(len(tiles)))
    if 0 in indices: indices.remove(0); indices.insert(0,0)
    best=args.initial
    n=0
    while n == 0 or (args.trials is not None and n < args.trials) or time.monotonic()-start < args.seconds:
        idx=indices[n%len(indices)]
        flips=tuple(rng.randrange(2) for k in range(3)) if n else (1,0,1)
        trans=bool(rng.randrange(2)) if n else True
        left,right=(bool(rng.randrange(2)),bool(rng.randrange(2))) if n else (True,True)
        decoder=rng.choices((0,1,2),(8,1,3))[0] if n else 0
        old,new,preferred=make(tiles[idx],flips,trans,left,right,decoder)
        if n:
            offset=rng.uniform(-15,16); jitter=rng.uniform(0,23)
            preferred=[v+offset+rng.uniform(-jitter,jitter) for v in preferred]
        routes={(o.dest,s):rng.choices((0,1,2),(5,2,3))[0] for o in new for s in o.srcs if s<32} if n else {}
        ir,cost,exact=measure(schedule(old,new,preferred,routes),cutoff=best-1,limit=1)
        if ir and cost<best:
            best=cost
            Path(args.out).write_text(ir)
            print(n,idx,tiles[idx][:3],flips,trans,left,right,decoder,cost,exact,breakdown(ir),flush=True)
        n+=1
    print('done',n,best)

if __name__ == '__main__':
    main()
