"""Exhaust the donor panel's dependency orders with an indivisible handoff."""
from argparse import ArgumentParser
from collections import Counter
import random
import time

from packet import WORK, allocate, ea
from exchange import valid
from paired_trees import bound, price, SCALE


def orders(p, radius):
    lo,hi=146-radius,152+radius
    ops={o.dest:o for o in p.ops}
    block={v:(v,) for v in range(lo,hi+1) if v!=152}
    block[151]=(151,152)
    representative={v:k for k,vs in block.items() for v in vs}
    preds={k:{representative[s] for v in vs for s in ops[v].srcs
              if s in representative and representative[s]!=k} for k,vs in block.items()}
    preds[151].update((147,148,150))
    def visit(remaining,work):
        if not remaining:
            yield tuple(work)
            return
        for v in sorted(remaining):
            if not preds[v].intersection(remaining):
                yield from visit(remaining-{v},work+list(block[v]))
    for perm in visit(set(block),[]):
        yield p.ops[:lo-32]+[ops[v] for v in perm]+p.ops[hi-31:]


def run():
    cli=ArgumentParser()
    cli.add_argument('--seconds',type=int,default=49)
    cli.add_argument('--cap',type=int,default=664)
    cli.add_argument('--radius',type=int,default=2)
    args=cli.parse_args()
    p,loc=ea.parse_ir_to_ssa((WORK/'pair_b_base.ir').read_text())
    rents,fixed,obj=price(p,151)
    print('seed LP',obj,flush=True)
    seq=list(orders(p,args.radius))
    print('menu',len(seq),flush=True)
    random.Random(419).shuffle(seq)
    stop=time.monotonic()+args.seconds
    counts=Counter()
    cap=args.cap
    for raw in seq:
        if time.monotonic()>stop:
            break
        counts['orders']+=1
        data=bound(raw,p.outputs,151,rents,fixed,False)
        if data is None:
            counts['dependency']+=1
            continue
        lb,pos,end=data
        if end[146]-pos[146]>=9 or end[146]!=pos[151] or end[151]!=pos[151]+1:
            counts['handoff']+=1
            continue
        if lb>cap*SCALE or bound(raw,p.outputs,151,rents,fixed,True)[0]>cap*SCALE:
            counts['dual cutoff']+=1
            continue
        q=valid(raw,p.outputs)
        comp=int(pos[151])+31
        donor=int(pos[146])+31
        addr,cost,exact=allocate(q,eligible=(comp,),max_tier=8,cutoff=cap+1,time_limit=.35)
        counts[cost if addr else ('cutoff' if cost<10**9 else 'unknown')]+=1
        if not addr or addr[donor]!=1:
            continue
        ir=ea.emit_ir_from_ssa(q,addr)
        assert ea.verify_and_score_ir(ir)==cost
        (WORK/'handoff.ir').write_text(ir)
        print('witness',cost,exact,tuple(o.dest for o in raw),flush=True)
        cap=cost-1
    print('finish',dict(counts),flush=True)

if __name__=='__main__':
    run()
