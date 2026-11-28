"""Try peer capture and product packets while preserving the last-use handoff."""
from argparse import ArgumentParser
from itertools import permutations, product
from collections import Counter
import random
import time

from packet import WORK, allocate, ea
from exchange import valid
from paired_trees import bound, price, SCALE


def menu(p):
    peer=159
    g=152
    sem=ea.decompile_semantics(p)
    assert sem[peer]==('B',3,0)
    products=tuple(o.dest for o in p.ops if o.code=='mul' and peer in o.srcs)
    chains={}
    for r in products:
        v=r
        chain=[v]
        while v not in p.outputs:
            v=next(o.dest for o in p.ops if v in o.srcs)
            chain.append(v)
        chains[r]=tuple(chain)
    prior=tuple(o.dest for o in p.ops if g<o.dest<peer)
    fixed=tuple(o.dest for o in p.ops if o.dest<=g)
    for perm in permutations(products):
        for flags in product((0,1),repeat=4):
            front=sum((chains[v] if flags[i] else (v,) for i,v in enumerate(perm)),())
            back=sum((chains[v][1:] for i,v in enumerate(perm) if not flags[i]),())
            blocks = (tuple((v,) for v in front), [chains[v] if flags[i] else (v,)
                                                  for i,v in enumerate(perm)])
            for block in blocks:
                for split in range(len(prior)+1):
                    for after in range(len(block)+1):
                        for yet in (False, True):
                            yield fixed+prior[:split]+(peer,)+sum(block[:after],())+(
                                back+prior[split:]+sum(block[after:],()) if yet and after==len(block)
                                else prior[split:]+sum(block[after:],())+back)


def run():
    ap=ArgumentParser()
    ap.add_argument('--seconds',type=int,default=90)
    ap.add_argument('--cap',type=int,default=664)
    args=ap.parse_args()
    p,loc=ea.parse_ir_to_ssa((WORK/'pair_b_base.ir').read_text())
    assert loc[151]==loc[146]==1
    weights,fixed,cost=price(p,151)
    print('seed LP',cost,flush=True)
    orders=sorted(set(menu(p)))
    print('menu',len(orders),flush=True)
    random.Random(419).shuffle(orders)
    stop=time.monotonic()+args.seconds
    best=args.cap
    counts=Counter()
    for order in orders:
        if time.monotonic()>stop:
            break
        raw=[p.ops[v-32] for v in order]
        counts['orders']+=1
        scope=bound(raw,p.outputs,151,weights,fixed,False)
        if scope is None:
            counts['dependency']+=1
            continue
        lb,birth,end=scope
        if lb>best*SCALE or bound(raw,p.outputs,151,weights,fixed,True)[0]>best*SCALE:
            counts['dual cutoff']+=1
            continue
        q=valid(raw,p.outputs)
        addr,cost,exact=allocate(q,eligible=(151,),max_tier=8,cutoff=best+1,time_limit=.4)
        counts[cost if addr else ('cutoff' if cost<10**9 else 'unknown')]+=1
        if addr is None:
            continue
        ir=ea.emit_ir_from_ssa(q,addr)
        assert ea.verify_and_score_ir(ir)==cost
        print('witness',cost,exact,flush=True)
        (WORK/'tail_packets.ir').write_text(ir)
        (WORK/'tail_packets.txt').write_text(repr((cost,exact,order))+'\n')
        best=cost-1
    print('finish',dict(counts),flush=True)

if __name__=='__main__':
    run()
