"""Test two-hop partitions with a joint swap across the next panel's release."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import random
import sys
import time

from relay_probe import ea, input_routes, rebuild, WORK


def movement_variants(p, readings, rng):
    yield (),p
    # Slide either handoff reader next to a reduction of a different output, or
    # slide that reduction across it. Copy slots are chosen in the resulting order.
    pairs = set()
    for pi,_ in readings:
        for j in range(max(0,pi-4),min(len(p.ops),pi+5)):
            if p.ops[j].code == 'add':
                pairs.update(((pi,j),(j,pi)))
    pairs=sorted(pairs)
    rng.shuffle(pairs)
    for a,b in pairs:
        variant=list(p.ops)
        variant.insert(b,variant.pop(a))
        available = set(range(32))
        for op in variant:
            if not set(op.srcs) <= available:
                break
            available.add(op.dest)
        else:
            yield (a,b),ea.canonicalize_ssa(ea.SSAProgram(variant,p.outputs))


def slots(p, first_read, later_read, existing, span):
    return sorted(set([first_read, *(x for x in existing if x <= first_read),
                  *(i for i in range(later_read,first_read)
                    if i>=first_read-span and p.ops[i].code=='add')]))


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('label')
    ap.add_argument('paths',type=Path,nargs='+')
    ap.add_argument('--roots',nargs='+',type=int,default=[3,7,11,15,28,29,30,31])
    ap.add_argument('--cap',type=int,default=665)
    ap.add_argument('--limit',type=int,default=700)
    ap.add_argument('--all-homes',action='store_true')
    ap.add_argument('--fixed',action='store_true')
    args=ap.parse_args()
    rng=random.Random(406)
    best,rank=args.cap,()
    begin=time.monotonic()
    for path in args.paths:
        p,_=ea.parse_ir_to_ssa(path.read_text())
        _,cs,us=input_routes(p)
        seen=set()
        for r in args.roots:
            stats=Counter()
            variants=[((),p)] if args.fixed else list(movement_variants(p,us[r],rng))
            lists=[]
            partitions=[p for p in product(range(3),repeat=4) if 1 in p and p.count(2)>=2 and
                       (not args.all_homes or 0 in p)]
            for move,q in variants:
                _, qc,qu=input_routes(q)
                rs=[i for i,_ in qu[r]]
                pool=[]
                for part in partitions:
                    early,late=rs[part.index(1)],rs[part.index(2)]
                    if early>=late or (not args.all_homes and part[-1]!=2):
                        continue
                    for a,b in product(slots(q,early,max(0,early-5),qc[r],5),slots(q,late,early+1,qc[r],5)):
                        if b>early:
                            pool.append((q,move,a,b,part))
                rng.shuffle(pool)
                lists.append(pool)
            # Round robin to include every type of edit within the cap on traces.
            for k in range(max(map(len,lists))):
                for pool in lists:
                    if k>=len(pool) or stats['allocated']>=args.limit:
                        continue
                    q,move,a,b,part=pool[k]
                    trace=rebuild(q,{r:((a,b),part)})
                    if trace is None or tuple(trace.ops) in seen:
                        continue
                    seen.add(tuple(trace.ops))
                    stats['allocated']+=1
                    addr,cost,exact=ea.solve_tier_exact(trace,max_tier=8,cutoff=best+1,time_limit=.6)
                    if addr is None:
                        stats['cutoff' if cost<10**9 else 'unresolved']+=1
                        continue
                    _,copies,uses=input_routes(trace)
                    x,y=copies[r]
                    homes=[addr[r],addr[trace.ops[x].dest],addr[trace.ops[y].dest]]
                    tiers=tuple(map(ea.addr_cost,homes))
                    quality=(len(set(part)),len(set(tiers)),tiers[0]>tiers[1]>tiers[2],bool(move),y-x)
                    stats[cost,exact]+=1
                    if exact and (cost<best or cost==best and quality>rank):
                        ir=ea.emit_ir_from_ssa(trace,addr)
                        assert ea.verify_and_score_ir(ir)==cost
                        (WORK/f'{args.label}.ir').write_text(ir)
                        (WORK/f'{args.label}.recipe').write_text(repr((str(path),move,r,((a,b),part),cost))+'\n')
                        print('witness',cost,r,path,move,(a,b,part),homes,tiers,(x,y),flush=True)
                        best,rank=cost,quality
            print('summary',r,path,len(variants),dict(stats),round(time.monotonic()-begin,2),flush=True)

if __name__=='__main__':
    main()
