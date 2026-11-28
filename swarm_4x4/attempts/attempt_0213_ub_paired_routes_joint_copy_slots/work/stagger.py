"""Price paired routes on dependency-safe staggered late panel boundaries."""
import argparse
import contextlib
from collections import Counter
from pathlib import Path
import random
import time

from paired_price import Screen, SCALE, canonical, screen_pairs
from probe import ea, input_routes, rebuild

HERE = Path(__file__).resolve().parent

def orders(base, radius):
    _,copies,uses = input_routes(base)
    focus = set(copies[29]+copies[30]+copies[31])
    focus.update(uses[r][0][0] for r in (29,30,31))
    for i in sorted({x for s in focus for x in range(s-3,s+5)}):
        for j in range(i-radius,i+radius+1):
            if i != j and base.ops[i].code != 'copy':
                order = canonical(base,i,j)
                if order:
                    yield (i,j),order

def paired_orders(base):
    # The edits lie on disjoint windows, so the first does not shift indexes
    # used by the second. Include the first product and its nearby reductions.
    for i in (97,98,99,100,101,102):
        for j in range(94,105):
            if i==j:
                continue
            left=canonical(base,i,j)
            if left is None:
                continue
            for k in (108,110,111,112,113,114,115):
                for l in range(106,119):
                    if k==l:
                        continue
                    joint=canonical(left,k,l)
                    if joint is not None:
                        yield ((i,j),(k,l)),joint

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--seconds',type=float,default=145)
    ap.add_argument('--limit',type=int,default=300)
    ap.add_argument('--priority',type=int,default=213)
    ap.add_argument('--cap',type=int,default=664)
    ap.add_argument('--mode',choices=('all-served','relay-served','transport'),default='relay-served')
    ap.add_argument('--double',action='store_true')
    ap.add_argument('--label',default='stagger')
    args = ap.parse_args()
    stop = time.monotonic()+args.seconds
    rng = random.Random(args.priority)
    base,_ = ea.parse_ir_to_ssa((HERE/'control.ir').read_text())
    available = list(paired_orders(base) if args.double else orders(base,7))
    rng.shuffle(available)
    best = args.cap
    rank = ()
    seen_order = set()
    seen_edit = set()
    counts = Counter()
    with (HERE/(args.label+'_projection.log')).open('w') as log:
        for move,program in available:
            if time.monotonic()>stop or len(seen_order)>=args.limit:
                break
            key = tuple(program.ops)
            if key in seen_order:
                continue
            seen_order.add(key)
            screen = Screen(program,8)
            counts['priced_orders']+=1
            # Favor order changes with a low fixed-route LP value.
            if screen.offsets[0]>669*SCALE:
                counts['order_above_669']+=1
                continue
            finalists = []
            for roots in ((30,29),(29,30),(31,7),(30,31)):
                with contextlib.redirect_stdout(log):
                    total,candidates=screen_pairs(screen,roots,args.mode,12,1,best)
                counts['paired_placements']+=total
                counts['survivors']+=len(candidates)
                finalists.extend((p,roots) for p in candidates)
            rng.shuffle(finalists)
            finalists.sort(key=lambda entry:(entry[0][0],-len(set(entry[0][1][-4:]))))
            for (bound,*pair),roots in finalists[:8 if args.double else 12]:
                edits = {r:(tuple(map(int,vec[1:1+vec[0]])),tuple(map(int,vec[-4:])))
                         for r,vec in zip(roots,pair)}
                routed = rebuild(program,edits)
                key = tuple(routed.ops)
                if key in seen_edit:
                    continue
                seen_edit.add(key)
                addr,cost,exact=ea.solve_tier_exact(routed,cutoff=best+1,max_tier=8,time_limit=1)
                if addr is None:
                    counts['cutoff' if cost<10**9 else 'unresolved']+=1
                    continue
                assert cost*SCALE>=bound
                counts['verified']+=1
                _,cc,_=input_routes(routed)
                r=roots[0]
                addresses=[addr[r]]+[addr[routed.ops[i].dest] for i in cc[r]]
                new_rank=(len(set(map(ea.addr_cost,addresses))),len(set(edits[r][1])),
                          cc[r][1]-cc[r][0])
                if not rank or cost<best or cost==best and new_rank>rank:
                    ir=ea.emit_ir_from_ssa(routed,addr)
                    assert ea.verify_and_score_ir(ir)==cost
                    (HERE/(args.label+'.ir')).write_text(ir)
                    print('witness',move,edits,addresses,cost,exact,flush=True)
                    best,rank=cost,new_rank
            if len(seen_order)%20==0:
                print('progress',dict(counts),'traces',len(seen_edit),flush=True)
    print('summary',len(available),len(seen_order),len(seen_edit),
          best if rank else 'no-witness',dict(counts),flush=True)

if __name__=='__main__':
    main()
