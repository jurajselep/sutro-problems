"""Release-sensitive local schedules at one late seam, with exact coloring."""
import argparse
from collections import Counter
from itertools import combinations
import random
import time

from seam import WORK, alloc, base, deps, ops, panels, release

def family(order, lo, hi, row_ids, rng):
    interior=list(order[lo:hi])
    # Move one operation throughout its legal range, or shift a product
    # with its reductions or a pair of ready reductions as a packet.
    successors=[set() for _ in ops]
    for i, parents in enumerate(deps):
        for p in parents:
            successors[p].add(i)
    available = [(i,) for i in interior if ops[i].code != "mul"]
    for p in row_ids:
        packet=[p]
        for i in interior[interior.index(p)+1:]:
            if ops[i].code=="add" and any(j in packet for j in deps[i]):
                packet.append(i)
        available.extend(tuple(packet[:n]) for n in range(1,len(packet)+1))
    if rng.random() < 0.4:
        adds=[i for i in interior if ops[i].code=="add"]
        available.extend(rng.sample(list(combinations(adds,2)),min(25,len(adds)*(len(adds)-1)//2)))
    moves=[]
    for items in dict.fromkeys(available):
        remain=[i for i in interior if i not in items]
        positions={j:p for p,j in enumerate(remain)}
        before=max((positions[d]+1 for i in items for d in deps[i] if d in positions),default=0)
        after=min((positions[d] for i in items for d in successors[i] if d in positions),default=len(remain))
        for cut in range(before,after+1):
            alt=(*order[:lo],*remain[:cut],*items,*remain[cut:],*order[hi:])
            if alt != order:
                moves.append(alt)
    rng.shuffle(moves)
    return moves

def run(args):
    left,right=panels[args.seam:args.seam+2]
    lo=panels[args.seam-1][-1]+1
    hi=right[-1]+1
    while hi<len(ops) and ops[hi].code!="mul":
        hi+=1
    orig=[*range(len(ops))]
    anchor=tuple(map(int,(WORK/f"{args.anchor}.order").read_text().split()))
    assert set(anchor[lo:hi])==set(orig[lo:hi]) and anchor[:lo]==tuple(orig[:lo]) and anchor[hi:]==tuple(orig[hi:])
    rng=random.Random(214)
    todo=family(anchor,lo,hi,left+right,rng)
    seen={anchor}
    stats=Counter()
    best=(10**9,0)
    deadline=time.monotonic()+args.seconds
    while todo and time.monotonic()<deadline:
        full=todo.pop()
        if full in seen:
            continue
        crossings=[i in left for i in full[lo:hi] if i in left+right]
        switches=sum(a!=b for a,b in zip(crossings,crossings[1:]))
        early=release(full)
        if switches<(2 if args.mixed else 1) or (switches==1 and crossings[0]) or not early:
            continue
        seen.add(full)
        pos={i:j for j,i in enumerate(full)}
        if any(pos[d]>=pos[i] for i in full[lo:hi] for d in deps[i]):
            stats["non_topological"]+=1
            continue
        trace=alloc.canonicalize_ssa(alloc.SSAProgram([ops[i] for i in full],base.outputs))
        addr,cost,exact=alloc.solve_tier_exact(trace,max_tier=7,time_limit=.4)
        stats["optimal" if exact else "unresolved"]+=1
        if addr:
            ir=alloc.emit_ir_from_ssa(trace,addr)
            assert alloc.verify_and_score_ir(ir)==cost
            stats[cost]+=1
            rank=(cost,-max(old-new for _,old,new in early))
            if rank<best:
                best=rank
                (WORK/f"{args.prefix}.ir").write_text(ir)
                (WORK/f"{args.prefix}.order").write_text(" ".join(map(str,full))+"\n")
                print("BEST",cost,early,switches,exact,flush=True)
                if cost < 665:
                    break
            if exact and (cost<=best[0] or cost<=best[0]+1 and rng.random()<.065):
                added=family(full,lo,hi,left+right,rng)
                todo.extend(added[:70])
        if (stats["optimal"]+stats["unresolved"])%200==0:
            print("progress",len(seen),best,stats[665],flush=True)
    print("DONE",len(seen),best,dict(stats),flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("prefix")
    p.add_argument("anchor")
    p.add_argument("seam",type=int)
    p.add_argument("--mixed",action="store_true")
    p.add_argument("--seconds",type=float,default=100)
    run(p.parse_args())
