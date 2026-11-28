"""Search one seam by moving immediately reducing row packets."""
from collections import Counter
from itertools import combinations
import argparse
import random
import time

from seam import WORK, alloc, base, ops, panels, release, tags

def packets(b):
    """Each product owns its adjacent reductions; prerequisite copies stay mobile."""
    right = panels[b+1]
    lo = panels[b-1][-1]+1 if b else 0
    hi = right[-1]+1
    while hi<len(ops) and ops[hi].code != "mul":
        hi += 1
    prods = panels[b] + right
    buckets = {i: [i] for i in prods}
    dest_to_product = {ops[i].dest: i for i in prods}
    for i in range(lo,hi):
        if ops[i].code == "add":
            parents = {dest_to_product[s] for s in ops[i].srcs if s in dest_to_product}
            if len(parents) == 1:
                product = next(iter(parents))
                buckets[product].append(i)
                dest_to_product[ops[i].dest] = product
    return lo, hi, prods, buckets

def trials(b):
    lo, hi, prods, buckets = packets(b)
    # Enumerate stable row-packet interleavings in both column orientations.
    for left,right in ((prods[:4],prods[4:]),(prods[4:],prods[:4])):
        variants = [(left,right)]
        row = lambda i: tags[ops[i].dest][1]//4
        variants += [(sorted(left,key=row),sorted(right,key=row)),
                     (sorted(left,key=row,reverse=True),sorted(right,key=row,reverse=True))]
        for a,d in variants:
            for lidx in list(combinations(range(8),4))[1:-1]:
                li, ri = iter(a), iter(d)
                order = [next(li if i in lidx else ri) for i in range(8)]
                for take in (0,1,2,3):
                    yield lo, hi, order, buckets, take

def build(lo, hi, order, buckets, take, rng=None):
    pending = set(range(lo,hi))
    emitted = []
    now = set()
    owners = {i:p for p, packet in buckets.items() for i in packet}
    key = dict(zip(order,sorted(order)))
    def append(i):
        if i in pending:
            for s in ops[i].srcs:
                append(s-32)
            emitted.append(i)
            pending.remove(i)
    for p in order:
        if take in (1,3):
            for j in sorted(pending):
                if j>=key[p]:
                    break
                if ops[j].code=="copy" or (j not in owners and ops[j].code=="add"):
                    if all(s-32 not in pending for s in ops[j].srcs):
                        append(j)
        append(p)
        now.add(p)
        if take in (0,1):
            todo = buckets[p][1:]
        elif take == 2:
            todo = [j for j in sorted(pending) if ops[j].code=="add"]
        else:
            todo = [j for q in now for j in buckets[q][1:] if j<key[p]]
        for j in sorted(todo):
            if all(s-32 not in pending for s in ops[j].srcs):
                append(j)
    for j in sorted(pending):
        append(j)
    return (*range(lo),*emitted,*range(hi,len(ops)))

def search(args):
    rng=random.Random(214)
    test=[(b,t) for b in args.seams for t in trials(b)]
    rng.shuffle(test)
    deadline=time.monotonic()+args.seconds
    seen=set()
    stats=Counter()
    best=(10**9,0)
    for b,(lo,hi,order,buckets,take) in test:
        if time.monotonic()>=deadline:
            break
        full=build(lo,hi,order,buckets,take)
        early=release(full)
        if not early or full in seen:
            continue
        assert [i for i in full if i in order]==order
        seen.add(full)
        trace=alloc.canonicalize_ssa(alloc.SSAProgram([ops[i] for i in full],base.outputs))
        addr,cost,exact=alloc.solve_tier_exact(trace,max_tier=7,time_limit=.35)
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
                print("BEST",cost,b,(lo,hi),order,take,early,exact,flush=True)
                if cost<665: break
        if len(seen)%250==0:
            print("progress",len(seen),best,stats[665],flush=True)
    print("DONE",len(seen),best,dict(stats),flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("prefix")
    p.add_argument("seams",nargs="+",type=int)
    p.add_argument("--seconds",type=float,default=95)
    search(p.parse_args())
