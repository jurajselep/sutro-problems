"""Exhaustively place one crossing product block and vary how it drains reductions."""
import argparse
from collections import Counter
from itertools import permutations
import random
import time

from seam import WORK, alloc, base, deps, ops, panels, products, release, tags

def packet_order(lo, hi, order, policy):
    pending = set(range(lo, hi))
    result = []
    original_slots = dict(zip(order, sorted(order)))
    def emit(i):
        if i not in pending:
            return
        for predecessor in deps[i]:
            emit(predecessor)
        result.append(i)
        pending.remove(i)
    def drain(match):
        for j in sorted(pending):
            if ops[j].code == "add" and match(j) and all(d not in pending for d in deps[j]):
                emit(j)
    for i in order:
        output = tags[ops[i].dest][1]
        if policy != "all":
            drain(lambda j: j < original_slots[i])
        emit(i)
        if policy in ("all", "own"):
            drain(lambda j: policy == "all" or tags[ops[j].dest][1] == output)
    for j in sorted(pending):
        emit(j)
    return (*range(lo), *result, *range(hi, len(ops)))

def patterns(a,b):
    # A single block crosses the original boundary. Permute its rows
    # independently of the surrounding column traversal.
    for side in (0,1):
        source = (b,a)[side]
        other = (a,b)[side]
        for start in range(4):
            for stop in range(start+1,5):
                left, right = source[:start], source[stop:]
                for moved in permutations(source[start:stop]):
                    for cut in range(4) if side == 0 else range(1,5):
                        interleaved = (*other[:cut], *moved, *other[cut:])
                        yield ((*interleaved, *left, *right) if side == 0
                               else (*left, *right, *interleaved))

def run(args):
    started = time.monotonic()
    cases = []
    for b in args.seams:
        left, right = panels[b:b+2]
        lo = panels[b-1][-1]+1 if b else 0
        hi = right[-1]+1
        while hi<len(ops) and ops[hi].code in ("add", "copy"):
            hi += 1
        for pattern in dict.fromkeys(patterns(left,right)):
            for policy in ("own", "all", "slots"):
                cases.append((b,lo,hi,pattern,policy))
    random.Random(214).shuffle(cases)
    seen = set()
    stats = Counter()
    best = (10**9, 0)
    for b, lo, hi, pattern, policy in cases:
        if time.monotonic()-started >= args.seconds:
            break
        order = packet_order(lo, hi, pattern, policy)
        earlier = release(order)
        if order in seen or not earlier:
            continue
        assert tuple(i for i in order[lo:hi] if ops[i].code == "mul") == pattern
        seen.add(order)
        trace = alloc.canonicalize_ssa(alloc.SSAProgram([ops[i] for i in order],base.outputs))
        address,cost,exact = alloc.solve_tier_exact(trace,max_tier=7,time_limit=.3)
        stats["optimal" if exact else "unresolved"] += 1
        if address:
            ir = alloc.emit_ir_from_ssa(trace,address)
            assert alloc.verify_and_score_ir(ir) == cost
            stats[cost] += 1
            gain = max(old-new for _,old,new in earlier)
            if (cost,-gain) < best:
                best = cost,-gain
                (WORK/f"{args.prefix}.ir").write_text(ir)
                (WORK/f"{args.prefix}.order").write_text(" ".join(map(str,order))+"\n")
                print("BEST",cost,b,(lo,hi),pattern,policy,earlier,exact,flush=True)
                if cost < 665:
                    break
        if len(seen)%200==0:
            print("progress",len(seen),best,stats[665],flush=True)
    print("DONE",len(seen),best,dict(stats),flush=True)

if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("prefix")
    p.add_argument("seams",type=int,nargs="+")
    p.add_argument("--seconds",type=float,default=90)
    run(p.parse_args())
