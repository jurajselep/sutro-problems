"""Swap adjacent operation packets and explore legal local retimings."""
import argparse
from collections import Counter, defaultdict
from itertools import combinations
import random
import time
from panels import WORK, alloc, base, bounds, deps, ops, panels, release

def legal(seam, order):
    lo,hi = bounds(seam)
    pos = {i:p for p,i in enumerate(order,lo)}
    if any(pos.get(d, -1) >= pos[i] for i in order for d in deps[i]):
        return
    left,right = map(set,panels[seam:seam+2])
    membership = [i in left for i in order if i in left or i in right]
    if sum(a!=b for a,b in zip(membership,membership[1:])) < 2:
        return
    full = (*range(lo),*order,*range(hi,len(ops)))
    early = release(full)
    if early:
        return full,early

def seeds(seam):
    lo,hi = bounds(seam)
    left,right = map(set,panels[seam:seam+2])
    for a,b,c in combinations(range(lo,hi+1),3):
        if not (left.intersection(range(a,b)) and right.intersection(range(b,c))):
            continue
        yield (*range(lo,a),*range(b,c),*range(a,b),*range(c,hi))

def moves(order, band):
    for index,i in enumerate(order):
        if ops[i].code == "mul":
            continue
        rest = order[:index]+order[index+1:]
        for j in range(max(0,index-band),min(len(order),index+band+1)):
            if j != index:
                yield (*rest[:j],i,*rest[j:])

def run(seams, seconds):
    rng = random.Random(279)
    start = time.monotonic()
    seen = defaultdict(set)
    counts = Counter()
    best = (float("inf"),0)
    pools = defaultdict(list)
    tasks = [(seam,s) for seam in seams for s in seeds(seam)]
    tasks.sort(key=lambda pair: sum(i != j for i,j in zip(pair[1],range(*bounds(pair[0])))))
    def evaluate(seam, local, phase):
        nonlocal best
        eligible = legal(seam,local)
        if local in seen[seam] or eligible is None:
            return
        seen[seam].add(local)
        order, early = eligible
        trace = alloc.canonicalize_ssa(alloc.SSAProgram([ops[i] for i in order],base.outputs))
        addr, cost, exact = alloc.solve_tier_exact(trace,max_tier=7,time_limit=.8)
        counts[phase,seam,cost if addr else "unscored",exact] += 1
        if not addr:
            return
        ir = alloc.emit_ir_from_ssa(trace,addr)
        assert alloc.verify_and_score_ir(ir) == cost
        key = cost,-max(old-new for _,old,new in early)
        if key < best:
            best = key
            (WORK/"packets.ir").write_text(ir)
            (WORK/"packets.order").write_text(" ".join(map(str,order))+"\n")
            print("BEST", cost, seam, phase, early, exact, flush=True)
        return key

    for seam,local in tasks:
        if time.monotonic()-start > seconds*.35:
            break
        key = evaluate(seam,local,"rotate")
        if key:
            pools[seam].append((key,local))
    for round_number in range(10):
        tasks = []
        for seam in seams:
            keep = sorted(pools[seam])[:8]
            pools[seam] = keep.copy()
            for _,local in keep:
                tasks.extend((seam,order) for order in moves(local,2+round_number))
        rng.shuffle(tasks)
        for seam,local in tasks:
            if time.monotonic()-start > seconds:
                break
            key = evaluate(seam,local,"retime")
            if key:
                pools[seam].append((key,local))
        if time.monotonic()-start > seconds or not tasks:
            break
    for (phase,seam) in sorted({(p,s) for p,s,_,_ in counts}):
        costs = Counter({(c,e):n for (p,s,c,e),n in counts.items() if (p,s)==(phase,seam)})
        print("SUMMARY",phase,seam,sum(costs.values()),dict(costs),flush=True)
    print("DONE",sum(map(len,seen.values())),best,flush=True)

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("seams",type=int,nargs="+")
    ap.add_argument("--seconds",type=float,default=120)
    args = ap.parse_args()
    run(args.seams,args.seconds)
