"""Rank legal schedules by tier pressure before exact full-trace scoring."""
import argparse
from collections import Counter
import random
import time
from panels import WORK, alloc, base, bounds, deps, ops, panels, release
from packets import legal, seeds

_, addr = alloc.parse_ir_to_ssa((WORK/"control.ir").read_text())
n, birth, end, reads, _, _ = alloc.extract_liveness_and_cliques(base)

def sample(seam, rng, steps):
    lo,hi = bounds(seam)
    base_order = tuple(range(lo,hi))
    pset = set(panels[seam]+panels[seam+1])
    users = [set() for _ in range(n)]
    for i,op in enumerate(ops):
        for v in op.srcs:
            users[v].add(i)
    masks = [sum(1<<v for v in range(n) if alloc.addr_cost(addr[v]) == t)
             for t in range(1,8)]
    lives = {}
    enter = sum(1<<v for v in range(n) if birth[v] <= lo < end[v])
    born = [1<<op.dest for op in ops]
    sinks = [[(1<<v, sum(1<<(i-lo) for i in ss if lo <= i < hi))
              for v in set(op.srcs) if end[v] <= hi for ss in (users[v],)]
             for op in ops]
    dep_masks = [sum(1<<(i-lo) for i in deps[j] if lo <= i < hi)
                 for j in range(lo,hi)]
    def pressure(order):
        live = enter
        mask = 0
        over = [0]*7
        peak = [0]*7
        for i in order:
            mask |= 1<<(i-lo)
            live = lives.get(mask)
            if live is None:
                previous = lives.get(mask ^ (1<<(i-lo)),enter)
                live = previous | born[i]
                for v, pending in sinks[i]:
                    if pending & mask == pending:
                        live &= ~v
                lives[mask] = live
            for t, tier in enumerate(masks):
                excess = max(0,(live & tier).bit_count()-(2*t+1))
                peak[t] = max(peak[t],excess)
                over[t] += excess
        return peak,over

    starters = [base_order,*(s for s in seeds(seam) if legal(seam,s))]
    anchor = WORK/"packets.order"
    if seam == 14 and anchor.exists():
        starters += [tuple(map(int,anchor.read_text().split()))[lo:hi]]
    seen = {}
    state = base_order
    key = 0
    peak,over = pressure(state)
    for step in range(steps):
        if step % 120 == 0:
            state = rng.choice(starters) if rng.random() < .75 or not seen else rng.choice(list(seen))
            peak,over = pressure(state)
            weights = [rng.uniform(.8,1.2)*(7-t) for t in range(7)]
            key = sum(w*(p+v*.045) for w,p,v in zip(weights,peak,over))
        a = rng.randrange(len(state))
        b = min(len(state)-1,max(0,a+rng.choice((-5,-4,-3,-2,-1,1,2,3,4,5))))
        if a == b:
            continue
        i = state[a]
        stripped = state[:a]+state[a+1:]
        proposal = (*stripped[:b],i,*stripped[b:])
        mask = 0
        for j in proposal:
            if dep_masks[j-lo] & ~mask:
                break
            mask |= 1<<(j-lo)
        else:
            peak,over = pressure(proposal)
            value = sum(w*(p+v*.045) for w,p,v in zip(weights,peak,over))
            if value <= key or rng.random() < .075:
                state,key = proposal,value
            if proposal not in seen and legal(seam,proposal):
                traversal = tuple(j for j in proposal if j in pset)
                seen[proposal] = (sum(peak),sum(over),traversal)
    return sorted(seen.items(),key=lambda item:item[1][:2])

def run(seams,seconds,steps):
    started = time.monotonic()
    rng = random.Random(279)
    rated = {seam:sample(seam,rng,steps) for seam in seams}
    print("RATED",{k:len(r) for k,r in rated.items()},flush=True)
    best = (float("inf"),0)
    counts = Counter()
    shortlist = []
    for seam,items in rated.items():
        # Cover distinct product traversals before trying more variants of one.
        ranks = Counter()
        for idx,(local,(_,_,traversal)) in enumerate(items):
            rank = ranks[traversal]
            ranks[traversal] += 1
            shortlist.append((idx+rank*6,seam,local))
    for _, seam, local in sorted(shortlist):
        if time.monotonic()-started >= seconds:
            break
        order,early = legal(seam,local)
        pg = alloc.canonicalize_ssa(alloc.SSAProgram([ops[i] for i in order],base.outputs))
        addresses,cost,exact = alloc.solve_tier_exact(pg,max_tier=7,time_limit=.8)
        counts[seam,cost if addresses else "unscored",exact] += 1
        if not addresses:
            continue
        ir = alloc.emit_ir_from_ssa(pg,addresses)
        assert alloc.verify_and_score_ir(ir) == cost
        key = cost,-max(old-new for _,old,new in early)
        if key < best:
            best = key
            (WORK/"pressure.ir").write_text(ir)
            (WORK/"pressure.order").write_text(" ".join(map(str,order))+"\n")
            print("BEST",seam,cost,early,exact,flush=True)
    for seam in seams:
        print("SUMMARY",seam, sorted([(c,e,n) for (s,c,e),n in counts.items() if s==seam],key=str),flush=True)
    print("DONE",sum(counts.values()),best,flush=True)

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("seams",nargs="+",type=int)
    ap.add_argument("--seconds",type=float,default=90)
    ap.add_argument("--steps",type=int,default=15000)
    ns=ap.parse_args()
    run(ns.seams,ns.seconds,ns.steps)
