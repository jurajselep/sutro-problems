"""Seeded neutral walk through schedules obtained from fixed-window frontier DP."""
import argparse
import random
import subprocess
from pathlib import Path
from collections import Counter
from search import Trace, WORK, ea


def main():
    p=argparse.ArgumentParser()
    p.add_argument("--anchor",type=Path,default=WORK/"broad.ir")
    p.add_argument("--label",default="walk")
    p.add_argument("--seed",type=int,default=316)
    p.add_argument("--steps",type=int,default=440)
    a=p.parse_args()
    rng=random.Random(a.seed)
    trace=Trace(a.anchor.read_text())
    best=(trace.score,trace.spans)
    best_ir=a.anchor.read_text()
    scores=Counter()
    plateau=0
    for step in range(a.steps):
        width=rng.choice((17,22,27,32,39,46))
        left=rng.randrange(trace.m-width+1)
        right=left+width
        ranked=[v for v in range(trace.n) if trace.birth[v]<=left<trace.end[v]]
        local=[v for v in ranked if trace.end[v]<=right]
        extra=[v for v in ranked if trace.end[v]>right]
        rng.shuffle(local)
        rng.shuffle(extra)
        incoming=sorted((local+extra)[:rng.choice((3,6,9))])
        try:
            solutions,stats=trace.request(left,right,incoming,2200,trace.score+1,rng.randrange(10**7))
        except subprocess.TimeoutExpired:
            print(step,left,right,"TIMEOUT",flush=True)
            continue
        rng.shuffle(solutions)
        selected=None
        seen={tuple(range(trace.m))}
        for order,tiers,score,_ in solutions:
            if order in seen:
                continue
            seen.add(order)
            pg,ir,span=trace.replay(order,tiers,score)
            alloc,cost,exact=ea.solve_tier_exact(pg,cutoff=score+1,max_tier=8,time_limit=0.6)
            if alloc:
                score=cost
                ir=ea.emit_ir_from_ssa(pg,alloc)
                assert score==ea.verify_and_score_ir(ir)
            scores[score]+=1
            print(step,left,right,score,span,exact,flush=True)
            if (score,span)<best:
                best=(score,span)
                best_ir=ir
                plateau=0
                (WORK/f"{a.label}.ir").write_text(ir)
                print("best",step,best,incoming,flush=True)
                if score<665:
                    return
            if score==trace.score and (selected is None or span<selected[0]):
                selected=span,ir
            if len(seen)>=4:
                break
        if selected:
            trace=Trace(selected[1])
        plateau+=1
        if plateau==45:
            trace=Trace(best_ir)
            plateau=0
    print("summary",best,scores,flush=True)


if __name__=="__main__":
    main()
