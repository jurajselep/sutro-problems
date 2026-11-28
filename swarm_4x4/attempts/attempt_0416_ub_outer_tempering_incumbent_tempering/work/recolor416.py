"""Audit the retained witness and reprice independently generated ties."""
from collections import Counter
from pathlib import Path
import argparse
import math

from adjoint416 import (WORK, emit_ir_from_ssa, parse_ir_to_ssa,
                         solve_tier_exact, verify_and_score_ir)
from depth416 import roots
from signatures import signatures


def summary(text):
    control,_ = parse_ir_to_ssa((WORK/"control.ir").read_text())
    pg,addresses=parse_ir_to_ssa(text)
    ref=signatures(control)
    cur=signatures(pg)
    assert ref[0]!=cur[0] and ref[2]!=cur[2]
    print("word differences",[(i,a,b) for i,(a,b) in enumerate(zip(ref[0],cur[0])) if a!=b])
    print("semantic differences",sum(a!=b for a,b in zip(ref[1],cur[1])))
    print("changed input copy trees",[i for i,(a,b) in enumerate(zip(ref[2],cur[2])) if a!=b])
    tiers={v:math.isqrt(a-1)+1 for v,a in addresses.items()}
    cost=Counter()
    for op in pg.ops:
        cost[op.code]+=sum(tiers[s] for s in op.srcs)
    cost["exit"]=sum(tiers[o] for o in pg.outputs)
    print("cost",dict(cost))
    for count in (7,8):
        assignment,value,exact=solve_tier_exact(pg,max_tier=count,time_limit=10)
        assert assignment and exact and value==sum(cost.values())
        print("exact tiers",count,value)


def test_pool():
    control,_ = parse_ir_to_ssa((WORK/"control.ir").read_text())
    ref=signatures(control)
    seen=set()
    stats=Counter()
    best=665
    for text in roots():
        original_score=verify_and_score_ir(text)
        pg,_=parse_ir_to_ssa(text)
        sig=signatures(pg)
        key=tuple(pg.ops),pg.outputs
        if sig[0]==ref[0] or sig[2]==ref[2] or key in seen:
            continue
        seen.add(key)
        assignment,score,exact=solve_tier_exact(pg,max_tier=8,cutoff=best,time_limit=1)
        stats[original_score]+=1
        if assignment:
            result=emit_ir_from_ssa(pg,assignment)
            assert verify_and_score_ir(result)==score
            best=score
            (WORK/"recolor.ir").write_text(result)
            print("best",score,"exact",exact,flush=True)
    print("DONE",best,dict(stats),flush=True)


if __name__=="__main__":
    arg=argparse.ArgumentParser()
    arg.add_argument("witness",type=Path,nargs="?")
    opts=arg.parse_args()
    if opts.witness:
        summary(opts.witness.read_text())
    else:
        test_pool()
