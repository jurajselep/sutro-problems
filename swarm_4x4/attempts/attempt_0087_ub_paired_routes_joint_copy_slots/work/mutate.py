"""Create unseen legal event orders, screen with route duals, then solve."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import itertools
import random
from pathlib import Path

from search import A,W,ea,search,Model,menu,previous_dual
from batch import examine

def scout(path, variant, maximum):
    rng = random.Random(87+variant)
    program, _ = ea.parse_ir_to_ssa(path.read_text())
    tags = ea.decompile_semantics(program)
    focus = {("A",1,3),("A",2,3),("B",3,0)}
    anchors = [i for i,o in enumerate(program.ops) if any(tags[s] in focus for s in o.srcs)]
    focus_window = sorted({j for i in anchors for j in range(max(0,i-4),min(len(program.ops),i+5))})
    ops=tuple(program.ops)
    already=set()
    attempts=0
    legal=0
    solved=0
    excluded=0
    bounds=Counter()
    for i in range(maximum):
        q=list(ops)
        attempts+=1
        for _ in range(rng.choice([1,2,2,3])):
            src=rng.choice(focus_window) if variant%2 else rng.randrange(len(ops))
            dst=max(0,min(len(ops)-1,src+rng.randint(-8,8)))
            q.insert(dst,q.pop(src))
        live=set(range(32))
        for op in q:
            if not all(s in live for s in op.srcs):
                break
            live.add(op.dest)
        else:
            sig=tuple(op.dest for op in q)
            if sig in already or q==list(ops):
                continue
            already.add(sig)
            legal+=1
            new=ea.canonicalize_ssa(ea.SSAProgram(q,program.outputs))
            # Colors seed the route master. Costs through 668 admit a wider
            # route search without spending time on distant schedules.
            assignment,score,optimal=ea.solve_tier_exact(new,cutoff=668,max_tier=7,time_limit=.18)
            if not assignment:
                continue
            seed=W/f"mut_seed_{variant}.ir"
            ir=ea.emit_ir_from_ssa(new,assignment)
            seed.write_text(ir)
            extra=menu(seed,"tail")
            model=Model(seed,extra)
            p=previous_dual(model)
            lower=model.price(p,2)[0].sum()-p@model.cap
            if lower>664.00001:
                excluded+=1
                continue
            # Prioritize low-cost recolorings, including cheap changes in
            # overlapping lifetimes. More distant orders use scouting only.
            if score>666 or solved>=18:
                continue
            label=f"mut_{variant}_{i}"
            keep=W/f"{label}_seed.ir"
            keep.write_text(ir)
            b,l,s=search(keep,extra,2,48,label,warm=p,cutoff=664)
            bounds[round(b,3)]+=1
            solved+=1
            if s<665:
                break
        if i%100==0:
            print("progress",variant,attempts,legal,excluded,solved,dict(bounds),flush=True)
    print("scout_end",variant,attempts,legal,excluded,solved,dict(bounds),flush=True)

if __name__=="__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument("seed",type=Path)
    cli.add_argument("variant",type=int)
    cli.add_argument("n",type=int)
    a=cli.parse_args()
    scout(a.seed,a.variant,a.n)
