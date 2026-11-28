"""Scout multi-step legal order changes on the 665 plateau."""
import argparse
from collections import Counter
from pathlib import Path
import random

from search import W, ea, search, Model, menu, previous_dual
from batch import examine

def legal_move(ops,rng,window):
    moved=list(ops)
    active=rng.choice(window) if rng.random()<.72 else rng.randrange(len(ops))
    for _ in range(rng.choice([1,1,2,2,3,4])):
        at=max(0,min(len(ops)-1,active+rng.randint(-6,6)))
        dest=max(0,min(len(ops)-1,at+rng.randint(-8,8)))
        moved.insert(dest,moved.pop(at))
    order={o.dest:i for i,o in enumerate(moved)}
    if any(k>=32 and order[k]>=i for i,o in enumerate(moved) for k in o.srcs):
        return
    return moved

def run(seed,label,steps):
    rng=random.Random(87+label)
    base,_=ea.parse_ir_to_ssa(seed.read_text())
    tags=ea.decompile_semantics(base)
    focus={("A",1,3),("A",2,3),("B",3,0)}
    window=tuple(i for i,o in enumerate(base.ops)
                 if o.code=="copy" or any(tags[s] in focus for s in o.srcs))
    elite=[(base.ops,ea.verify_and_score_ir(seed.read_text()))]
    current,current_score=elite[0]
    visited=set()
    arithmetic=set()
    counts=Counter()
    shortlist=[]
    file=W/f"walk_{label}_scout.ir"
    for step in range(steps):
        if step%37==0:
            current,current_score=rng.choice(elite)
        moved=legal_move(current,rng,window)
        if moved is None:
            continue
        sig=tuple(o.dest for o in moved)
        if sig in visited:
            continue
        visited.add(sig)
        p=ea.canonicalize_ssa(ea.SSAProgram(moved,base.outputs))
        assignment,score,optimal=ea.solve_tier_exact(p,cutoff=668,max_tier=7,time_limit=.15)
        if not assignment:
            continue
        counts[score]+=1
        if score<=current_score or rng.random()<.035:
            current,current_score=moved,score
        if score<=665 and rng.random()<.25:
            elite.append((moved,score))
        tag=tuple(o.dest for o in moved if o.code!="copy")
        if tag in arithmetic:
            continue
        arithmetic.add(tag)
        ir=ea.emit_ir_from_ssa(p,assignment)
        file.write_text(ir)
        if score<665:
            assert ea.verify_and_score_ir(ir)==score
            (W/f"winner_walk_color_{label}.ir").write_text(ir)
            break
        model=Model(file,menu(file,"all"))
        p=previous_dual(model)
        lower=float(model.price(p,2)[0].sum()-p@model.cap)
        if lower<=664.000001:
            shortlist.append((score,lower,rng.random(),step,ir))
    print("walk_stats",label,steps,len(visited),dict(counts),len(arithmetic),len(shortlist),flush=True)
    shortlist.sort()
    # Mix high and low inherited bounds to diversify route neighborhoods.
    low=shortlist[:36]
    rest=shortlist[36:]
    rng.shuffle(rest)
    for score,lower,_,step,ir in low+rest[:35]:
        file=W/f"walk_{label}_{step}_seed.ir"
        file.write_text(ir)
        back=search(file,menu(file,"all"),2,75,f"walk_{label}_{step}",cutoff=664)
        if back[-1]<665:
            break

if __name__=="__main__":
    cli=argparse.ArgumentParser()
    cli.add_argument("seed",type=Path)
    cli.add_argument("label",type=int)
    cli.add_argument("steps",type=int)
    args=cli.parse_args()
    run(args.seed,args.label,args.steps)
