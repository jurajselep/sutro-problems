"""Advance one row strip across one adjacent inner-index boundary."""
import argparse
from collections import Counter
from itertools import combinations
import random
import time

from interchange import W, ea, base, make, panels, ops, sem
from merge import released

def run(seconds):
    tasks = []
    for k in range(3):
        left=sorted(i for (inner,_),items in panels.items() if inner==k for i in items)
        right=sorted(i for (inner,_),items in panels.items() if inner==k+1 for i in items)
        for count in (1,2,3):
            for rows in combinations(range(4),count):
                moved = tuple(i for i in right if sem[ops[i].dest][1]//4 in rows)
                for cut in range(left[8],left[-1]+1):
                    for eager in (False,True):
                        tasks.append((k,rows,moved,cut,eager))
    rng = random.Random(108)
    rng.shuffle(tasks)
    best=10**9
    stats=Counter()
    seen=set()
    deadline=time.monotonic()+seconds
    for k,rows,moved,cut,eager in tasks:
        if time.monotonic()>=deadline:
            break
        order=make(moved,cut,eager)
        if order is None or tuple(order) in seen:
            continue
        release=released(order)
        if not any(tag[0]=='A' and tag[1] in rows and tag[2]==k+1 for tag,_,_ in release):
            continue
        seen.add(tuple(order))
        prog=ea.canonicalize_ssa(ea.SSAProgram([ops[i] for i in order],base.outputs))
        assignment,score,exact=ea.solve_tier_exact(prog,max_tier=7,time_limit=.8)
        if not assignment:
            assignment,score,exact=ea.solve_tier_exact(prog,max_tier=8,time_limit=2)
        stats['optimal' if exact else 'unresolved']+=1
        if assignment:
            ir=ea.emit_ir_from_ssa(prog,assignment)
            assert ea.verify_and_score_ir(ir)==score
            stats[score]+=1
            if score<best:
                best=score
                (W/'inner_best.ir').write_text(ir)
                print('best',score,'k',k,'rows',rows,'moved',moved,'cut',cut,'eager',eager,
                      'release',release,'optimal',exact,flush=True)
        if len(seen)%200==0:
            print('progress',len(seen),best,flush=True)
    print('done',len(seen),'best',best,'optimal',stats['optimal'],'unresolved',
          stats['unresolved'],'scored',sum(v for k,v in stats.items() if isinstance(k,int)),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--seconds',type=int,default=105)
    run(p.parse_args().seconds)
