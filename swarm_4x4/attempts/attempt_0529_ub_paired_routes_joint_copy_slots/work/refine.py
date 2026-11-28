"""Polish the descending route by retiming the final handoff and its competing reads."""
from collections import Counter
from itertools import product
from pathlib import Path
import random
import sys
import time

from joint import HERE, analyze, ea, input_routes
from packet_gap import allocate
from pilot import routed

def main():
    start=time.monotonic()
    path=Path(sys.argv[1])
    base,_=ea.parse_ir_to_ssa(path.read_text())
    _,copies,uses=input_routes(base)
    root=29
    c1,c2=copies[root]
    parts=[p for p in product(range(3),repeat=4) if 1 in p and p[-1]==2 and p.count(2)>=2]
    slots=list(range(c2-2,c2+3))
    cases=[(((g,(i,)),),p) for i in range(c1-4,c2+8) for g in range(max(c1-5,i-5),i+7)
           if g not in (i,i+1) for p in [(1,1,2,2)]]
    extra=[(((x,(c1,)),(y,(c2,)),(g,(i,))),p) for i in range(c2-3,c2+10)
           if i not in (c1,c2) for g in range(i-4,i+5) for x in (c1-1,c1,c1+1)
           for y in slots if g not in (x,y) for p in parts]
    random.Random(529).shuffle(extra)
    cases+=extra
    best=666
    counts=Counter()
    seen=set()
    for moves,part in cases:
        if time.monotonic()-start>92:
            break
        trace=routed(base,moves,{root:part})
        if not trace or len(trace.ops)!=len(base.ops) or tuple(trace.ops) in seen:
            continue
        seen.add(tuple(trace.ops))
        _,cp,_=input_routes(trace)
        nodes=(root,*[trace.ops[i].dest for i in cp[root]])
        a,score,exact=allocate(trace,(),best,nodes)
        counts[str(score) if a and exact else 'excluded' if exact else 'unresolved']+=1
        if not a or not exact:
            continue
        if score<best or not (HERE/'refine.ir').exists():
            best=score
            ir=ea.emit_ir_from_ssa(trace,a)
            assert ea.verify_and_score_ir(ir)==score
            (HERE/'refine.ir').write_text(ir)
            recipe=(str(path),moves,root,part,score,analyze(trace,a,(root,)))
            (HERE/'refine.recipe').write_text(repr(recipe)+'\n')
            print('witness',recipe,flush=True)
        if score<665:
            break
    print('summary',len(seen),dict(counts),round(time.monotonic()-start,1),flush=True)

if __name__=='__main__':
    main()
