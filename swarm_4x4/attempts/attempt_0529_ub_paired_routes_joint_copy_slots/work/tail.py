"""Exact recoloring after topological permutations of the descending final-read group."""
from collections import Counter
from itertools import zip_longest
from pathlib import Path
import random
import sys
import time

import numpy as np

from joint import HERE, SCALE, Screen, analyze, ea, input_routes
from packet_gap import allocate, floor


def orders(program, start, stop, rng):
    window=tuple(range(start,stop))
    birthplace={program.ops[i].dest:i for i in window}
    depends={i:{birthplace[s] for s in program.ops[i].srcs if s in birthplace} for i in window}
    def extend(prefix,todo):
        if not todo:
            yield prefix
            return
        candidates=list(todo)
        rng.shuffle(candidates)
        for i in candidates:
            if depends[i].isdisjoint(todo):
                yield from extend(prefix+(i,),todo-{i})
    yield from extend((),set(window))


def main():
    start_clock=time.monotonic()
    source=Path(sys.argv[1])
    base,_=ea.parse_ir_to_ssa(source.read_text())
    _,copies,_=input_routes(base)
    root=29
    _,final=copies[root]
    screen=Screen(base,8)
    prices=np.asarray([np.diff(p,axis=0) for p in screen.prefixes])
    rng=random.Random(529)
    handoff=len(sys.argv)>2 and sys.argv[2]=='handoff'
    windows=([(final+2,final+12),(final+1,final+11)] if handoff else
             [(final-2,final+9),(final-3,final+7),(final-5,final+5)])
    label='tail_handoff' if handoff else 'tail'
    seconds=45 if handoff else 75
    generators=[orders(base,a,b,rng) for a,b in windows]
    count=Counter()
    seen=set()
    best=665
    for sequence in zip_longest(*generators):
        if time.monotonic()-start_clock>=seconds:
            break
        for interior,(a,b) in zip(sequence,windows):
            if interior is None:
                continue
            whole=tuple(range(a))+interior+tuple(range(b,len(base.ops)))
            if whole in seen:
                continue
            seen.add(whole)
            trace=ea.canonicalize_ssa(ea.SSAProgram([base.ops[i] for i in whole],base.outputs))
            translated=prices.copy()
            translated[:,a:b]=0
            if floor(trace,translated)>best*SCALE:
                count['screened']+=1
                continue
            _,copy,_=input_routes(trace)
            nodes=(root,*[trace.ops[i].dest for i in copy[root]])
            pinned=(nodes[-1],trace.ops[copy[28][0]].dest) if handoff else ()
            address,score,exact=allocate(trace,pinned,best,nodes)
            count[str(score) if address and exact else 'excluded' if exact else 'unresolved']+=1
            if not address or not exact:
                continue
            ir=ea.emit_ir_from_ssa(trace,address)
            assert ea.verify_and_score_ir(ir)==score
            if score<best or not (HERE/f'{label}.ir').exists():
                best=score
                (HERE/f'{label}.ir').write_text(ir)
                recipe=(str(source),a,b,interior,score,analyze(trace,address,(root,)))
                (HERE/f'{label}.recipe').write_text(repr(recipe)+'\n')
                print('witness',recipe,flush=True)
        if best<665:
            break
    print('summary',len(seen),dict(count),round(time.monotonic()-start_clock,1),flush=True)

if __name__=='__main__':
    main()
