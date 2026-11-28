"""Expand the tight B[3,2] three-capture LP by owners live at its capture cut."""
from collections import Counter
from itertools import combinations
import time

from adjoint416 import WORK, parse_ir_to_ssa, verify_and_score_ir
from depth416 import Depth, roots
from joint416 import Trace, optimize
from signatures import signatures

control=Trace((WORK/"control.ir").read_text())
old=signatures(control.program)
pool={}
for text in roots():
    if verify_and_score_ir(text)!=665:
        continue
    sig=signatures(parse_ir_to_ssa(text)[0])
    if sig[0]!=old[0] and sig[2]!=old[2]:
        pool.setdefault(sig,text)

status_counts=Counter()
deadline=time.monotonic()+75
# Revisit the tightest recorded case from the first depth sweep before later roots.
for i in (6, 0, 14, 22):
    if i>=len(pool):
        continue
    text=list(pool.values())[i]
    trace=Depth(text,30,control)
    base={3,28,30,34,42}
    times=[t for _,t in trace.uses[30]]
    center=times[0]
    span = [(min(abs(a-center),abs(b-center)),owner)
            for owner,pattern in enumerate(trace.baseline) if owner not in base
            for _,a,b,n in pattern.intervals if a<center<b and n>=1]
    extra=list(dict.fromkeys(o for _,o in sorted(span)))[:10]
    for pair in [*( (x,) for x in extra),*combinations(extra[:4],2)]:
        if time.monotonic()>=deadline:
            break
        changes=base|set(pair)
        status,bound,ir=optimize(trace,changes,664,2.0,True,prune=True)
        status_counts[status]+=1
        print("case",i,sorted(changes),status,round(bound,6),flush=True)
        if ir:
            sig=signatures(parse_ir_to_ssa(ir)[0])
            if sig[0]!=old[0] and sig[2]!=old[2]:
                (WORK/"gap.ir").write_text(ir)
                print("best",verify_and_score_ir(ir),flush=True)
                break
    if time.monotonic()>=deadline or (WORK/"gap.ir").exists():
        break
print("DONE",dict(status_counts),flush=True)
