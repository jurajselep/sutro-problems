"""Find exactly colored seeds whose tree shape changes to a two-pair reduction."""
from collections import Counter

from pair_catalog import variants
from panel_search import W, ea, PanelSearch

search=PanelSearch((W/'pair_control_665.ir').read_text())
seen=set()
scores=Counter()
for c in range(16):
    if search.original[c][0]<3:
        continue
    best=673
    for option in variants(search,c):
        if option[0]>=3:
            break
        state=search.original[:c]+(option,)+search.original[c+1:]
        prog=search.build(state)
        key=tuple((o.code,tuple(sorted(o.srcs))) for o in prog.ops),prog.outputs
        if key in seen:
            continue
        seen.add(key)
        placement,cost,optimum=ea.solve_tier_exact(prog,cutoff=best,time_limit=.3)
        scores[cost]+=1
        if not placement:
            continue
        best=cost
        ir=ea.emit_ir_from_ssa(prog,placement)
        assert cost==ea.verify_and_score_ir(ir)
        (W/f'balanced_{c:02d}.ir').write_text(ir)
    print(c,best,flush=True)
print(len(seen),dict(scores),flush=True)
