"""Retiming exchanges on the new copy topology, preserving copy slots."""
from collections import Counter
import json
from time import monotonic
from types import SimpleNamespace

import coupled
from coupled import W, ea, key, legal, solve, route_data, Certificate


def run(seconds):
    start=monotonic()
    raw=(W/"neutral-best.ir").read_text()
    base,phys=ea.parse_ir_to_ssa(raw)
    args=SimpleNamespace(slots="all",quadratic=True,seconds=3,mip=.7,tag="followup",quiet=True)
    data,_,_,horizon=route_data(base,phys,args.slots,args.quadratic)
    coupled.HORIZON=horizon
    grid=[]
    solve(args,base,phys,grid)
    cert=Certificate(grid[0])
    setup=monotonic()-start
    slots=[i for i,op in enumerate(base.ops) if op.code!="copy"]
    arithmetic=[base.ops[i] for i in slots]
    counts=Counter()
    seen={key(base.ops)}
    queue=[]
    last=0
    best_bound=10000
    best=664
    for distance in range(1,17):
        for i,o in enumerate(arithmetic):
            for j in (i-distance,i+distance):
                if j<0 or j>=len(arithmetic):
                    continue
                if monotonic()-start>seconds*.40:
                    break
                counts["draws"]+=1
                changed=list(arithmetic)
                changed.insert(j,changed.pop(i))
                ops=list(base.ops)
                for slot,op in zip(slots,changed):
                    ops[slot]=op
                if not legal(ops):
                    counts["illegal"]+=1
                    continue
                signature=key(ops)
                if signature in seen:
                    counts["repeat"]+=1
                    continue
                seen.add(signature)
                counts["distinct"]+=1
                pg=ea.SSAProgram(ops,base.outputs)
                data,_,_,_=route_data(pg,phys,args.slots,args.quadratic)
                floor=cert.floor(data)/coupled.SCALE
                if floor>663:
                    counts["cached_dual_excluded"]+=1
                else:
                    queue.append((floor,distance,signature,pg))
                    # Incumbent copy placements are a cheap constructive trial.
                    canon=ea.canonicalize_ssa(pg)
                    mapping,cost,_=ea.solve_tier_exact(canon,max_tier=8,cutoff=best,time_limit=.5)
                    if mapping:
                        ir=ea.emit_ir_from_ssa(canon,mapping)
                        assert ea.verify_and_score_ir(ir)==cost
                        (W/"followup-best.ir").write_text(ir)
                        counts["canonical_checks"]+=1
                        print(json.dumps(dict(witness=cost,phase="fixed_routes")),flush=True)
                        return
            if monotonic()-start>seconds*.40:
                break
        if monotonic()-start>seconds*.40:
            break
    def log(**kwargs):
        print(json.dumps(dict(seconds=monotonic()-start,setup=setup,counts=counts,
                              queue=len(queue),cache_hits=cert.hits,cache_misses=cert.calls,
                              **kwargs)),flush=True)
    log(phase="priced")
    # First analyze near-baseline moves. A low first dual bound is often a local dual artifact.
    ordered=sorted(queue,key=lambda item:(item[1],-item[0],item[2]))
    for _,distance,signature,pg in ordered:
        if monotonic()-start>seconds:
            break
        st={}
        solve(args,pg,phys,stats=st)
        counts["joint_models"]+=1
        floor=st.get("bound",0)
        best_bound=min(floor,best_bound)
        counts["joint_excluded" if floor>663 else "joint_unresolved"]+=1
        if floor<=663:
            print(json.dumps(dict(unresolved=signature,distance=distance,stats=st)),flush=True)
        if "cost" in st:
            counts["canonical_checks"]+=1
            print(json.dumps(dict(witness=st["cost"],phase="joint_routes",distance=distance)),flush=True)
            if st["cost"]<664:
                break
        if monotonic()-last>8:
            log(phase="joint",lowest_bound=best_bound)
            last=monotonic()
    log(final=True,lowest_bound=best_bound)


if __name__=="__main__":
    import sys
    run(float(sys.argv[1]))
