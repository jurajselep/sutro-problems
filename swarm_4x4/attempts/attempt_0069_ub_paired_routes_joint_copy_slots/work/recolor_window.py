"""Exactly color transported incumbent histories on the compiled shortlist."""
import json
import sys
import time
import search as s

lo=int(sys.argv[1])
limit=int(sys.argv[2])
rows=json.loads((s.W/f"window{lo}.json").read_text())
optimal=0
incumbents=0
best=10**9
seen=set()
start=time.monotonic()
for i,(rank,order) in enumerate(rows[:limit]):
    b,e,_=s.model(order)
    picked=[(r,s.transfer(s.previous[r][0],int(b[r]),int(e[r]),int(s.B0[r])),int(b[r])) for r in range(s.N)]
    for j in (0,1):
        prog=s.realize(order,picked,j)
        sig=(tuple(prog.ops),prog.outputs)
        if sig in seen:
            continue
        seen.add(sig)
        sol,cost,exact=s.ea.solve_tier_exact(prog,max_tier=8,time_limit=1.5)
        optimal+=int(exact and bool(sol))
        incumbents+=bool(sol)
        print("allocation",i,j,cost,exact,bool(sol),flush=True)
        if sol and cost<=best:
            ir=s.ea.emit_ir_from_ssa(prog,sol)
            assert s.ea.verify_and_score_ir(ir)==cost
            if cost<=665 or cost<best:
                (s.W/f"realized_{lo}_{i}_{j}.ir").write_text(ir)
            best=cost
            if cost<665:
                break
    if best<665:
        break
print("transported shortlist complete allocations",incumbents,"optimal",optimal,
      "attempted",len(seen),"best",best,"seconds",round(time.monotonic()-start,2),flush=True)
