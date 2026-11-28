"""Compose near-neutral prefix reorderings with late fork-consuming product orders."""
import json
import random
import sys
import time
import search as s

r=random.Random(69)
prefix=[q for _,_,q in json.loads((s.W/"focus_rank.json").read_text())
        if q[103:]==list(s.BASE[103:])][:100]
suffix=[q[103:] for _,q in json.loads((s.W/"window103.json").read_text())[:65]]
pool=[tuple(a[:103]+b) for a in prefix for b in suffix]
r.shuffle(pool)
start=time.monotonic()
bounds=[]
for order in pool[:int(sys.argv[1])]:
    b,e,rd=s.model(order)
    vals,_=s.priced(s.p0,b,e,rd)
    lb=float(vals.sum()-s.p0@s.CAP)
    if lb<=664:
        changes=sum(a!=b for a,b in zip(order,s.BASE))
        bounds.append((changes,lb,order))
print("composed quick screens",min(len(pool),int(sys.argv[1])),"retained",len(bounds),
      "seconds",round(time.monotonic()-start,2),flush=True)
seen=set()
for i,(_,lb,order) in enumerate(sorted(bounds)[:int(sys.argv[2])]):
    b,e,rd=s.model(order)
    pick=[(j,s.transfer(s.previous[j][0],int(b[j]),int(e[j]),int(s.B0[j])),int(b[j])) for j in range(s.N)]
    pg=s.realize(order,pick,0)
    sig=tuple(pg.ops),pg.outputs
    if sig in seen:
        continue
    seen.add(sig)
    sol,cost,exact=s.ea.solve_tier_exact(pg,max_tier=8,time_limit=1)
    print("composition allocation",i,lb,cost,exact,bool(sol),flush=True)
    if sol and cost<665:
        ir=s.ea.emit_ir_from_ssa(pg,sol)
        assert s.ea.verify_and_score_ir(ir)==cost
        (s.W/"composed_win.ir").write_text(ir)
        break
