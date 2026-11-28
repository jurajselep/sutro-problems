from scan import *
import time

name=sys.argv[1]
seed=Path(sys.argv[2])
limit=int(sys.argv[3])
pg,_=ea.parse_ir_to_ssa(seed.read_text())
rows=sorted(set((W/name).read_text().splitlines()),key=lambda row:int(row.split(' ',1)[0]),reverse=True)
seen=set()
count=0
start=time.monotonic()
for line in rows:
    cheap,p=unpack(line,pg.outputs)
    if cheap>664000: continue
    sig=tuple((o.code,tuple(sorted(o.srcs))) for o in p.ops),p.outputs
    if sig in seen: continue
    seen.add(sig)
    count+=1
    sol,cost,opt=ea.solve_tier_exact(p,cutoff=665,max_tier=8,time_limit=1.5)
    print('cutoff',count,cheap,cost,opt,bool(sol),flush=True)
    if sol:
        ir=ea.emit_ir_from_ssa(p,sol)
        assert ea.verify_and_score_ir(ir)==cost
        (W/f'cutoff_{name}_{cost}.ir').write_text(ir)
        break
    if count>=limit:
        break
print('total cutoff trials',count,'seconds',round(time.monotonic()-start,2),flush=True)
