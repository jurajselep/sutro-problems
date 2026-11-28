from pathlib import Path
import sys
from dual import ea

W=Path(__file__).resolve().parent
def sig(p):
    pg,_=ea.parse_ir_to_ssa(p.read_text())
    sem=ea.decompile_semantics(pg)
    return tuple(sem[o.dest] for o in pg.ops if o.code!='copy')

base=sig(W/'frozen.ir')
visited={sig(p) for p in W.glob('localtie7102_*.ir')}|{base}
pool=[]
for line in (W/'native_polish.log').read_text().splitlines():
    parts=line.split()
    if len(parts)!=4:continue
    p,orig,cost,exact=parts
    if cost!='665':continue
    p=Path(p)
    s=sig(p)
    if s in visited:continue
    visited.add(s)
    delta=[i for i,(a,b) in enumerate(zip(base,s)) if a!=b]
    pool.append((min(delta),len(delta),p))
for _,_,p in sorted(pool)[:10]:
    print(p)
