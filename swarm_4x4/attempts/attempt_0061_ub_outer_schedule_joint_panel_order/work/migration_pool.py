"""Optimize copy placement on the most separated 666 arithmetic traces."""
from pathlib import Path
import random
import sys

from dual import ea

prior = next(Path('../../attempts').glob('attempt_0052_*/work'))
sys.path.insert(0,str(prior.resolve()))
import migrate


def arithmetic(path):
    pg, phys = ea.parse_ir_to_ssa(path.read_text())
    sem = ea.decompile_semantics(pg)
    sig = tuple(sem[o.dest] for o in pg.ops if o.code!='copy')
    return sig,pg,phys


base,_,_=arithmetic(Path('work/frozen.ir'))
traces={}
rng=random.Random(61)
for row in Path('work/joint_exact.log').read_text().splitlines():
    if not row.startswith('work/') or row.split()[2]!='666':
        continue
    name,_,_,_=row.split()
    sig,pg,phys=arithmetic(Path(name))
    distance=sum(a!=b for a,b in zip(sig,base))
    if sig not in traces:
        traces[sig]=(distance,rng.random(),name,pg,phys)
ranked=sorted(traces.values(),reverse=True,key=lambda x:x[:2])
selected=ranked[::2][:70]
for i,(distance,_,name,pg,phys) in enumerate(selected):
    mode='all' if i%2 else 'inputs'
    print('trial',i,name,'distance',distance,'mode',mode,flush=True)
    p,edges,_=migrate.make(ea,pg,phys,mode)
    out=Path(f'work/migration/{i}.ir')
    try:
        migrate.solve(ea,p,edges,665,1,out)
    except (ValueError,AssertionError) as exc:
        print('decode failed',repr(exc),flush=True)
    if out.exists():
        assert ea.verify_and_score_ir(out.read_text()) <= 665
        break
print('done',flush=True)
