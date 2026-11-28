"""Recheck every changed module and the locked gate using cached unchanged imports."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import shutil
import subprocess
from time import monotonic
import runpy

w=Path(__file__).resolve().parent
root=w.parent
base=next(root.parents[1].glob('snapshots/snap_0617*/lean'))
src=root/'candidate/lean'
changed={p.relative_to(src).with_suffix(''):p for p in src.rglob('*.lean')
         if not (base/p.relative_to(src)).is_file() or p.read_bytes()!=(base/p.relative_to(src)).read_bytes()}
lower=Path('Matmul4x4/LowerBound')
changed[lower]=src/lower.with_suffix('.lean')
locked=root.parents[1]/'lean_proj/Matmul4x4/Locked/CheckGate.lean'
gate=Path('Matmul4x4/Locked/CheckGate')
changed[gate]=w/'CheckGate.lean'
shutil.copyfile(locked,changed[gate])
up=Path('Matmul4x4/UpperBound')
changed[up]=w/'UpperBound.lean'
mod=runpy.run_path(str(root.parents[1]/'scripts/ir_to_lean.py'))
mod['emit_upper_bound_lean']((root/'candidate/best_4x4.ir').read_text(),str(changed[up]))
prereq={}
for key,p in changed.items():
    imports=re.findall(r'^import (.*)$',p.read_text(),re.M)
    prereq[key]={Path(x.replace('.','/')) for x in imports} & changed.keys()
# The costly unchanged modules are cached. Order direct changes that enter
# LowerBound through cached imports before checking the endpoint.
prereq[lower].update(set(changed)-{lower,gate})
start=monotonic()
with ThreadPoolExecutor(max_workers=2) as pool:
    done=set()
    def build(key):
        t=monotonic()
        output=w/'olean'/key.with_suffix('.olean')
        with (w/f'cached-{key.name}.log').open('w') as f:
            proc=subprocess.run(['bash',str(w/'compile.sh'),'-o',str(output),str(changed[key])],
                                stdout=f,stderr=subprocess.STDOUT,cwd=root)
        return key,proc.returncode,monotonic()-t
    while len(done)<len(changed):
        ready=[key for key in changed if key not in done and prereq[key]<=done]
        assert ready
        results=list(pool.map(build,ready))
        for key,rc,duration in results:
            print(key,rc,round(duration,2),flush=True)
        if any(rc for _,rc,_ in results):
            raise SystemExit(1)
        done.update(ready)
print('wall_s',monotonic()-start)
