from concurrent.futures import ThreadPoolExecutor
import os
import subprocess
from pathlib import Path
work=Path(__file__).resolve().parent
src=work.parent/'candidate/lean/Matmul4x4/Proofs'
obj=work/'obj/Matmul4x4/Proofs'
def build(name):
    with (work/(name+'.log')).open('w') as log:
        p=subprocess.run(['lean','-o',str(obj/(name+'.olean')),str(src/(name+'.lean'))],
                         stdout=log,stderr=subprocess.STDOUT,env={**os.environ,'LEAN_PATH':str(work/'obj'),'LEAN_NUM_THREADS':'1'})
    return name,p.returncode
assert build('Cap448FamilyTypes')[1]==0
with ThreadPoolExecutor(max_workers=4) as pool:
    results=list(pool.map(build,[f.stem for f in sorted(src.glob('Cap448FamilyCase*.lean'))]))
print(results,flush=True)
if all(r==0 for _,r in results): print(build('Cap448FamilyCounts'),flush=True)
