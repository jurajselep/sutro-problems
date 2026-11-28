import os,sys,subprocess
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
w=Path(__file__).resolve().parent;p=w.parent/'candidate/lean/Matmul4x4/Proofs'
def build(m):
 target=w/"obj/Matmul4x4/Proofs"/(m+".olean")
 if target.exists() and target.stat().st_mtime >= (p/(m+".lean")).stat().st_mtime:return 0
 with (w/(m+'.log')).open('w') as log:
  ret=subprocess.run(['lean','-o',str(w/'obj/Matmul4x4/Proofs'/(m+'.olean')),str(p/(m+'.lean'))],stdout=log,stderr=subprocess.STDOUT,env={**os.environ,'LEAN_PATH':str(w/'obj'),'LEAN_NUM_THREADS':'1'}).returncode
 print(m,ret,flush=True)
 return ret
if __name__=='__main__':
 if build('SaturatedTagData') or build('SaturatedTagCheck'):sys.exit(1)
 with ThreadPoolExecutor(max_workers=3) as ex:
  sys.exit(any(list(ex.map(build,[f'SaturatedTagPage{i}' for i in range(16)]))))
