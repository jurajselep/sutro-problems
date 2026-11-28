from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess,time,json,sys
w=Path(__file__).resolve().parent
def check(m):
    t=time.monotonic();p=subprocess.run(['lake','build',f'Matmul4x4.Proofs.{m}'],cwd=w/'lean',stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    (w/('kernel-'+m+'.log')).write_text(p.stdout)
    score=dict(module=m,ok=p.returncode==0 and 'sorryAx' not in p.stdout,seconds=round(time.monotonic()-t,2))
    print(json.dumps(score),flush=True)
    return score
if __name__=='__main__':
    names=(w/'boxmodules.txt').read_text().splitlines()
    with ThreadPoolExecutor(max_workers=2) as pool:result=list(pool.map(check,names))
    (w/'kernel.json').write_text(json.dumps(result)+'\n')
